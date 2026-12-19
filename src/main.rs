#![windows_subsystem = "windows"]
//! Читает m_flCameraDistanceOverride из Dota 2 и меняет его слайдером, а также отключает дымку (только для тестов с -high).
//! Оффсеты находятся кнопкой Dump прямо в памяти запущенной игры и хранятся только в памяти приложения.

use serde_json::Value;
use std::{
    collections::{HashMap, HashSet},
    ffi::c_void,
    fs,
    mem,
    path::PathBuf,
    ptr,
    sync::{
        atomic::{AtomicBool, AtomicI32, AtomicIsize, AtomicU32, Ordering::Relaxed},
        Arc, Mutex, OnceLock,
    },
    thread,
    time::{Duration, Instant},
};
use eframe::egui;
use windows_sys::Win32::{
    Foundation::{CloseHandle, HANDLE, HWND, INVALID_HANDLE_VALUE, LPARAM, LRESULT, POINT, RECT, WPARAM},
    System::{
        LibraryLoader::GetModuleHandleW,
        Diagnostics::{Debug::{ReadProcessMemory, WriteProcessMemory}, ToolHelp::*},
        Memory::{
            VirtualQueryEx, MEMORY_BASIC_INFORMATION, MEM_COMMIT, MEM_MAPPED, MEM_PRIVATE, PAGE_GUARD,
            PAGE_NOACCESS,
        },
        Threading::{OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION,
            PROCESS_VM_OPERATION, PROCESS_VM_READ, PROCESS_VM_WRITE},
    },
    UI::{
        Input::KeyboardAndMouse::{GetAsyncKeyState, VK_CONTROL},
        Shell::{
            Shell_NotifyIconW, NIF_ICON, NIF_MESSAGE, NIF_TIP, NIM_ADD, NIM_DELETE, NOTIFYICONDATAW,
        },
        WindowsAndMessaging::{
            AppendMenuW, CallNextHookEx, CreatePopupMenu, CreateWindowExW, DefWindowProcW, DestroyMenu,
            DispatchMessageW, FindWindowW, GetCursorPos, GetForegroundWindow, GetMessageW, GetSystemMetrics,
            GetWindowLongPtrW, GetWindowRect, GetWindowThreadProcessId, LoadIconW,
            SetWindowPos, SetWindowsHookExW, UnhookWindowsHookEx, SM_CXSCREEN, SM_CYSCREEN,
            SWP_NOACTIVATE, SWP_NOSIZE, SWP_NOZORDER,
            MessageBoxW, PostMessageW, RegisterClassW, RegisterWindowMessageW, SetForegroundWindow,
            SetWindowLongPtrW, ShowWindow, TrackPopupMenu, TranslateMessage, GWL_EXSTYLE,
            IDI_APPLICATION, MB_ICONERROR, MB_OK, MF_STRING, MSG, MSLLHOOKSTRUCT, SW_HIDE, SW_SHOWNA,
            TPM_RETURNCMD, TPM_RIGHTBUTTON, WH_MOUSE_LL, WM_APP, WM_LBUTTONUP, WM_MOUSEWHEEL,
            WM_NULL, WM_RBUTTONUP, WNDCLASSW, WS_EX_APPWINDOW, WS_EX_TOOLWINDOW,
        },
    },
};

const SLIDER_MIN: f32 = 1000.0;
const SLIDER_MAX: f32 = 2000.0;
const WHEEL_STEPS: [f32; 4] = [5.0, 10.0, 20.0, 50.0];
const SMOOTH_SCROLL_DURATION: f32 = 0.22;

/// Поле плотности тумана внутри сущности определённого типа.
struct FogOffsets {
    entity_name: &'static str,
    density: usize,
    lerp: Option<usize>,
}

struct Offsets {
    fog: Vec<FogOffsets>,
    entity_list: usize,
    camera_distance: usize,
    // Нужны только для запасного поиска игрового режима.
    game_rules: Option<usize>,
    game_mode_handle: Option<usize>,
}

// Внутренняя раскладка списка сущностей Source 2 (в дампе её нет).
const CHUNKS: usize = 0x10;
const CHUNK_COUNT: usize = 64;
const CHUNK_SIZE: usize = 512;
const IDENTITY_STRIDES: [usize; 2] = [0x70, 0x78];
const M_P_ENTITY: usize = 0x10; // CEntityInstance -> CEntityIdentity*
const M_DESIGNER_NAME: usize = 0x20; // CEntityIdentity -> char*

struct Process(HANDLE);

impl Drop for Process {
    fn drop(&mut self) {
        unsafe { CloseHandle(self.0) };
    }
}

impl Process {
    /// T должен быть простым числовым типом или массивом байт.
    fn read<T: Copy>(&self, address: usize) -> Option<T> {
        let mut value = mem::MaybeUninit::<T>::zeroed();
        let mut read = 0;
        let ok = unsafe {
            ReadProcessMemory(
                self.0,
                address as *const c_void,
                value.as_mut_ptr().cast(),
                mem::size_of::<T>(),
                &mut read,
            )
        };
        (ok != 0 && read == mem::size_of::<T>()).then(|| unsafe { value.assume_init() })
    }

    fn read_into(&self, address: usize, buf: &mut [u8]) -> bool {
        let mut read = 0;
        let ok = unsafe {
            ReadProcessMemory(
                self.0,
                address as *const c_void,
                buf.as_mut_ptr().cast(),
                buf.len(),
                &mut read,
            )
        };
        ok != 0 && read == buf.len()
    }

    fn write_f32(&self, address: usize, value: f32) -> bool {
        let mut written = 0;
        let ok = unsafe {
            WriteProcessMemory(
                self.0,
                address as *const c_void,
                (&value as *const f32).cast(),
                mem::size_of::<f32>(),
                &mut written,
            )
        };
        ok != 0 && written == mem::size_of::<f32>()
    }

    fn pointer(&self, address: usize) -> Option<usize> {
        self.read::<usize>(address).filter(|&p| p > 0x10000)
    }

    fn name(&self, address: usize) -> Option<String> {
        let bytes: [u8; 32] = self.read(address)?;
        let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        Some(String::from_utf8_lossy(&bytes[..end]).into_owned())
    }
}

fn wide_eq(wide: &[u16], name: &str) -> bool {
    let end = wide.iter().position(|&c| c == 0).unwrap_or(wide.len());
    String::from_utf16_lossy(&wide[..end]).eq_ignore_ascii_case(name)
}

fn find_pid(name: &str) -> Option<u32> {
    unsafe {
        let snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
        if snap == INVALID_HANDLE_VALUE {
            return None;
        }
        let mut entry: PROCESSENTRY32W = mem::zeroed();
        entry.dwSize = mem::size_of::<PROCESSENTRY32W>() as u32;
        let mut result = None;
        let mut more = Process32FirstW(snap, &mut entry);
        while more != 0 {
            if wide_eq(&entry.szExeFile, name) {
                result = Some(entry.th32ProcessID);
                break;
            }
            more = Process32NextW(snap, &mut entry);
        }
        CloseHandle(snap);
        result
    }
}

fn module_base(pid: u32, name: &str) -> Option<(usize, usize)> {
    unsafe {
        let snap = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
        if snap == INVALID_HANDLE_VALUE {
            return None;
        }
        let mut entry: MODULEENTRY32W = mem::zeroed();
        entry.dwSize = mem::size_of::<MODULEENTRY32W>() as u32;
        let mut result = None;
        let mut more = Module32FirstW(snap, &mut entry);
        while more != 0 {
            if wide_eq(&entry.szModule, name) {
                result = Some((entry.modBaseAddr as usize, entry.modBaseSize as usize));
                break;
            }
            more = Module32NextW(snap, &mut entry);
        }
        CloseHandle(snap);
        result
    }
}

struct Entity {
    index: usize,
    address: usize,
    name: String,
}

/// Собирает все сущности. Шаг identity выбирается тот, что даёт больше совпадений.
fn entities(process: &Process, system: usize) -> Vec<Entity> {
    let mut result = Vec::new();
    for chunk_index in 0..CHUNK_COUNT {
        let Some(chunk) = process.pointer(system + CHUNKS + chunk_index * 8) else {
            continue;
        };
        let best = IDENTITY_STRIDES
            .iter()
            .map(|&stride| {
                let mut found = Vec::new();
                for i in 0..CHUNK_SIZE {
                    let identity = chunk + i * stride;
                    let Some(address) = process.pointer(identity) else {
                        continue;
                    };
                    // Сущность должна ссылаться обратно на свой identity.
                    if process.pointer(address + M_P_ENTITY) != Some(identity) {
                        continue;
                    }
                    let name = process
                        .pointer(identity + M_DESIGNER_NAME)
                        .and_then(|p| process.name(p))
                        .unwrap_or_default();
                    let index = chunk_index * CHUNK_SIZE + i;
                    found.push(Entity { index, address, name });
                }
                found
            })
            .max_by_key(Vec::len);
        result.extend(best.unwrap_or_default());
    }
    result
}

/// Сначала ищем по имени, затем через gamerules -> m_hGameModeEntity.
fn find_game_mode(process: &Process, offsets: &Offsets, list: &[Entity]) -> Option<usize> {
    if let Some(mode) = list.iter().find(|e| e.name.contains("base_game_mode")) {
        return Some(mode.address);
    }
    let (rules_offset, handle_offset) = (offsets.game_rules?, offsets.game_mode_handle?);
    list.iter()
        .filter(|e| e.name.contains("gamerules"))
        .find_map(|proxy| {
            let rules = process.pointer(proxy.address + rules_offset)?;
            let handle: u32 = process.read(rules + handle_offset)?;
            if handle == u32::MAX {
                return None;
            }
            let index = (handle & 0x7FFF) as usize;
            list.iter().find(|e| e.index == index).map(|e| e.address)
        })
}

#[repr(C)]
struct UnicodeString {
    length: u16,
    maximum_length: u16,
    buffer: *const u16,
}

#[link(name = "ntdll")]
extern "system" {
    fn NtQueryInformationProcess(
        process: HANDLE,
        class: u32,
        info: *mut c_void,
        length: u32,
        returned: *mut u32,
    ) -> i32;
}

/// Проверяет, что игра запущена с -high.
fn is_insecure(process: &Process) -> bool {
    const PROCESS_COMMAND_LINE_INFORMATION: u32 = 60;
    let mut buffer = vec![0u64; 9000]; // выровненный буфер
    let mut returned = 0;
    let status = unsafe {
        NtQueryInformationProcess(
            process.0,
            PROCESS_COMMAND_LINE_INFORMATION,
            buffer.as_mut_ptr().cast(),
            (buffer.len() * 8) as u32,
            &mut returned,
        )
    };
    if status < 0 {
        return false;
    }
    let line = unsafe {
        let text = &*(buffer.as_ptr() as *const UnicodeString);
        String::from_utf16_lossy(std::slice::from_raw_parts(text.buffer, text.length as usize / 2))
    };
    line.split_whitespace()
        .any(|a| a.trim_matches('"').eq_ignore_ascii_case("-high"))
}

struct Game {
    pid: u32,
    process: Process,
    client: usize,
    client_size: usize,
}

fn connect() -> Result<Game, String> {
    let pid = find_pid("dota2.exe").ok_or("dota2.exe не запущена")?;
    let access = PROCESS_VM_READ
        | PROCESS_VM_WRITE
        | PROCESS_VM_OPERATION
        | PROCESS_QUERY_LIMITED_INFORMATION;
    let handle = unsafe { OpenProcess(access, 0, pid) };
    if handle == ptr::null_mut() {
        return Err("нет доступа, запустите от администратора".into());
    }
    let process = Process(handle);
    if !is_insecure(&process) {
        return Err("запустите Доту с -high".into());
    }
    let (client, client_size) = module_base(pid, "client.dll").ok_or("client.dll не найдена")?;
    Ok(Game { pid, process, client, client_size })
}

// ---------------------------------------------------------------------------
// Dump: поиск оффсетов в памяти запущенной игры.
// ---------------------------------------------------------------------------

const USER_SPACE_END: usize = 0x7FFF_FFFF_0000;
const SCAN_CHUNK: usize = 1 << 20;

struct Region {
    base: usize,
    size: usize,
    protect: u32,
    kind: u32,
}

/// Читаемые закоммиченные регионы памяти в диапазоне [from, to).
fn regions(process: &Process, from: usize, to: usize) -> Vec<Region> {
    let mut result = Vec::new();
    let mut address = from;
    while address < to {
        let mut info: MEMORY_BASIC_INFORMATION = unsafe { mem::zeroed() };
        let got = unsafe {
            VirtualQueryEx(
                process.0,
                address as *const c_void,
                &mut info,
                mem::size_of::<MEMORY_BASIC_INFORMATION>(),
            )
        };
        if got == 0 || info.RegionSize == 0 {
            break;
        }
        let base = info.BaseAddress as usize;
        if info.State == MEM_COMMIT && info.Protect != 0 && info.Protect & (PAGE_GUARD | PAGE_NOACCESS) == 0 {
            let start = base.max(from);
            let end = base.saturating_add(info.RegionSize).min(to);
            if end > start {
                result.push(Region { base: start, size: end - start, protect: info.Protect, kind: info.Type });
            }
        }
        address = base.saturating_add(info.RegionSize);
    }
    result
}

/// Читает регионы кусками и отдаёт каждый кусок в `f` (с перекрытием `overlap` байт).
fn scan_regions<F: FnMut(usize, &[u8])>(process: &Process, list: &[Region], overlap: usize, mut f: F) {
    let mut buf = vec![0u8; SCAN_CHUNK + overlap];
    for region in list {
        let mut offset = 0;
        while offset < region.size {
            let len = (region.size - offset).min(SCAN_CHUNK + overlap);
            let address = region.base + offset;
            if process.read_into(address, &mut buf[..len]) {
                f(address, &buf[..len]);
            } else {
                // Часть страниц могла стать недоступной: читаем постранично.
                let mut page = 0;
                while page < len {
                    let n = (len - page).min(0x1000);
                    if process.read_into(address + page, &mut buf[page..page + n]) {
                        f(address + page, &buf[page..page + n]);
                    }
                    page += n;
                }
            }
            offset += SCAN_CHUNK;
        }
    }
}

fn read_cstr(process: &Process, address: usize, max: usize) -> Option<String> {
    let mut bytes = Vec::new();
    let mut piece = [0u8; 16];
    while bytes.len() < max {
        if !process.read_into(address + bytes.len(), &mut piece) {
            break;
        }
        if let Some(end) = piece.iter().position(|&b| b == 0) {
            bytes.extend_from_slice(&piece[..end]);
            return Some(String::from_utf8_lossy(&bytes).into_owned());
        }
        bytes.extend_from_slice(&piece);
    }
    None
}

fn is_identifier(text: &str) -> bool {
    text.len() >= 2 && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

const SCHEMA_CLASSES: [&str; 7] = [
    "C_DOTABaseGameMode",
    "C_DOTAGamerulesProxy",
    "C_DOTAGamerules",
    "C_FogController",
    "CFogController",
    "fogparams_t",
    "C_GradientFog",
];

/// Разбирает CSchemaClassInfo по адресу `base`: имя -> смещение для каждого поля.
fn parse_class(process: &Process, base: usize) -> Option<HashMap<String, usize>> {
    let module = read_cstr(process, process.pointer(base + 0x10)?, 32)?;
    if !module.to_ascii_lowercase().starts_with("client") {
        return None;
    }
    for &count_off in &[0x1Cusize, 0x1E, 0x20] {
        for &fields_off in &[0x28usize, 0x30, 0x20, 0x38] {
            let Some(count) = process.read::<u16>(base + count_off) else { continue };
            let count = count as usize;
            if count == 0 || count > 4096 {
                continue;
            }
            let Some(fields) = process.pointer(base + fields_off) else { continue };
            let read_field = |index: usize| -> Option<(String, usize)> {
                let entry = fields + index * 0x20;
                let name = read_cstr(process, process.pointer(entry)?, 64)?;
                process.pointer(entry + 8)?; // тип
                let offset: i32 = process.read(entry + 0x10)?;
                (is_identifier(&name) && (0..0x100000).contains(&offset)).then_some((name, offset as usize))
            };
            if !(0..count.min(3)).all(|i| read_field(i).is_some()) {
                continue;
            }
            let map: HashMap<String, usize> = (0..count).filter_map(read_field).collect();
            if !map.is_empty() {
                return Some(map);
            }
        }
    }
    None
}

const EXECUTABLE: u32 = 0x10 | 0x20 | 0x40 | 0x80;
const WRITABLE: u32 = 0x04 | 0x08 | 0x40 | 0x80;

/// Этап Dump для строки статуса: 1 — схема классов, 2 — список сущностей.
static DUMP_STAGE: AtomicU32 = AtomicU32::new(0);

type Classes = HashMap<&'static str, HashMap<String, usize>>;

/// Ищет в регионах указатели на найденные имена классов.
fn find_schema_hits(
    process: &Process,
    list: &[Region],
    strings: &HashMap<usize, usize>,
    low: usize,
    high: usize,
) -> Vec<(usize, usize)> {
    let mut hits = Vec::new();
    scan_regions(process, list, 0, |base, data| {
        for (i, chunk) in data.chunks_exact(8).enumerate() {
            let value = u64::from_le_bytes(chunk.try_into().unwrap()) as usize;
            if value >= low && value <= high {
                if let Some(&index) = strings.get(&value) {
                    hits.push((base + i * 8, index));
                }
            }
        }
    });
    hits
}

fn collect_classes(process: &Process, hits: &[(usize, usize)], result: &mut Classes) {
    for &(hit, index) in hits {
        // Указатель на имя лежит по смещению 0x8 внутри CSchemaClassInfo.
        if let Some(fields) = parse_class(process, hit - 8) {
            let entry = result.entry(SCHEMA_CLASSES[index]).or_default();
            for (name, offset) in fields {
                entry.entry(name).or_insert(offset);
            }
        }
    }
}

/// Ищет схемы нужных классов: имена в client.dll -> указатели на них -> поля.
fn schema_fields(process: &Process, client: usize, client_size: usize) -> Result<Classes, String> {
    let needles: Vec<Vec<u8>> = SCHEMA_CLASSES
        .iter()
        .map(|name| name.bytes().chain(Some(0)).collect())
        .collect();
    let mut strings: HashMap<usize, usize> = HashMap::new();
    // Имена лежат в данных образа, исполняемый код пропускаем.
    let image: Vec<Region> = regions(process, client, client + client_size)
        .into_iter()
        .filter(|r| r.protect & EXECUTABLE == 0)
        .collect();
    scan_regions(process, &image, 64, |base, data| {
        for (index, needle) in needles.iter().enumerate() {
            for pos in memchr::memmem::find_iter(data, needle) {
                if pos == 0 || data[pos - 1] == 0 {
                    strings.insert(base + pos, index);
                }
            }
        }
    });
    if strings.is_empty() {
        return Err("в client.dll не найдены имена классов".into());
    }
    let low = *strings.keys().min().unwrap();
    let high = *strings.keys().max().unwrap();

    let mut result = Classes::new();
    let mut hit_count = 0;

    // Сначала быстрый путь: статические описания в записываемых секциях client.dll.
    let statics: Vec<Region> = regions(process, client, client + client_size)
        .into_iter()
        .filter(|r| r.protect & WRITABLE != 0)
        .collect();
    let hits = find_schema_hits(process, &statics, &strings, low, high);
    hit_count += hits.len();
    collect_classes(process, &hits, &mut result);

    // Если камеры там нет — медленный путь: вся куча процесса.
    let complete = result
        .get("C_DOTABaseGameMode")
        .map_or(false, |f| f.contains_key("m_flCameraDistanceOverride"));
    if !complete {
        let heap: Vec<Region> = regions(process, 0, USER_SPACE_END)
            .into_iter()
            .filter(|r| r.kind == MEM_PRIVATE || r.kind == MEM_MAPPED)
            .collect();
        let hits = find_schema_hits(process, &heap, &strings, low, high);
        hit_count += hits.len();
        collect_classes(process, &hits, &mut result);
    }
    if result.is_empty() {
        return Err(format!(
            "схема классов не найдена (имён: {}, ссылок: {hit_count}, разобрано: 0)",
            strings.len()
        ));
    }
    Ok(result)
}

/// Дешёвая проверка CGameEntitySystem: среди первых записей чанка есть сущность со ссылкой на свой identity.
fn looks_like_entity_system(process: &Process, system: usize) -> bool {
    let Some(chunk) = process.pointer(system + CHUNKS) else { return false };
    for &stride in &IDENTITY_STRIDES {
        for i in 0..8usize {
            let identity = chunk + i * stride;
            if let Some(entity) = process.pointer(identity) {
                if process.pointer(entity + M_P_ENTITY) == Some(identity) {
                    return true;
                }
            }
        }
    }
    false
}

/// Ищет в записываемых секциях client.dll глобальный указатель на список сущностей.
fn find_entity_list(process: &Process, client: usize, client_size: usize) -> Option<usize> {
    let data: Vec<Region> = regions(process, client, client + client_size)
        .into_iter()
        .filter(|r| r.protect & WRITABLE != 0)
        .collect();
    let mut seen = HashSet::new();
    let mut candidates: Vec<(usize, usize)> = Vec::new(); // (адрес глобала, система)
    scan_regions(process, &data, 0, |base, bytes| {
        for (i, chunk) in bytes.chunks_exact(8).enumerate() {
            let value = u64::from_le_bytes(chunk.try_into().unwrap()) as usize;
            if value < 0x10000 || value > USER_SPACE_END || value % 8 != 0 || !seen.insert(value) {
                continue;
            }
            if looks_like_entity_system(process, value) {
                candidates.push((base + i * 8, value));
            }
        }
    });
    candidates
        .into_iter()
        .map(|(global, system)| (global, entities(process, system).len()))
        .filter(|&(_, count)| count >= 8)
        .max_by_key(|&(_, count)| count)
        .map(|(global, _)| global - client)
}

fn dump_offsets() -> Result<Offsets, String> {
    let game = connect()?;
    DUMP_STAGE.store(1, Relaxed);
    let fields = schema_fields(&game.process, game.client, game.client_size)?;
    let field = |class: &str, name: &str| fields.get(class).and_then(|f| f.get(name)).copied();
    let required = |class: &str, name: &str| {
        field(class, name).ok_or_else(|| match fields.get(class) {
            Some(list) => format!("не найдено поле {class}.{name} (полей в классе: {})", list.len()),
            None => format!("класс {class} не найден"),
        })
    };
    let field_any =
        |classes: &[&str], name: &str| classes.iter().find_map(|class| field(class, name));

    let camera_distance = required("C_DOTABaseGameMode", "m_flCameraDistanceOverride")?;
    let game_rules = field("C_DOTAGamerulesProxy", "m_pGameRules");
    let game_mode_handle = field("C_DOTAGamerules", "m_hGameModeEntity");

    // Туман — необязательная часть: если полей нет, переключатель просто отключается.
    let mut fog = Vec::new();
    if let (Some(base), Some(density)) = (
        field_any(&["C_FogController", "CFogController"], "m_fog"),
        field("fogparams_t", "maxdensity"),
    ) {
        fog.push(FogOffsets {
            entity_name: "env_fog_controller",
            density: base + density,
            lerp: field("fogparams_t", "maxdensityLerpTo").map(|o| base + o),
        });
    }
    if let Some(opacity) = field("C_GradientFog", "m_flFogMaxOpacity") {
        fog.push(FogOffsets { entity_name: "env_gradient_fog", density: opacity, lerp: None });
    }

    DUMP_STAGE.store(2, Relaxed);
    let entity_list = find_entity_list(&game.process, game.client, game.client_size)
        .ok_or("список сущностей не найден: загрузите карту и нажмите Dump снова")?;
    Ok(Offsets { fog, entity_list, camera_distance, game_rules, game_mode_handle })
}

enum DumpState {
    Idle,
    Running,
    Done(Result<Offsets, String>),
}

const DEFAULT_HOTKEY: u32 = 0x24; // Home
const FOG_MIN_DENSITY: f32 = 0.0;
const WINDOW_TITLE: &str = "camreader overlay";
const WM_TRAY: u32 = WM_APP + 1;
const TRAY_ID: u32 = 1;

static TRAY: OnceLock<(Arc<Shared>, egui::Context)> = OnceLock::new();
static TRAY_HWND: AtomicIsize = AtomicIsize::new(0);
static TASKBAR_CREATED: AtomicU32 = AtomicU32::new(0);
static WHEEL_HOOK_STATE: OnceLock<(Arc<Shared>, egui::Context)> = OnceLock::new();

fn wide(s: &str) -> Vec<u16> {
    s.encode_utf16().chain(Some(0)).collect()
}

/// Убирает окно из панели задач и Alt+Tab (стиль tool window).
fn setup_window() -> bool {
    unsafe {
        let hwnd = FindWindowW(ptr::null(), wide(WINDOW_TITLE).as_ptr());
        if hwnd.is_null() {
            return false;
        }
        // Центр основного монитора (в физических пикселях).
        let mut rect: RECT = mem::zeroed();
        if GetWindowRect(hwnd, &mut rect) != 0 {
            let x = (GetSystemMetrics(SM_CXSCREEN) - (rect.right - rect.left)) / 2;
            let y = (GetSystemMetrics(SM_CYSCREEN) - (rect.bottom - rect.top)) / 2;
            SetWindowPos(hwnd, ptr::null_mut(), x, y, 0, 0, SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE);
        }
        let old = GetWindowLongPtrW(hwnd, GWL_EXSTYLE);
        let new = (old | WS_EX_TOOLWINDOW as isize) & !(WS_EX_APPWINDOW as isize);
        if new != old {
            ShowWindow(hwnd, SW_HIDE);
            SetWindowLongPtrW(hwnd, GWL_EXSTYLE, new);
            ShowWindow(hwnd, SW_SHOWNA);
        }
        true
    }
}

fn toggle_overlay() {
    if let Some((shared, ctx)) = TRAY.get() {
        let visible = shared.visible.load(Relaxed);
        shared.visible.store(!visible, Relaxed);
        ctx.request_repaint();
    }
}

fn request_quit() {
    if let Some((shared, ctx)) = TRAY.get() {
        shared.quit.store(true, Relaxed);
        ctx.request_repaint();
    }
}

unsafe fn tray_data(hwnd: HWND) -> NOTIFYICONDATAW {
    let mut nid: NOTIFYICONDATAW = mem::zeroed();
    nid.cbSize = mem::size_of::<NOTIFYICONDATAW>() as u32;
    nid.hWnd = hwnd;
    nid.uID = TRAY_ID;
    nid
}

unsafe fn tray_add(hwnd: HWND) {
    let mut nid = tray_data(hwnd);
    nid.uFlags = NIF_MESSAGE | NIF_ICON | NIF_TIP;
    nid.uCallbackMessage = WM_TRAY;
    nid.hIcon = LoadIconW(ptr::null_mut(), IDI_APPLICATION);
    for (dst, src) in nid.szTip.iter_mut().zip("camreader".encode_utf16()) {
        *dst = src;
    }
    Shell_NotifyIconW(NIM_ADD, &nid);
}

fn tray_remove() {
    let hwnd = TRAY_HWND.load(Relaxed) as HWND;
    if !hwnd.is_null() {
        unsafe { Shell_NotifyIconW(NIM_DELETE, &tray_data(hwnd)) };
    }
}

unsafe fn tray_menu(hwnd: HWND) {
    let menu = CreatePopupMenu();
    AppendMenuW(menu, MF_STRING, 1, wide("Показать / скрыть меню").as_ptr());
    AppendMenuW(menu, MF_STRING, 2, wide("Выход").as_ptr());
    let mut point = POINT { x: 0, y: 0 };
    GetCursorPos(&mut point);
    SetForegroundWindow(hwnd);
    let command =
        TrackPopupMenu(menu, TPM_RETURNCMD | TPM_RIGHTBUTTON, point.x, point.y, 0, hwnd, ptr::null());
    PostMessageW(hwnd, WM_NULL, 0, 0);
    DestroyMenu(menu);
    match command {
        1 => toggle_overlay(),
        2 => request_quit(),
        _ => {}
    }
}

unsafe extern "system" fn tray_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    if msg == WM_TRAY {
        match (lparam as u32) & 0xFFFF {
            WM_LBUTTONUP => toggle_overlay(),
            WM_RBUTTONUP => tray_menu(hwnd),
            _ => {}
        }
        return 0;
    }
    // Проводник перезапустился — возвращаем иконку.
    if msg != 0 && msg == TASKBAR_CREATED.load(Relaxed) {
        tray_add(hwnd);
        return 0;
    }
    DefWindowProcW(hwnd, msg, wparam, lparam)
}

/// Скрытое окно с циклом сообщений для иконки в трее.
fn spawn_tray_thread(shared: Arc<Shared>, ctx: egui::Context) {
    let _ = TRAY.set((shared, ctx));
    thread::spawn(|| unsafe {
        let class = wide("camreader_tray");
        let instance = GetModuleHandleW(ptr::null());
        let class_def = WNDCLASSW {
            style: 0,
            lpfnWndProc: Some(tray_proc),
            cbClsExtra: 0,
            cbWndExtra: 0,
            hInstance: instance,
            hIcon: ptr::null_mut(),
            hCursor: ptr::null_mut(),
            hbrBackground: ptr::null_mut(),
            lpszMenuName: ptr::null(),
            lpszClassName: class.as_ptr(),
        };
        RegisterClassW(&class_def);
        let hwnd = CreateWindowExW(
            0,
            class.as_ptr(),
            class.as_ptr(),
            0,
            0,
            0,
            0,
            0,
            ptr::null_mut(),
            ptr::null_mut(),
            instance,
            ptr::null(),
        );
        if hwnd.is_null() {
            return;
        }
        TASKBAR_CREATED.store(RegisterWindowMessageW(wide("TaskbarCreated").as_ptr()), Relaxed);
        TRAY_HWND.store(hwnd as isize, Relaxed);
        tray_add(hwnd);
        let mut msg: MSG = mem::zeroed();
        while GetMessageW(&mut msg, ptr::null_mut(), 0, 0) > 0 {
            TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    });
}

unsafe extern "system" fn mouse_wheel_proc(code: i32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    if code >= 0 && wparam as u32 == WM_MOUSEWHEEL {
        if let Some((shared, ctx)) = WHEEL_HOOK_STATE.get() {
            let ctrl_down = (GetAsyncKeyState(VK_CONTROL as i32) as u16 & 0x8000) != 0;
            if ctrl_down {
                let info = &*(lparam as *const MSLLHOOKSTRUCT);
                let delta = ((info.mouseData >> 16) as i16) as i32;
                let steps = delta / 120;
                if steps != 0 {
                    // Прокрутка вниз (steps < 0) увеличивает значение.
                    shared.wheel_steps.fetch_add(-steps, Relaxed);
                    ctx.request_repaint();
                }
            }
        }
    }
    CallNextHookEx(ptr::null_mut(), code, wparam, lparam)
}

fn spawn_wheel_hook_thread(shared: Arc<Shared>, ctx: egui::Context) {
    let _ = WHEEL_HOOK_STATE.set((shared, ctx));
    thread::spawn(|| unsafe {
        let hook = SetWindowsHookExW(WH_MOUSE_LL, Some(mouse_wheel_proc), ptr::null_mut(), 0);
        if hook.is_null() {
            return;
        }
        let mut msg: MSG = mem::zeroed();
        while GetMessageW(&mut msg, ptr::null_mut(), 0, 0) > 0 {
            TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
        UnhookWindowsHookEx(hook);
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WheelMode {
    Off,
    CtrlScroll,
}

impl WheelMode {
    fn from_u64(v: Option<u64>) -> Self {
        match v {
            Some(1) => Self::CtrlScroll,
            _ => Self::Off,
        }
    }

    fn to_u64(self) -> u64 {
        match self {
            Self::Off => 0,
            Self::CtrlScroll => 1,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Off => "Выкл",
            Self::CtrlScroll => "Ctrl + Scroll",
        }
    }
}

struct ScrollAnim {
    start: Instant,
    duration: f32,
    from: f32,
    to: f32,
}

/// Состояние, общее для окна и потока опроса клавиш/мыши.
struct Shared {
    quit: AtomicBool,
    key: AtomicU32,
    visible: AtomicBool,
    capturing: AtomicBool,
    wheel_steps: AtomicI32,
}

fn vk_name(vk: u32) -> String {
    let fixed = match vk {
        0x08 => "Backspace",
        0x09 => "Tab",
        0x0D => "Enter",
        0x13 => "Pause",
        0x14 => "CapsLock",
        0x1B => "Esc",
        0x20 => "Space",
        0x21 => "PageUp",
        0x22 => "PageDown",
        0x23 => "End",
        0x24 => "Home",
        0x25 => "Left",
        0x26 => "Up",
        0x27 => "Right",
        0x28 => "Down",
        0x2C => "PrintScreen",
        0x2D => "Insert",
        0x2E => "Delete",
        0x6A => "Num *",
        0x6B => "Num +",
        0x6D => "Num -",
        0x6E => "Num .",
        0x6F => "Num /",
        0x90 => "NumLock",
        0x91 => "ScrollLock",
        0xA0 => "LShift",
        0xA1 => "RShift",
        0xA2 => "LCtrl",
        0xA3 => "RCtrl",
        0xA4 => "LAlt",
        0xA5 => "RAlt",
        0xBA => ";",
        0xBB => "=",
        0xBC => ",",
        0xBD => "-",
        0xBE => ".",
        0xBF => "/",
        0xC0 => "`",
        0xDB => "[",
        0xDC => "\\",
        0xDD => "]",
        0xDE => "'",
        _ => "",
    };
    if !fixed.is_empty() {
        return fixed.to_string();
    }
    match vk {
        0x30..=0x39 | 0x41..=0x5A => (vk as u8 as char).to_string(),
        0x60..=0x69 => format!("Num {}", vk - 0x60),
        0x70..=0x87 => format!("F{}", vk - 0x6F),
        _ => format!("VK 0x{vk:02X}"),
    }
}

/// Переключатель вкл/выкл.
fn toggle_switch(ui: &mut egui::Ui, on: &mut bool, allowed: bool) -> egui::Response {
    let sense = if allowed { egui::Sense::click() } else { egui::Sense::hover() };
    let (rect, mut response) = ui.allocate_exact_size(egui::vec2(38.0, 20.0), sense);
    if allowed && response.clicked() {
        *on = !*on;
        response.mark_changed();
    }
    let radius = rect.height() / 2.0;
    let background = if !allowed {
        egui::Color32::from_gray(55)
    } else if *on {
        egui::Color32::from_rgb(60, 170, 90)
    } else {
        egui::Color32::from_gray(90)
    };
    let center_x = if *on { rect.right() - radius } else { rect.left() + radius };
    ui.painter().rect_filled(rect, radius, background);
    ui.painter().circle_filled(
        egui::pos2(center_x, rect.center().y),
        radius - 2.5,
        if allowed { egui::Color32::WHITE } else { egui::Color32::from_gray(120) },
    );
    response
}

fn capitalize(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().collect::<String>() + chars.as_str(),
        None => String::new(),
    }
}

fn shorten(text: &str, max: usize) -> String {
    if text.chars().count() <= max {
        text.to_string()
    } else {
        text.chars().take(max - 1).collect::<String>() + "…"
    }
}

fn settings_path() -> Option<PathBuf> {
    std::env::current_exe().ok().map(|e| e.with_file_name("settings.json"))
}

fn load_setting(name: &str) -> Option<u64> {
    settings_path()
        .and_then(|p| fs::read_to_string(p).ok())
        .and_then(|text| serde_json::from_str::<Value>(&text).ok())
        .and_then(|json| json.get(name).and_then(Value::as_u64))
}

fn load_bool_setting(name: &str, default: bool) -> bool {
    settings_path()
        .and_then(|p| fs::read_to_string(p).ok())
        .and_then(|text| serde_json::from_str::<Value>(&text).ok())
        .and_then(|json| json.get(name).and_then(Value::as_bool))
        .unwrap_or(default)
}

fn load_hotkey() -> u32 {
    load_setting("hotkey")
        .map(|v| v as u32)
        .filter(|v| (8..=254).contains(v))
        .unwrap_or(DEFAULT_HOTKEY)
}

fn load_wheel_mode() -> WheelMode {
    WheelMode::from_u64(load_setting("wheel_mode"))
}

fn load_wheel_step() -> f32 {
    load_setting("wheel_step")
        .map(|v| v as f32)
        .filter(|v| WHEEL_STEPS.contains(v))
        .unwrap_or(10.0)
}

fn save_settings(hotkey: u32, wheel_mode: WheelMode, wheel_step: f32, smooth_scroll: bool) {
    let Some(path) = settings_path() else { return };
    // Дописываем в существующий файл, чтобы не стереть ручные настройки.
    let mut json = fs::read_to_string(&path)
        .ok()
        .and_then(|text| serde_json::from_str::<Value>(&text).ok())
        .filter(|v| v.is_object())
        .unwrap_or_else(|| serde_json::json!({}));
    json["hotkey"] = hotkey.into();
    json["wheel_mode"] = wheel_mode.to_u64().into();
    json["wheel_step"] = (wheel_step as u64).into();
    json["smooth_scroll"] = smooth_scroll.into();
    let _ = fs::write(path, json.to_string());
}

/// Глобальный опрос клавиш: работает, пока окно игры в фокусе.
fn spawn_key_thread(shared: Arc<Shared>, ctx: egui::Context) {
    thread::spawn(move || {
        let mut prev = [false; 256];
        loop {
            thread::sleep(Duration::from_millis(10));
            let mut now = [false; 256];
            for vk in 1..256usize {
                now[vk] = unsafe { GetAsyncKeyState(vk as i32) } < 0;
            }
            let pressed = |vk: usize| now[vk] && !prev[vk];

            if shared.capturing.load(Relaxed) {
                if pressed(0x1B) {
                    shared.capturing.store(false, Relaxed);
                } else if let Some(vk) =
                    (8..255usize).find(|&vk| !matches!(vk, 0x10..=0x12) && pressed(vk))
                {
                    shared.key.store(vk as u32, Relaxed);
                    shared.capturing.store(false, Relaxed);
                }
                ctx.request_repaint();
            } else if pressed(shared.key.load(Relaxed) as usize) {
                let visible = shared.visible.load(Relaxed);
                shared.visible.store(!visible, Relaxed);
                ctx.request_repaint();
            }
            prev = now;
        }
    });
}

fn is_dota_foreground(expected_pid: u32) -> bool {
    unsafe {
        let hwnd = GetForegroundWindow();
        if hwnd.is_null() {
            return false;
        }
        let mut pid = 0u32;
        GetWindowThreadProcessId(hwnd, &mut pid);
        pid == expected_pid
    }
}

struct App {
    offsets: Option<Offsets>,
    dump: Arc<Mutex<DumpState>>,
    dump_msg: String,
    game: Option<Game>,
    mode: Option<usize>,
    original: Option<f32>, // значение до нашей записи
    slider: f32,
    scroll_anim: Option<ScrollAnim>,
    enabled: bool,
    wheel_mode: WheelMode,
    wheel_step: f32,
    smooth_scroll: bool,
    saved_wheel_mode: WheelMode,
    saved_wheel_step: f32,
    saved_smooth_scroll: bool,
    confirm_exit: bool,
    allow_close: bool,
    status: String,
    last_scan: Option<Instant>,
    shared: Arc<Shared>,
    overlay_shown: bool,
    saved_key: u32,
    style_applied: bool,
    fog_targets: Vec<usize>, // адреса полей плотности; первый — опорный для чтения
    fog_saved: Vec<(usize, f32)>,
    fog_apply: bool,
}

impl App {
    fn scan(&mut self) {
        // Подключаемся заново, если игру закрыли.
        if let Some(game) = &self.game {
            if game.process.read::<u16>(game.client).is_none() {
                self.game = None;
                self.original = None;
                self.fog_targets.clear();
                self.fog_saved.clear();
            }
        }
        if self.game.is_none() {
            self.mode = None;
            match connect() {
                Ok(game) => self.game = Some(game),
                Err(e) => {
                    self.status = e;
                    return;
                }
            }
        }
        let Some(offsets) = &self.offsets else {
            self.status = "оффсеты не получены, нажмите Dump".into();
            return;
        };
        let Some(game) = &self.game else { return };
        let list = game
            .process
            .pointer(game.client + offsets.entity_list)
            .map(|system| entities(&game.process, system))
            .unwrap_or_default();
        let mode = find_game_mode(&game.process, offsets, &list);
        if mode != self.mode {
            self.original = None; // новая карта
            self.mode = mode;
        }
        // Поля плотности дымки у всех подходящих сущностей.
        let mut targets = Vec::new();
        for fog in &offsets.fog {
            for entity in list.iter().filter(|e| e.name.contains(fog.entity_name)) {
                targets.push(entity.address + fog.density);
                if let Some(lerp) = fog.lerp {
                    targets.push(entity.address + lerp);
                }
            }
        }
        if targets != self.fog_targets {
            self.fog_saved.clear(); // новая карта: старые адреса недействительны
            self.fog_targets = targets;
        }
        self.status = match mode {
            Some(_) => "подключено".into(),
            None => format!("игровой режим не найден (сущностей: {})", list.len()),
        };
    }

    fn start_dump(&mut self, ctx: &egui::Context) {
        {
            let mut state = self.dump.lock().unwrap();
            if matches!(*state, DumpState::Running) {
                return;
            }
            *state = DumpState::Running;
        }
        DUMP_STAGE.store(0, Relaxed);
        self.dump_msg = "Dump: подключение…".into();
        let state = self.dump.clone();
        let ctx = ctx.clone();
        thread::spawn(move || {
            let result = std::panic::catch_unwind(dump_offsets)
                .unwrap_or_else(|_| Err("внутренняя ошибка при поиске".into()));
            *state.lock().unwrap() = DumpState::Done(result);
            ctx.request_repaint();
        });
    }

    fn poll_dump(&mut self) {
        let finished = {
            let mut state = self.dump.lock().unwrap();
            if matches!(*state, DumpState::Done(_)) {
                mem::replace(&mut *state, DumpState::Idle)
            } else {
                if matches!(*state, DumpState::Running) {
                    self.dump_msg = match DUMP_STAGE.load(Relaxed) {
                        1 => "Dump: поиск схемы классов…",
                        2 => "Dump: поиск списка сущностей…",
                        _ => "Dump: подключение…",
                    }
                    .into();
                }
                return;
            }
        };
        if let DumpState::Done(result) = finished {
            match result {
                Ok(offsets) => {
                    // Возвращаем игре прежние значения, пока старые оффсеты ещё действуют.
                    self.restore();
                    self.restore_fog();
                    self.offsets = Some(offsets);
                    self.mode = None;
                    self.fog_targets.clear();
                    self.fog_saved.clear();
                    self.last_scan = None;
                    self.dump_msg = "Dump: оффсеты получены".into();
                }
                Err(e) => self.dump_msg = format!("Dump: {e}"),
            }
        }
    }

    fn value_address(&self) -> Option<(&Process, usize)> {
        let game = self.game.as_ref()?;
        Some((&game.process, self.mode? + self.offsets.as_ref()?.camera_distance))
    }

    fn fog_write(&mut self) {
        let Some(game) = &self.game else { return };
        if self.fog_saved.is_empty() {
            for &address in &self.fog_targets {
                if let Some(value) = game.process.read::<f32>(address) {
                    self.fog_saved.push((address, value));
                }
            }
        }
        for &address in &self.fog_targets {
            if game.process.read::<f32>(address) != Some(FOG_MIN_DENSITY) {
                game.process.write_f32(address, FOG_MIN_DENSITY);
            }
        }
    }

    fn restore_fog(&mut self) {
        if let Some(game) = &self.game {
            for &(address, value) in &self.fog_saved {
                game.process.write_f32(address, value);
            }
        }
        self.fog_saved.clear();
    }

    fn restore(&mut self) {
        if let (Some(value), Some((process, address))) = (self.original, self.value_address()) {
            process.write_f32(address, value);
        }
        self.original = None;
    }
}

impl eframe::App for App {
    fn clear_color(&self, _visuals: &egui::Visuals) -> [f32; 4] {
        egui::Rgba::TRANSPARENT.to_array()
    }

    fn update(&mut self, ctx: &egui::Context, _frame: &mut eframe::Frame) {
        self.poll_dump();
        if self.offsets.is_none() {
            self.enabled = false; // без оффсетов включать нечего
        }
        if !self.enabled {
            self.last_scan = None; // при включении сразу пересканируем
        } else if self.last_scan.map_or(true, |t| t.elapsed() >= Duration::from_secs(1)) {
            self.scan();
            self.last_scan = Some(Instant::now());
        }

        let pending_steps = self.shared.wheel_steps.swap(0, Relaxed);
        if self.enabled
            && self.wheel_mode == WheelMode::CtrlScroll
            && pending_steps != 0
            && self.game.as_ref().map_or(false, |g| is_dota_foreground(g.pid))
        {
            let base = self.scroll_anim.as_ref().map_or(self.slider, |a| a.to);
            let target = (base + pending_steps as f32 * self.wheel_step).clamp(SLIDER_MIN, SLIDER_MAX);
            if self.smooth_scroll {
                self.scroll_anim = Some(ScrollAnim {
                    start: Instant::now(),
                    duration: SMOOTH_SCROLL_DURATION,
                    from: self.slider,
                    to: target,
                });
            } else {
                self.scroll_anim = None;
                self.slider = target;
            }
        }

        let mut animating = false;
        if let Some(anim) = self.scroll_anim.take() {
            if !self.smooth_scroll || !self.enabled || self.wheel_mode != WheelMode::CtrlScroll {
                self.slider = anim.to.clamp(SLIDER_MIN, SLIDER_MAX);
            } else {
                let t = (anim.start.elapsed().as_secs_f32() / anim.duration).clamp(0.0, 1.0);
                // Медленно в начале, быстрее к концу движения.
                let eased = t.powf(1.8);
                self.slider = (anim.from + (anim.to - anim.from) * eased).clamp(SLIDER_MIN, SLIDER_MAX);
                if t < 1.0 {
                    animating = true;
                    self.scroll_anim = Some(anim);
                }
            }
        }

        let current = self.value_address().and_then(|(p, a)| p.read::<f32>(a));

        if !self.style_applied {
            self.style_applied = setup_window();
        }
        // Любая попытка выхода (кнопка, трей, Alt+F4) сначала спрашивает подтверждение.
        let mut ask_exit = self.shared.quit.swap(false, Relaxed);
        if ctx.input(|i| i.viewport().close_requested()) && !self.allow_close {
            ctx.send_viewport_cmd(egui::ViewportCommand::CancelClose);
            ask_exit = true;
        }
        if ask_exit {
            self.confirm_exit = true;
            self.shared.visible.store(true, Relaxed);
        }
        let fog_available = !self.fog_targets.is_empty();

        // Скрытое меню — прозрачное окно, пропускающее клики в игру.
        let visible = self.shared.visible.load(Relaxed);
        if visible != self.overlay_shown {
            ctx.send_viewport_cmd(egui::ViewportCommand::MousePassthrough(!visible));
            self.overlay_shown = visible;
        }

        let key = self.shared.key.load(Relaxed);
        if key != self.saved_key
            || self.wheel_mode != self.saved_wheel_mode
            || self.wheel_step != self.saved_wheel_step
            || self.smooth_scroll != self.saved_smooth_scroll
        {
            save_settings(key, self.wheel_mode, self.wheel_step, self.smooth_scroll);
            self.saved_key = key;
            self.saved_wheel_mode = self.wheel_mode;
            self.saved_wheel_step = self.wheel_step;
            self.saved_smooth_scroll = self.smooth_scroll;
        }

        let status_text = if self.enabled {
            capitalize(&self.status)
        } else {
            "Выключено".to_string()
        };

        let frame = if visible {
            egui::Frame::none()
                .fill(egui::Color32::from_rgba_unmultiplied(22, 22, 28, 235))
                .stroke(egui::Stroke::new(1.0, egui::Color32::from_gray(70)))
                .rounding(8.0)
                .inner_margin(10.0)
        } else {
            egui::Frame::none()
        };

        egui::CentralPanel::default().frame(frame).show(ctx, |ui| {
            if !visible {
                return;
            }
            if self.confirm_exit {
                ui.vertical_centered(|ui| {
                    ui.add_space(50.0);
                    ui.heading("Выйти из приложения?");
                    ui.add_space(16.0);
                    ui.horizontal(|ui| {
                        ui.add_space((ui.available_width() - 148.0) / 2.0);
                        if ui.add_sized([70.0, 26.0], egui::Button::new("Да")).clicked() {
                            self.allow_close = true;
                            ctx.send_viewport_cmd(egui::ViewportCommand::Close);
                        }
                        if ui.add_sized([70.0, 26.0], egui::Button::new("Нет")).clicked() {
                            self.confirm_exit = false;
                        }
                    });
                });
                return;
            }
            ui.horizontal(|ui| {
                let title = egui::Label::new(egui::RichText::new(shorten(&status_text, 24)).strong())
                    .sense(egui::Sense::click_and_drag());
                if ui.add(title).on_hover_text(status_text.as_str()).drag_started() {
                    ctx.send_viewport_cmd(egui::ViewportCommand::StartDrag);
                }
                ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                    let has_offsets = self.offsets.is_some();
                    let switch = toggle_switch(ui, &mut self.enabled, has_offsets);
                    if !has_offsets {
                        switch.on_hover_text("Сначала нажмите Dump");
                    }
                    let running = matches!(*self.dump.lock().unwrap(), DumpState::Running);
                    let label = if running { "Dump…" } else { "Dump" };
                    let button = ui
                        .add_enabled(!running, egui::Button::new(label))
                        .on_hover_text("Найти оффсеты в запущенной игре (нужна загруженная карта)");
                    if button.clicked() {
                        self.start_dump(ctx);
                    }
                });
            });
            if !self.dump_msg.is_empty() {
                ui.small(shorten(&self.dump_msg, 70));
            }
            ui.separator();
            ui.add_enabled_ui(self.enabled, |ui| {
                match current {
                    Some(d) if d > 0.0 => ui.heading(format!("Дальность камеры: {d:.0}")),
                    Some(d) => ui.heading(format!("Переопределение не задано ({d})")),
                    None => ui.heading("Нет значения"),
                };
                if ui
                    .add(
                        egui::Slider::new(&mut self.slider, SLIDER_MIN..=SLIDER_MAX)
                            .step_by(self.wheel_step as f64),
                    )
                    .drag_started()
                {
                    self.scroll_anim = None;
                }
                ui.horizontal(|ui| {
                    ui.label("Колесо:");
                    ui.radio_value(&mut self.wheel_mode, WheelMode::Off, WheelMode::Off.label());
                    ui.radio_value(
                        &mut self.wheel_mode,
                        WheelMode::CtrlScroll,
                        WheelMode::CtrlScroll.label(),
                    );
                });
                ui.add_enabled_ui(self.wheel_mode == WheelMode::CtrlScroll, |ui| {
                    ui.horizontal(|ui| {
                        ui.label("Шаг:");
                        egui::ComboBox::from_id_source("wheel_step_combo")
                            .selected_text(format!("{:.0}", self.wheel_step))
                            .show_ui(ui, |ui| {
                                for step in WHEEL_STEPS {
                                    ui.selectable_value(
                                        &mut self.wheel_step,
                                        step,
                                        format!("{step:.0}"),
                                    );
                                }
                            });
                        ui.checkbox(&mut self.smooth_scroll, "Плавное изменение скрола");
                    });
                });
                ui.add_enabled(
                    fog_available,
                    egui::Checkbox::new(&mut self.fog_apply, "Отключить дымку"),
                );
            });
            ui.separator();
            ui.horizontal(|ui| {
                ui.label("Клавиша меню:");
                let capturing = self.shared.capturing.load(Relaxed);
                let text = if capturing {
                    "Нажмите клавишу... (Esc — отмена)".to_string()
                } else {
                    vk_name(key)
                };
                if ui.button(text).clicked() && !capturing {
                    self.shared.capturing.store(true, Relaxed);
                }
            });
            if ui.button("Выход").clicked() {
                self.confirm_exit = true;
            }
        });

        if self.enabled {
            if let Some(value) = current {
                if self.original.is_none() {
                    self.original = Some(value);
                }
                if value != self.slider {
                    if let Some((process, address)) = self.value_address() {
                        process.write_f32(address, self.slider);
                    }
                }
            }
        } else if self.original.is_some() {
            self.restore();
        }

        if self.enabled && self.fog_apply && fog_available {
            self.fog_write();
        } else if !self.fog_saved.is_empty() {
            self.restore_fog();
        }

        if animating {
            ctx.request_repaint_after(Duration::from_millis(16));
        } else {
            ctx.request_repaint_after(Duration::from_millis(100));
        }
    }

    fn on_exit(&mut self, _gl: Option<&eframe::glow::Context>) {
        self.restore();
        self.restore_fog();
        tray_remove();
    }
}

fn run() -> Result<(), String> {
    let hotkey = load_hotkey();
    let wheel_mode = load_wheel_mode();
    let wheel_step = load_wheel_step();
    let smooth_scroll = load_bool_setting("smooth_scroll", true);
    let shared = Arc::new(Shared {
        quit: AtomicBool::new(false),
        key: AtomicU32::new(hotkey),
        visible: AtomicBool::new(true),
        capturing: AtomicBool::new(false),
        wheel_steps: AtomicI32::new(0),
    });
    let options = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_title(WINDOW_TITLE)
            .with_inner_size([440.0, 310.0])
            .with_decorations(false)
            .with_transparent(true)
            .with_always_on_top()
            .with_resizable(false),
        ..Default::default()
    };
    eframe::run_native(
        "camreader",
        options,
        Box::new(move |cc| {
            spawn_key_thread(shared.clone(), cc.egui_ctx.clone());
            spawn_tray_thread(shared.clone(), cc.egui_ctx.clone());
            spawn_wheel_hook_thread(shared.clone(), cc.egui_ctx.clone());
            Ok(Box::new(App {
                offsets: None,
                dump: Arc::new(Mutex::new(DumpState::Idle)),
                dump_msg: String::new(),
                game: None,
                mode: None,
                original: None,
                slider: 1200.0,
                scroll_anim: None,
                enabled: false,
                wheel_mode,
                wheel_step,
                smooth_scroll,
                saved_wheel_mode: wheel_mode,
                saved_wheel_step: wheel_step,
                saved_smooth_scroll: smooth_scroll,
                confirm_exit: false,
                allow_close: false,
                status: String::new(),
                last_scan: None,
                shared,
                overlay_shown: true,
                saved_key: hotkey,
                style_applied: false,
                fog_targets: Vec::new(),
                fog_saved: Vec::new(),
                fog_apply: false,
            }))
        }),
    )
    .map_err(|e| format!("не удалось открыть окно: {e}"))
}

fn show_error(text: &str) {
    unsafe {
        MessageBoxW(
            ptr::null_mut(),
            wide(text).as_ptr(),
            wide("camreader").as_ptr(),
            MB_OK | MB_ICONERROR,
        );
    }
}

fn main() {
    if let Err(e) = run() {
        show_error(&format!("Ошибка: {e}"));
        std::process::exit(1);
    }
}