//! The card's driver: the few CUDA driver calls the level needs, each checked into a `Result` that carries the driver's own name
//! for its fault. The whole unsafe surface of the crate is here.
#![allow(non_camel_case_types, unsafe_code)]

use core::ffi::{c_char, c_int, c_uint, c_void};
use core::marker::PhantomData;
use std::ffi::{CStr, CString};

type CUresult = c_int;
type CUdevice = c_int;
type CUdeviceptr = u64;
type Handle = *mut c_void;

#[link(name = "cuda")]
unsafe extern "C" {
    fn cuInit(flags: c_uint) -> CUresult;
    fn cuDeviceGet(device: *mut CUdevice, ordinal: c_int) -> CUresult;
    fn cuDeviceGetName(name: *mut c_char, len: c_int, dev: CUdevice) -> CUresult;
    fn cuDeviceGetAttribute(value: *mut c_int, attribute: c_int, dev: CUdevice) -> CUresult;
    fn cuCtxCreate_v2(ctx: *mut Handle, flags: c_uint, dev: CUdevice) -> CUresult;
    fn cuCtxDestroy_v2(ctx: Handle) -> CUresult;
    fn cuCtxSynchronize() -> CUresult;
    fn cuModuleLoadData(module: *mut Handle, image: *const c_void) -> CUresult;
    fn cuModuleUnload(module: Handle) -> CUresult;
    fn cuModuleGetFunction(f: *mut Handle, module: Handle, name: *const c_char) -> CUresult;
    fn cuMemAlloc_v2(ptr: *mut CUdeviceptr, bytes: usize) -> CUresult;
    fn cuMemFree_v2(ptr: CUdeviceptr) -> CUresult;
    fn cuMemcpyHtoD_v2(dst: CUdeviceptr, src: *const c_void, bytes: usize) -> CUresult;
    fn cuMemcpyDtoH_v2(dst: *mut c_void, src: CUdeviceptr, bytes: usize) -> CUresult;
    fn cuMemsetD32_v2(dst: CUdeviceptr, value: c_uint, n: usize) -> CUresult;
    fn cuMemGetInfo_v2(free: *mut usize, total: *mut usize) -> CUresult;
    #[allow(clippy::too_many_arguments)]
    fn cuLaunchKernel(
        f: Handle,
        gx: c_uint,
        gy: c_uint,
        gz: c_uint,
        bx: c_uint,
        by: c_uint,
        bz: c_uint,
        shared: c_uint,
        stream: Handle,
        params: *mut *mut c_void,
        extra: *mut *mut c_void,
    ) -> CUresult;
    fn cuGetErrorName(err: CUresult, s: *mut *const c_char) -> CUresult;
    fn cuFuncSetAttribute(f: Handle, attribute: c_int, value: c_int) -> CUresult;
}

/// A driver fault, named by the driver.
#[derive(Debug)]
pub struct Fault {
    pub call: &'static str,
    pub name: String,
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.call, self.name)
    }
}

impl std::error::Error for Fault {}

pub type Result<T> = std::result::Result<T, Fault>;

fn check(code: CUresult, call: &'static str) -> Result<()> {
    if code == 0 {
        return Ok(());
    }
    let mut p: *const c_char = core::ptr::null();
    // SAFETY: the driver writes a static string's address or leaves the null.
    let name = unsafe {
        if cuGetErrorName(code, &mut p) == 0 && !p.is_null() {
            CStr::from_ptr(p).to_string_lossy().into_owned()
        } else {
            format!("fault {code}")
        }
    };
    Err(Fault { call, name })
}

/// The card: one device and its context, current on the thread that opened it.
pub struct Card {
    ctx: Handle,
    pub name: String,
    pub multiprocessors: u32,
}

impl Card {
    pub fn open() -> Result<Card> {
        let mut dev: CUdevice = 0;
        let mut buf = [0 as c_char; 256];
        let mut ctx: Handle = core::ptr::null_mut();
        let mut sms: c_int = 0;
        // SAFETY: each call writes only through the pointers given, which address live locals of the stated sizes.
        unsafe {
            check(cuInit(0), "cuInit")?;
            check(cuDeviceGet(&mut dev, 0), "cuDeviceGet")?;
            check(cuDeviceGetName(buf.as_mut_ptr(), buf.len() as c_int, dev), "cuDeviceGetName")?;
            check(cuDeviceGetAttribute(&mut sms, 16, dev), "cuDeviceGetAttribute(multiprocessors)")?;
            check(cuCtxCreate_v2(&mut ctx, 0, dev), "cuCtxCreate")?;
        }
        // SAFETY: the driver wrote a NUL-terminated name into `buf`.
        let name = unsafe { CStr::from_ptr(buf.as_ptr()) }.to_string_lossy().into_owned();
        Ok(Card { ctx, name, multiprocessors: sms as u32 })
    }

    /// Free and total bytes of the card's memory.
    pub fn memory(&self) -> Result<(usize, usize)> {
        let (mut free, mut total) = (0usize, 0usize);
        // SAFETY: writes two locals.
        unsafe { check(cuMemGetInfo_v2(&mut free, &mut total), "cuMemGetInfo")? };
        Ok((free, total))
    }

    pub fn sync(&self) -> Result<()> {
        // SAFETY: no pointers.
        unsafe { check(cuCtxSynchronize(), "cuCtxSynchronize") }
    }
}

impl Drop for Card {
    fn drop(&mut self) {
        // SAFETY: the context was created by `open` and is destroyed once.
        unsafe {
            let _ = cuCtxDestroy_v2(self.ctx);
        }
    }
}

/// A loaded image of kernels.
pub struct Module {
    module: Handle,
}

impl Module {
    pub fn load(ptx: &[u8]) -> Result<Module> {
        let mut image = ptx.to_vec();
        image.push(0);
        let mut module: Handle = core::ptr::null_mut();
        // SAFETY: `image` is a NUL-terminated PTX text that outlives the call.
        unsafe { check(cuModuleLoadData(&mut module, image.as_ptr() as *const c_void), "cuModuleLoadData")? };
        Ok(Module { module })
    }

    pub fn kernel(&self, name: &str) -> Result<Kernel<'_>> {
        let cname = CString::new(name).map_err(|_| Fault { call: "kernel name", name: name.into() })?;
        let mut f: Handle = core::ptr::null_mut();
        // SAFETY: `cname` is NUL-terminated and the module is loaded.
        unsafe { check(cuModuleGetFunction(&mut f, self.module, cname.as_ptr()), "cuModuleGetFunction")? };
        Ok(Kernel { f, _m: PhantomData })
    }
}

impl Drop for Module {
    fn drop(&mut self) {
        // SAFETY: unloaded once.
        unsafe {
            let _ = cuModuleUnload(self.module);
        }
    }
}

/// One kernel of a loaded image.
pub struct Kernel<'m> {
    f: Handle,
    _m: PhantomData<&'m Module>,
}

/// A kernel's argument: a value copied into the launch. Implemented for the plain values a kernel takes and for the structs that
/// mirror a kernel's (`arg!`), never for references: a blanket implementation would make a reference its own argument.
pub trait Arg {
    fn ptr(&self) -> *mut c_void {
        self as *const Self as *mut c_void
    }
}

#[macro_export]
macro_rules! arg {
    ($($t:ty),*) => { $(impl $crate::driver::Arg for $t {})* };
}

arg!(u32, u64, i32, i64);

impl Kernel<'_> {
    /// Allow `bytes` of dynamic shared memory a block (past the default 48 KB where the card allows it).
    pub fn allow_shared(&self, bytes: u32) -> Result<()> {
        // SAFETY: a plain attribute set on a loaded function. 8 = CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES.
        unsafe { check(cuFuncSetAttribute(self.f, 8, bytes as c_int), "cuFuncSetAttribute") }
    }

    /// Launch on the default stream: `grid` blocks of `block` threads with `shared` bytes of dynamic shared memory.
    pub fn launch(&self, grid: u32, block: u32, shared: u32, args: &[&dyn Arg]) -> Result<()> {
        let mut params: Vec<*mut c_void> = args.iter().map(|a| (*a).ptr()).collect();
        // SAFETY: each parameter addresses a live value of the kernel's declared argument type (the caller's contract, stated
        // beside each launch); the driver copies them before returning.
        unsafe {
            check(
                cuLaunchKernel(
                    self.f,
                    grid,
                    1,
                    1,
                    block,
                    1,
                    1,
                    shared,
                    core::ptr::null_mut(),
                    params.as_mut_ptr(),
                    core::ptr::null_mut(),
                ),
                "cuLaunchKernel",
            )
        }
    }
}

/// A typed allocation on the card.
pub struct Buffer<T> {
    pub ptr: u64,
    pub len: usize,
    _t: PhantomData<T>,
}

impl<T: Copy + Default> Buffer<T> {
    /// `len` elements, zeroed.
    pub fn zeroed(len: usize) -> Result<Buffer<T>> {
        let bytes = len.max(1) * core::mem::size_of::<T>();
        let mut ptr: CUdeviceptr = 0;
        // SAFETY: writes the new address; the memset covers exactly the allocation (sizes are whole dwords: callers use 4- and
        // 8-byte element types).
        unsafe {
            check(cuMemAlloc_v2(&mut ptr, bytes), "cuMemAlloc")?;
            check(cuMemsetD32_v2(ptr, 0, bytes / 4), "cuMemsetD32")?;
        }
        Ok(Buffer { ptr, len, _t: PhantomData })
    }

    pub fn from(src: &[T]) -> Result<Buffer<T>> {
        let b = Buffer::zeroed(src.len())?;
        b.put(0, src)?;
        Ok(b)
    }

    pub fn put(&self, at: usize, src: &[T]) -> Result<()> {
        assert!(at + src.len() <= self.len, "a write past the buffer");
        if src.is_empty() {
            return Ok(());
        }
        let size = core::mem::size_of::<T>();
        // SAFETY: the range lies inside the allocation (asserted) and `src` is readable for its length.
        unsafe {
            check(
                cuMemcpyHtoD_v2(self.ptr + (at * size) as u64, src.as_ptr() as *const c_void, core::mem::size_of_val(src)),
                "cuMemcpyHtoD",
            )
        }
    }

    pub fn get(&self, at: usize, dst: &mut [T]) -> Result<()> {
        assert!(at + dst.len() <= self.len, "a read past the buffer");
        if dst.is_empty() {
            return Ok(());
        }
        let size = core::mem::size_of::<T>();
        // SAFETY: the range lies inside the allocation (asserted) and `dst` is writable for its length.
        unsafe {
            check(
                cuMemcpyDtoH_v2(dst.as_mut_ptr() as *mut c_void, self.ptr + (at * size) as u64, core::mem::size_of_val(dst)),
                "cuMemcpyDtoH",
            )
        }
    }

    pub fn all(&self) -> Result<Vec<T>> {
        let mut v = vec![T::default(); self.len];
        self.get(0, &mut v)?;
        Ok(v)
    }
}

impl<T> Drop for Buffer<T> {
    fn drop(&mut self) {
        // SAFETY: freed once.
        unsafe {
            let _ = cuMemFree_v2(self.ptr);
        }
    }
}
