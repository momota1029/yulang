//! Narrow boundary for the HDF5 high-level dimension-scale API and
//! fixed strings whose width is known only from the file. All HDF5 calls
//! participate in the same lock as the Rust bindings.
use std::ffi::{CStr, c_char, c_int, c_uint, c_void};
use std::ops::Range;

use anyhow::{Context, Result, ensure};
use hdf5::sync::sync;
use hdf5::types::TypeDescriptor;
use hdf5::{Attribute, Dataset, Dataspace, Datatype};
use hdf5_sys::h5::herr_t;
use hdf5_sys::h5a::H5Aread;
use hdf5_sys::h5d::H5Dread;
use hdf5_sys::h5i::{H5Iinc_ref, hid_t};
use hdf5_sys::h5p::H5P_DEFAULT;

// H5DSpublic.h. The hl feature of hdf5-metno-sys links this library.
unsafe extern "C" {
    fn H5DSset_scale(id: hid_t, name: *const c_char) -> herr_t;
    fn H5DSattach_scale(id: hid_t, scale: hid_t, axis: c_uint) -> herr_t;
    fn H5DSget_num_scales(id: hid_t, axis: c_uint) -> c_int;
    fn H5DSiterate_scales(
        id: hid_t,
        axis: c_uint,
        index: *mut c_int,
        visit: unsafe extern "C" fn(hid_t, c_uint, hid_t, *mut c_void) -> herr_t,
        context: *mut c_void,
    ) -> herr_t;
}

pub fn attach(data: &Dataset, ids: &Dataset, axis: u32, label: &CStr) -> Result<()> {
    // SAFETY: both datasets and the NUL-terminated label outlive the calls.
    sync(|| unsafe {
        ensure!(
            H5DSset_scale(ids.id(), label.as_ptr()) >= 0,
            "cannot name dimension scale"
        );
        ensure!(
            H5DSattach_scale(data.id(), ids.id(), axis) >= 0,
            "cannot attach dimension scale"
        );
        Ok(())
    })
}

// SAFETY: only passed to H5DSiterate_scales below. Returning a positive
// value stops iteration immediately, so this transfers exactly one ref.
unsafe extern "C" fn retain(_: hid_t, _: c_uint, id: hid_t, context: *mut c_void) -> herr_t {
    unsafe {
        if H5Iinc_ref(id) < 0 {
            return -1;
        }
        context.cast::<hid_t>().write(id);
    }
    1
}

pub fn one(data: &Dataset, axis: u32) -> Result<Option<Dataset>> {
    // SAFETY: the callback is synchronous. It receives a pointer to the
    // live result slot and retains its dataset before the iterator closes
    // its own reference. from_id takes ownership of that additional ref.
    sync(|| unsafe {
        let count = H5DSget_num_scales(data.id(), axis);
        ensure!(count >= 0, "cannot inspect dimension scales");
        if count == 0 {
            return Ok(None);
        }
        ensure!(
            count == 1,
            "multiple dimension scales, specify an ID dataset"
        );
        let mut index = 0;
        let mut id: hid_t = -1;
        let status = H5DSiterate_scales(data.id(), axis, &mut index, retain, (&raw mut id).cast());
        ensure!(id >= 0, "cannot read dimension scale");
        let scale: Dataset = hdf5::from_id(id)?;
        ensure!(status >= 0, "dimension scale iteration failed");
        Ok(Some(scale))
    })
}

fn fixed_buffer(dtype: &Datatype, count: usize) -> Result<Vec<u8>> {
    ensure!(
        matches!(
            dtype.to_descriptor()?,
            TypeDescriptor::FixedAscii(_) | TypeDescriptor::FixedUnicode(_)
        ),
        "expected fixed-length strings"
    );
    let len = dtype
        .size()
        .checked_mul(count)
        .context("string block is too large")?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len)?;
    bytes.resize(len, 0);
    Ok(bytes)
}

pub fn fixed_ids(ds: &Dataset, span: Range<usize>) -> Result<Vec<String>> {
    if span.is_empty() {
        return Ok(Vec::new());
    }
    let dtype = ds.dtype()?;
    let mut bytes = fixed_buffer(&dtype, span.len())?;
    let memory = Dataspace::try_new([span.len()])?;
    let file = ds.space()?.select(span)?;
    // SAFETY: the memory dataspace has exactly count fixed-size elements
    // of the checked type and the output buffer is count * dtype.size().
    let status = sync(|| unsafe {
        H5Dread(
            ds.id(),
            dtype.id(),
            memory.id(),
            file.id(),
            H5P_DEFAULT,
            bytes.as_mut_ptr().cast(),
        )
    });
    ensure!(status >= 0, "cannot read fixed-length IDs");
    bytes.chunks_exact(dtype.size()).map(decode).collect()
}

pub fn fixed_tag(attr: &Attribute) -> Result<String> {
    let dtype = attr.dtype()?;
    ensure!(
        attr.shape().iter().all(|&n| n == 1) && attr.size() == 1,
        "expected one string"
    );
    let mut bytes = fixed_buffer(&dtype, 1)?;
    // SAFETY: the attribute has one fixed-size element, read with its
    // original type into an allocation of exactly that size.
    let status = sync(|| unsafe { H5Aread(attr.id(), dtype.id(), bytes.as_mut_ptr().cast()) });
    ensure!(status >= 0, "cannot read string attribute");
    decode(&bytes)
}

fn decode(bytes: &[u8]) -> Result<String> {
    // rhdf5 can put UTF-8 bytes into a fixed-width ASCII string.
    Ok(std::str::from_utf8(bytes)?
        .trim_end_matches('\0')
        .to_owned())
}
