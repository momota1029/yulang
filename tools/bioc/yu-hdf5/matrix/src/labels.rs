//! Axis labels belong to logical axes before a requested transpose.
use std::collections::HashSet;
use std::ops::Range;
use std::str::FromStr;

use anyhow::{Result, bail, ensure};
use hdf5::types::{TypeDescriptor, VarLenAscii, VarLenUnicode};
use hdf5::{Dataset, Group, Location};

use crate::{numbers, scales};

pub fn check(id: &str, seen: &mut HashSet<String>) -> Result<()> {
    ensure!(
        !id.is_empty() && !id.contains('\0'),
        "expected a nonempty identifier without NUL"
    );
    ensure!(
        seen.insert(id.to_owned()),
        "duplicate identifier {:?}",
        id.chars().take(60).collect::<String>()
    );
    Ok(())
}

pub fn tag(obj: &Location, name: &str) -> Result<String> {
    let attr = obj.attr(name)?;
    ensure!(
        attr.shape().iter().all(|&n| n == 1) && attr.size() == 1,
        "expected one string for {name}"
    );
    Ok(match attr.dtype()?.to_descriptor()? {
        TypeDescriptor::VarLenAscii => {
            String::from_utf8(attr.read_raw::<VarLenAscii>()?[0].as_bytes().to_owned())?
        }
        TypeDescriptor::VarLenUnicode => {
            String::from_utf8(attr.read_raw::<VarLenUnicode>()?[0].as_bytes().to_owned())?
        }
        TypeDescriptor::FixedAscii(_) | TypeDescriptor::FixedUnicode(_) => {
            scales::fixed_tag(&attr)?
        }
        _ => bail!("expected one string for {name}"),
    })
}

pub fn read(
    data: &Dataset,
    axis: u32,
    name: Option<&str>,
    extent: usize,
    span: Range<usize>,
    r_order: bool,
) -> Result<Vec<String>> {
    let ids = if let Some(name) = name {
        data.file()?.dataset(name)?
    } else if let Some(scale) = scales::one(data, axis)? {
        let r_names =
            scale.attr_names()?.iter().any(|s| s == "NAME") && tag(&scale, "NAME")? == "dimnames";
        ensure!(
            r_names == r_order,
            "dimension scale layout mismatch, check --hdf5array or specify ID datasets"
        );
        scale
    } else {
        return Ok(span.map(|i| i.to_string()).collect());
    };
    ensure!(
        ids.shape() == [extent],
        "expected {extent} strings in {}",
        ids.name()
    );
    let labels = match ids.dtype()?.to_descriptor()? {
        TypeDescriptor::VarLenUnicode => ids
            .read_slice_1d::<VarLenUnicode, _>(span)?
            .iter()
            .map(|id| String::from_utf8(id.as_bytes().to_owned()))
            .collect::<Result<Vec<_>, _>>()?,
        TypeDescriptor::VarLenAscii => ids
            .read_slice_1d::<VarLenAscii, _>(span)?
            .iter()
            .map(|id| String::from_utf8(id.as_bytes().to_owned()))
            .collect::<Result<Vec<_>, _>>()?,
        TypeDescriptor::FixedAscii(_) | TypeDescriptor::FixedUnicode(_) => {
            scales::fixed_ids(&ids, span)?
        }
        _ => bail!("expected {extent} strings in {}", ids.name()),
    };
    let na = numbers::flag(&ids, "as.na")?;
    let mut seen = HashSet::new();
    for id in &labels {
        ensure!(!na || id != "NA", "missing identifier in {}", ids.name());
        check(id, &mut seen)?;
    }
    Ok(labels)
}

pub fn attach(
    group: &Group,
    data: &Dataset,
    axis: u32,
    names: &[String],
    r_order: bool,
) -> Result<()> {
    let ids = names
        .iter()
        .map(|s| VarLenUnicode::from_str(s))
        .collect::<Result<Vec<_>, _>>()?;
    let label = match (r_order, axis) {
        (true, _) => c"dimnames",
        (false, 0) => c"row_ids",
        _ => c"col_ids",
    };
    let key = (axis + 1).to_string();
    let scale = group
        .new_dataset_builder()
        .with_data(&ids)
        .create(key.as_str())?;
    scales::attach(data, &scale, axis, label)
}
