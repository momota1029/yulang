//! Map the checked integer path to simultaneous forward differences.
//! Path gives each immediate and operation its own immutable slot.
use super::*;
use crate::effect::nominal::syntax::script::cps::program::series::{Input, Series};

pub(super) fn run(path: &mut Path) -> Option<usize> {
    let width = path.args.len();
    let (guard, body) = path.ops.split_first()?;
    let (code, count) = prepare(path, guard, body, *path.values.get(guard.x as usize)?)?;
    let values = code.run(&path.values[..width], count)?;
    path.values[..width].copy_from_slice(&values[..width]);
    Some(count)
}

pub(in super::super) fn prepare(
    path: &Path,
    guard: &Step,
    body: &[Step],
    start: i64,
) -> Option<(Series, usize)> {
    let width = path.args.len();
    let Op::Guard(test, expected) = guard.op else {
        return None;
    };
    let index = guard.x as usize;
    if index >= width || (guard.y as usize) < width || path.primitives != 0 {
        return None;
    }
    let stop = path.values[guard.y as usize];
    if start.abs_diff(stop) < 31 {
        return None;
    }

    let mut code = Series::default();
    let mut slots = [None; 256];
    for (i, slot) in slots[..width].iter_mut().enumerate() {
        *slot = Some(Input::Slot(i as u8));
    }
    let read = |slots: &[Option<Input>], i: u8| {
        let i = i as usize;
        match slots[i] {
            Some(value) => Some(value),
            None => Some(Input::Literal(path.values[i].try_into().ok()?)),
        }
    };
    for step in body {
        let op = match step.op {
            Op::Add => Arithmetic::Add,
            Op::Sub => Arithmetic::Sub,
            Op::Mul => Arithmetic::Mul,
            Op::Guard(..) | Op::Divide(_) => return None,
        };
        slots[step.dst as usize] =
            Some(code.push(op, read(&slots, step.x)?, read(&slots, step.y)?)?);
    }
    let mut result = SmallVec::<[Input; 4]>::new();
    for &arg in &path.args {
        result.push(read(&slots, arg)?);
    }
    let delta = code.shift(Input::Slot(guard.x), result[index])?;
    let (_, count) = series::extent(test, expected, stop, delta, start)?;
    Some((code.finish(&result), count))
}
