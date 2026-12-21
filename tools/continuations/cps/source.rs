//! A checked script and its candidate share input, never output or state.
use super::{Code, Mode, Primitive, Stats, Stop, V, Value, Word};
use std::io::Write;
use yu_core::effect::nominal::syntax::script::{Host, Script, cps::Input};

pub fn original(script: &Script) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    script
        .run_with_host(&mut out, 64, Host::Preview)
        .map_err(|e| format!("Script execution failed {e:?}"))?;
    Ok(out)
}

pub fn execute(
    code: &Code<'_>,
    input: &Input,
    mode: Mode,
    stats: &mut Stats,
) -> Result<Vec<u8>, String> {
    let value = code
        .run(mode, stats, 1_000_000)
        .map_err(|stop| match stop {
            Stop::Stuck => "CPS evaluation stuck".to_owned(),
            Stop::Fuel => "CPS step limit reached".to_owned(),
            Stop::Request(key, ..) => format!("unhandled CPS request {key:?}"),
        })?;
    let mut node = &value;
    let mut out = Vec::new();
    for _ in 0..input.outputs {
        let V::Pair(p) = node else {
            return Err("missing output".into());
        };
        match &p.0 {
            V::Small(n) => writeln!(out, "{n}").unwrap(),
            V::Leaf(Word::Scalar(x)) => writeln!(out, "{x}").unwrap(),
            V::Leaf(Word::Unit) => writeln!(out, "()").unwrap(),
            _ => return Err("expected scalar output".into()),
        }
        node = &p.1;
    }
    if !matches!(node, V::Leaf(Word::Unit)) {
        return Err("unexpected trailing result".into());
    }
    Ok(out)
}

pub fn evaluate(input: &Input) -> Result<Vec<u8>, String> {
    let code = Code::from_input(input, true);
    execute(&code, input, Mode::Adaptive, &mut Stats::default())
}

pub fn compare(script: &Script, input: &Input) -> Result<Vec<u8>, String> {
    let output = evaluate(input)?;
    if output != original(script)? {
        return Err("CPS output disagrees with Script".into());
    }
    Ok(output)
}

pub enum Checked {
    Num(i64),
    Bit(bool),
}

// Same checked operations as Fresh.WordMachine.fast. Both arguments are
// already values. Overflow promotes them without replaying a call.
#[inline]
pub fn checked(op: Primitive, x: i64, y: i64) -> Option<Checked> {
    let n = match op {
        Primitive::Add => x.checked_add(y),
        Primitive::Sub => x.checked_sub(y),
        Primitive::Mul => x.checked_mul(y),
        Primitive::Less => return Some(Checked::Bit(x < y)),
        Primitive::Greater => return Some(Checked::Bit(x > y)),
        Primitive::Eq => return Some(Checked::Bit(x == y)),
    };
    n.map(Checked::Num)
}

pub fn binary(op: Primitive, left: V, right: V) -> Result<V, Stop> {
    if let (V::Small(x), V::Small(y)) = (&left, &right)
        && let Some(result) = checked(op, *x, *y)
    {
        return Ok(match result {
            Checked::Num(n) => V::Small(n),
            Checked::Bit(b) => V::Leaf(Word::Scalar(Value::Bit(b))),
        });
    }
    general(op, left, right)
}

pub fn general(op: Primitive, left: V, right: V) -> Result<V, Stop> {
    let unpack = |v| match v {
        V::Small(n) => Ok(Value::Num(n.into())),
        V::Leaf(Word::Scalar(x)) => Ok(x),
        _ => Err(Stop::Stuck),
    };
    let result = match (unpack(left)?, unpack(right)?) {
        (Value::Num(x), Value::Num(y)) => match op {
            Primitive::Add => Value::Num(x + y),
            Primitive::Sub => Value::Num(x - y),
            Primitive::Mul => Value::Num(x * y),
            Primitive::Less => Value::Bit(x < y),
            Primitive::Greater => Value::Bit(x > y),
            Primitive::Eq => Value::Bit(x == y),
        },
        (Value::Bit(x), Value::Bit(y)) if op == Primitive::Eq => Value::Bit(x == y),
        _ => return Err(Stop::Stuck),
    };
    Ok(V::Leaf(Word::Scalar(result)))
}
