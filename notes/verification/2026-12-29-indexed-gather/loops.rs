//! Isolate the checked gather after reservation. Each path gets a fresh result.
use std::hint::black_box;
use std::time::Instant;

type Read = fn(&[i64], &[i64], &mut Vec<i64>) -> Option<()>;

#[inline(never)]
fn push(xs: &[i64], ids: &[i64], data: &mut Vec<i64>) -> Option<()> {
    for &i in ids {
        data.push(*xs.get(usize::try_from(i).ok()?)?);
    }
    Some(())
}

#[inline(never)]
fn four(xs: &[i64], ids: &[i64], data: &mut Vec<i64>) -> Option<()> {
    let get = |i| xs.get(usize::try_from(i).ok()?).copied();
    let (groups, rest) = ids.as_chunks::<4>();
    for &[a, b, c, d] in groups {
        data.extend_from_slice(&[get(a)?, get(b)?, get(c)?, get(d)?]);
    }
    push(xs, rest, data)
}

#[inline(never)]
fn spare(xs: &[i64], ids: &[i64], data: &mut Vec<i64>) -> Option<()> {
    let start = data.len();
    let slots = data.spare_capacity_mut().get_mut(..ids.len())?;
    for (word, &i) in slots.iter_mut().zip(ids) {
        word.write(*xs.get(usize::try_from(i).ok()?)?);
    }
    // SAFETY: both inputs to zip have the same length. Early return
    // never commits the partially initialized spare storage.
    unsafe { data.set_len(start + ids.len()) };
    Some(())
}

#[inline(never)]
fn four_spare(xs: &[i64], ids: &[i64], data: &mut Vec<i64>) -> Option<()> {
    let start = data.len();
    let slots = data.spare_capacity_mut().get_mut(..ids.len())?;
    let get = |i| xs.get(usize::try_from(i).ok()?).copied();
    let (groups, rest) = ids.as_chunks::<4>();
    let (out, tail) = slots.as_chunks_mut::<4>();
    for (block, &[a, b, c, d]) in out.iter_mut().zip(groups) {
        block.write_copy_of_slice(&[get(a)?, get(b)?, get(c)?, get(d)?]);
    }
    for (word, &i) in tail.iter_mut().zip(rest) {
        word.write(get(i)?);
    }
    // SAFETY: the reserved slice and input have equal lengths.
    // All complete blocks and the tail are initialized on success.
    unsafe { data.set_len(start + ids.len()) };
    Some(())
}

fn main() {
    let jobs: [(&str, Read); 4] = [
        ("push", push),
        ("four", four),
        ("spare", spare),
        ("four_spare", four_spare),
    ];
    let mut seed = 193829u64;
    println!("pattern,block,position,method,ns");
    let n = 200000;
    let xs: Vec<i64> = (0..n).map(|i| 71 * i + 91).collect();
    for (name, step) in [("stride", 131071), ("local", 3), ("repeat", 10000)] {
        let ids: Vec<i64> = (0..n).map(|i| (i * step) % n).collect();
        let expect: Vec<i64> = ids.iter().map(|&i| xs[i as usize]).collect();
        for group in -2..32 {
            let mut order = [0, 1, 2, 3];
            for j in (1..4).rev() {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                order.swap(j, ((seed >> 32) as usize) % (j + 1));
            }
            for offset in 0..4 {
                for (pos, i) in order.iter().cycle().skip(offset).take(4).enumerate() {
                    let (label, job) = jobs[*i];
                    let mut output = Vec::with_capacity(ids.len());
                    let start = Instant::now();
                    job(black_box(&xs), black_box(&ids), &mut output).unwrap();
                    black_box(&output);
                    let ns = start.elapsed().as_nanos();
                    assert_eq!(output, expect);
                    println!("{name},{},{pos},{label},{ns}", 4 * group + offset as i32);
                }
            }
        }
    }
}
