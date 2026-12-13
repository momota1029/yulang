//! Time the whole interval compiler on already constructed expressions.
//! Program construction and checking the emitted contracts are outside
//! the timing window. A syntactic back edge always counts for inference.
use std::hint::black_box;
use std::io::{self, BufRead, Write};
use std::time::Instant;
use yu_core::interval::Base;
use yu_core::recursive::branch::{Expr, Function, Program, Signature, Union, Value};

const SIZE: usize = 1024;

fn functions(case: usize) -> Vec<Function> {
    (0..SIZE)
        .map(|i| {
            let input = Expr::Read(0);
            let body = match case {
                0 => input,
                1 | 2 => Expr::Branch(
                    Box::new(Expr::Literal(Value::Bit(true))),
                    Box::new(if case == 1 {
                        Expr::Literal(Value::Num(7.into()))
                    } else {
                        input
                    }),
                    Box::new(Expr::Call((i + 1) % SIZE, Box::new(Expr::Read(0)))),
                ),
                _ => unreachable!(),
            };
            Function {
                bindings: vec![],
                body,
            }
        })
        .collect()
}

fn main() {
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "ready").unwrap();
    stdout.flush().unwrap();
    for request in io::stdin().lock().lines() {
        let line = request.unwrap();
        let (case, count) = line.split_once(' ').unwrap();
        let case = case.parse().unwrap();
        let expected = Signature {
            lower: if case == 1 {
                Union::atom(Base::Int)
            } else {
                Union::NEVER
            },
            upper: Union::ALL,
            forwards: case != 1,
        };
        let mut ns = 0;
        for _ in 0..count.parse::<usize>().unwrap() {
            let input = functions(case);
            let start = Instant::now();
            let program = black_box(Program::compile(input)).unwrap();
            ns += start.elapsed().as_nanos();
            for i in 0..SIZE {
                assert_eq!(program.signature(i), Some(expected));
            }
            assert_eq!(program.image().entries().count(), 5 * SIZE);
        }
        writeln!(stdout, "{ns}").unwrap();
        stdout.flush().unwrap();
    }
}
