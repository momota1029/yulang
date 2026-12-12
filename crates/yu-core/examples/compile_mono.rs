//! Compile one recursive group and its scalar client from standard
//! input. Emit Fresh.Mono.Program.image only after a successful compile.

use std::io::{self, BufReader, BufWriter, Write};

use serde::Deserialize;
use yu_core::{mono::client::Client, recursive::Definitions};

#[derive(Deserialize)]
struct Input {
    definitions: Definitions,
    client: Client,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let input: Input = serde_json::from_reader(BufReader::new(io::stdin().lock()))?;
    let program = input
        .definitions
        .compile(input.client)
        .map_err(|error| format!("cannot compile recursive group and client ({error:?})"))?;
    let mut out = BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut out, program.image())?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}
