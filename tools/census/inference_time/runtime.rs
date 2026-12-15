//! Time execution of the same script inspected by check --types.
//! Start one process per input so a timeout cannot lose the other rows.
use serde_json::json;
use std::{env, fs, path::Path, time::Instant};
use yu_core::{
    census_probe,
    effect::nominal::syntax::{Prelude, script::Host},
};

fn main() {
    let mut args = env::args().skip(1);
    let name = args.next().unwrap();
    let path = Path::new(&name);
    let host = match args.next().as_deref() {
        Some("native") => Some(Host::Native),
        Some("unsupported") => Some(Host::Unsupported),
        Some("mock-server") => None,
        _ => panic!("specify native, unsupported or mock-server"),
    };
    let source = fs::read_to_string(path).unwrap().into();
    let prelude = Prelude::standard().unwrap();
    census_probe::start();
    let result = prelude.inspect_at(source, Some(path));
    let stats = census_probe::stop();
    let (script, types) = match result {
        Err(e) => {
            println!(
                "{}",
                json!({"stats":stats,"status":"error","error":format!("{:?}: {:?}",e.range,e.cause)})
            );
            return;
        }
        Ok(value) => value,
    };
    let Some(host) = host else {
        println!(
            "{}",
            json!({"stats":stats,"status":"no_provider","types":types})
        );
        return;
    };
    let mut stdout = Vec::new();
    let start = Instant::now();
    let run = script.run_with_host(&mut stdout, 65_536, host);
    let elapsed = start.elapsed().as_nanos();
    let status = if run.is_ok() { "ok" } else { "run_error" };
    let error = run.as_ref().err().map(|r| format!("{r:?}"));
    println!(
        "{}",
        json!({"stats":stats,"status":status,"error":error,"types":types,
        "run_ns":elapsed,"stdout":String::from_utf8_lossy(&stdout),"roots":run.ok()})
    );
}
