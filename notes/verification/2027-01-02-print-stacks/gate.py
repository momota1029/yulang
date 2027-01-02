"""Instrument only a disposable copy of the timing worker."""
from pathlib import Path
import sys

last = Path(sys.argv[1])
path = last / "worker.rs"
body = path.read_text()


def insert(mark, code):
    global body
    assert body.count(mark) == 1
    body = body.replace(mark, code)


insert("RunInput::standard(&text, Some(&path), print, true).unwrap();",
       "RunInput::standard(&text, Some(&path), print, false).unwrap().for_print();")
insert("            for line in io::stdin()", r'''            let mut gate = std::env::var_os("PERF_GATE").map(|root| {
                let open = |name| std::fs::OpenOptions::new().read(true).write(true)
                    .open(PathBuf::from(&root).join(name)).unwrap();
                (open("control"), open("ack"))
            });
            let mut switch = |cmd: &[u8]| {
                use std::io::{Read, Write};
                if let Some((ctl, ack)) = &mut gate {
                    ctl.write_all(cmd).unwrap();
                    let mut buf = [0u8; 32];
                    let n = ack.read(&mut buf).unwrap();
                    assert!(buf[..n].starts_with(b"ack"));
                }
            };
            let mut warm = true;
            for line in io::stdin()''')
insert("                    let start = Instant::now();", r'''                    if !warm { switch(b"enable\n"); }
                    let start = Instant::now();''')
insert("                    elapsed += start.elapsed().as_nanos();", r'''                    elapsed += start.elapsed().as_nanos();
                    if !warm { switch(b"disable\n"); }
                    warm = false;''')
path.write_text(body)

link = last / "link.sh"
line = link.read_text()
assert line.count("rustc --edition=2024 -O") == 1
link.write_text(line.replace("rustc --edition=2024 -O",
                             "rustc --edition=2024 -O -Cforce-frame-pointers=yes -Cdebuginfo=line-tables-only"))
