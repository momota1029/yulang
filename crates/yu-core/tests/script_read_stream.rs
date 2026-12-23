#![cfg(feature = "syntax")]
//! Text provider, handler and cleanup boundaries. No external archive or
//! toolkit is needed for these tests.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

const PATH: &str = r#"my path = std::text::path::of_bytes: std::text::str::to_bytes "input"
"#;

#[test]
fn a_handler_can_supply_all_four_operations() {
    let lib = Prelude::standard().unwrap();
    let mock = r#"my mock (x:[read_stream] _) = catch x:
    read_stream::gzip p, k -> mock: k 5
    read_stream::sra p, k -> mock: k 4
    read_stream::read id, k -> mock: k id.show
    read_stream::close id, k -> mock: k ()
my contents p =
    my g = read_stream::gzip p
    my s = std::io::read_stream::sra p
    my text = read_stream::read g + read_stream::read s
    read_stream::close s
    read_stream::close g
    text
mock: contents path"#;
    let text = format!("{PATH}{mock}");
    let script = lib.compile_script(text.as_str().into()).unwrap();
    for host in [Host::Native, Host::Preview, Host::Unsupported] {
        let mut out = Vec::new();
        let result = script.run_with_host(&mut out, 4096, host).unwrap();
        // As in script_handlers, expression results quote a string.
        assert_eq!(result, ["\"54\""]);
    }
    for bad in [
        r#"read_stream::gzip "name""#,
        "read_stream::sra [65]",
        "read_stream::read true",
        "read_stream::close 1.25",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
    let wrong = text.replace("k id.show", "k true");
    assert!(lib.compile_script(wrong.as_str().into()).is_err());
}

#[test]
fn uncaught_operations_require_the_native_provider() {
    let lib = Prelude::standard().unwrap();
    for call in ["gzip path", "sra path", "read 1", "close 1"] {
        let source = format!("{PATH}read_stream::{call}");
        let script = lib.compile_script(source.as_str().into()).unwrap();
        for host in [Host::Preview, Host::Unsupported] {
            let got = script.run_with_host(&mut Vec::new(), 4096, host);
            assert!(matches!(got,Err(RunError::Abort(e)) if e.contains("std::io::read_stream")));
        }
        #[cfg(not(feature = "read-streams"))]
        assert!(
            matches!(script.run(&mut Vec::new(),4096),Err(RunError::Abort(e)) if e.contains("std::io::read_stream"))
        );
    }
}

#[test]
fn inspect_keeps_the_stream_row() {
    let lib = Prelude::standard().unwrap();
    let source = "our take id = std::io::read_stream::read id\nour stop id = read_stream::close id";
    let (_, types) = lib.inspect_script(source.into()).unwrap();
    let types: Vec<_> = types.iter().map(|(_, ty)| ty.as_deref().unwrap()).collect();
    assert_eq!(
        types,
        ["int -> [read_stream] str", "int -> [read_stream] ()"]
    );
}

#[cfg(all(feature = "read-streams", not(target_family = "wasm")))]
mod native {
    use super::*;
    use flate2::{Compression, write::GzEncoder};
    use std::{fs, io::Write, path::Path, process::Command};

    fn gzip(text: &[u8]) -> Vec<u8> {
        let mut z = GzEncoder::new(Vec::new(), Compression::fast());
        z.write_all(text).unwrap();
        z.finish().unwrap()
    }

    fn run(dir: &Path, source: &str, error: Option<&str>) -> String {
        fs::write(dir.join("main.yu"), format!("{PATH}{source}")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .current_dir(dir)
            .args(["run", "main.yu"])
            .env("TMPDIR", dir)
            .env("PATH", dir)
            .output()
            .unwrap();
        let msg = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), error.is_none(), "{source}\n{msg}");
        if let Some(reason) = error {
            assert!(
                msg.contains("std::io::read_stream")
                    && msg.contains(reason)
                    && !msg.contains("panicked"),
                "{msg}"
            );
        }
        for entry in fs::read_dir(dir).unwrap() {
            assert!(
                !entry
                    .unwrap()
                    .file_name()
                    .to_string_lossy()
                    .starts_with("yulang-read-")
            );
        }
        String::from_utf8(output.stdout).unwrap()
    }

    const COPY: &str = r#"my id = read_stream::gzip path
for _ in 0..:
    my block = read_stream::read id
    if block == "": last
    std::io::console::print block
if not (read_stream::read id == ""): builtin::abort "unexpected extra bytes"
read_stream::close id"#;

    #[test]
    fn gzip_joins_members_and_a_character_at_both_boundaries() {
        let dir = tempfile::tempdir().unwrap();
        let input = dir.path().join("input");
        let text = format!("{}🦁{}", "a".repeat(65535), "日本語".repeat(9000));
        let mut bytes = gzip(&text.as_bytes()[..65536]);
        bytes.extend(gzip(b""));
        bytes.extend(gzip(&text.as_bytes()[65536..]));
        fs::write(&input, bytes).unwrap();
        assert_eq!(run(dir.path(), COPY, None), text);
        fs::write(&input, gzip(b"")).unwrap();
        assert_eq!(run(dir.path(), COPY, None), "");
    }

    #[test]
    fn invalid_utf8_truncation_crc_and_trailing_garbage_abort() {
        let dir = tempfile::tempdir().unwrap();
        let mut bad_crc = gzip(b"text");
        let crc = bad_crc.len() - 8;
        bad_crc[crc] ^= 1;
        let mut junk = gzip(b"data");
        junk.push(0x7f);
        for bytes in [vec![], gzip(b"\xf0\x9f"), gzip(b"a\xff"), bad_crc, junk] {
            fs::write(dir.path().join("input"), bytes).unwrap();
            run(dir.path(), COPY, Some("gzip"));
        }
    }

    #[test]
    fn handles_are_independent_and_closing_does_not_recycle_ids() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("input"), gzip(b"line\n")).unwrap();
        let src = r#"my a = read_stream::gzip path
my b = read_stream::gzip path
std::io::console::print: read_stream::read a
read_stream::close a
my c = read_stream::gzip path
std::io::console::print: read_stream::read b
read_stream::close c
read_stream::read a"#;
        assert_eq!(
            run(dir.path(), src, Some("invalid stream ID")),
            "line\nline\n"
        );
        for source in [
            "read_stream::close 0",
            "read_stream::read (-1)",
            "read_stream::read 1",
        ] {
            run(dir.path(), source, Some("invalid stream ID"));
        }
        run(
            dir.path(),
            "read_stream::sra path",
            Some("cannot start fasterq-dump"),
        );
    }

    #[cfg(unix)]
    #[test]
    fn wait_for_exit_after_stdout_and_cancel_a_live_child_on_abort() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("input"), b"fixture").unwrap();
        let tool = dir.path().join("fasterq-dump");
        fs::write(
            &tool,
            "#!/bin/sh\nprintf data\nprintf 'late failure' >&2\nexit 17\n",
        )
        .unwrap();
        fs::set_permissions(&tool, fs::Permissions::from_mode(0o700)).unwrap();
        let copy = COPY.replace("::gzip", "::sra");
        assert_eq!(run(dir.path(), &copy, Some("late failure")), "data");
        fs::write(&tool, "#!/bin/sh\nprintf data\nexec /bin/sleep 30\n").unwrap();
        let src = "my id = read_stream::sra path\nsay: read_stream::read id\nread_stream::close 0";
        assert_eq!(run(dir.path(), src, Some("invalid stream ID")), "data\n");
        assert_eq!(
            run(dir.path(), &src.replace("close 0", "close id"), None),
            "data\n"
        );
    }
}
