//! One checked revision per child. Neither an ill-typed edit nor a rule
//! that never returns may take the running window down with it.
use super::Sources;
use std::{
    collections::HashMap,
    env,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitCode, Stdio},
    sync::{Arc, mpsc},
    thread,
    time::Duration,
};
use yu_core::effect::nominal::syntax::script::{Host, ManuscriptSession, Script};

pub(super) struct Preview {
    child: Child,
    requests: mpsc::Sender<String>,
    answers: mpsc::Receiver<i64>,
}

impl Preview {
    pub(super) fn start(source: Sources) -> io::Result<Self> {
        let mut command = Command::new(env::current_exe()?);
        #[cfg(target_os = "linux")]
        isolate_pipes(&mut command);
        let mut child = command
            .arg("--window-rule-preview")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        let (requests, calls) = mpsc::channel::<String>();
        let (replies, answers) = mpsc::channel();
        let preview = Self {
            child,
            requests,
            answers,
        };
        // The initial snapshot can exceed the pipe buffer. Keep all pipe
        // traffic off the script worker, including the first write.
        thread::Builder::new()
            .name("rule preview".into())
            .spawn(move || -> io::Result<()> {
                serde_json::to_writer(&mut input, &source)?;
                writeln!(input)?;
                for line in output.lines() {
                    let Ok(value) = line?.parse::<i64>() else {
                        break;
                    };
                    if replies.send(value).is_err() {
                        break;
                    }
                    let Ok(call) = calls.recv() else { break };
                    writeln!(input, "{call}")?;
                }
                Ok(())
            })?;
        Ok(preview)
    }

    pub(super) fn ready(&self) -> Result<bool, &'static str> {
        match self.answers.try_recv() {
            Ok(0) => Ok(true),
            Ok(_) => Err("expected zero from the initial check"),
            Err(mpsc::TryRecvError::Empty) => Ok(false),
            Err(mpsc::TryRecvError::Disconnected) => Err("preview check failed"),
        }
    }

    pub(super) fn call(&self, request: &str) -> Result<i64, &'static str> {
        self.requests
            .send(request.into())
            .map_err(|_| "preview exited")?;
        self.answers
            .recv_timeout(Duration::from_millis(500))
            .map_err(|e| match e {
                mpsc::RecvTimeoutError::Timeout => "rule timed out",
                mpsc::RecvTimeoutError::Disconnected => "rule execution failed",
            })
    }
}

impl Drop for Preview {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

// ALSA plugins can leave their output pipes inheritable. Keeping a writer
// in a preview would make closing the device wait for that preview to exit.
#[cfg(target_os = "linux")]
fn isolate_pipes(command: &mut Command) {
    use std::os::unix::process::CommandExt;
    // SAFETY: in the forked child only, a single syscall with scalar
    // arguments, no allocation or locking. Marking rather than closing
    // leaves Rust's exec-error pipe usable if exec fails.
    unsafe {
        command.pre_exec(|| {
            if libc::syscall(
                libc::SYS_close_range,
                3u32,
                u32::MAX,
                libc::CLOSE_RANGE_CLOEXEC,
            ) < 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
}

// The driver has to return exactly one decimal integer. Use a fixed sink
// so a stray loop of console writes cannot fill the parent process.
fn value(script: &Script, args: &[String]) -> Result<i64, String> {
    let mut bytes = [0; 64];
    let mut out = &mut bytes[..];
    script
        .run_with_args(&mut out, 512, Host::Preview, args)
        .map_err(|e| format!("rules: {}", crate::runtime_error(e)))?;
    let n = 64 - out.len();
    std::str::from_utf8(&bytes[..n])
        .ok()
        .and_then(|s| s.strip_suffix('\n'))
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| "rules: expected one integer line".into())
}

pub(crate) fn serve() -> Result<ExitCode, String> {
    let mut lines = io::stdin().lock().lines();
    let line = lines
        .next()
        .ok_or("missing preview source")?
        .map_err(|e| e.to_string())?;
    let (driver, rules): Sources = serde_json::from_str(&line).map_err(|e| e.to_string())?;
    // Resolve only the two supplied files. An edit on disk during
    // compilation cannot substitute a different module or add a dependency.
    let entry = Path::new("/preview/live.yu");
    let driver: Arc<str> = driver.into();
    let files = HashMap::from([(PathBuf::from("/preview/rules.yu"), rules.into())]);
    let script = ManuscriptSession::new(entry, "paper", "site")
        .compile_immutable(driver.clone(), &files)
        .map_err(|e| {
            let file = e.source.as_deref().unwrap_or(entry);
            let file = file.strip_prefix("/preview").unwrap_or(file);
            let at = format!("{}:{:?}: {}", file.display(), e.range, e.summary());
            match e.excerpt(&driver) {
                Some(line) => format!("{at}\n{line}"),
                None => at,
            }
        })?;
    let mut output = io::stdout().lock();
    let mut reply = |args: &[String]| -> Result<(), String> {
        let answer = value(&script, args)?;
        writeln!(output, "{answer}")
            .and_then(|_| output.flush())
            .map_err(|e| e.to_string())
    };
    reply(&[])?;
    for line in lines {
        let input = line.map_err(|e| e.to_string())?;
        let args: Vec<_> = input.split_ascii_whitespace().map(str::to_owned).collect();
        reply(&args)?;
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn a_preview_does_not_keep_inheritable_device_handles_open() {
    use std::os::fd::AsRawFd;
    let file = tempfile::NamedTempFile::new().unwrap();
    // Like the output of an ALSA plugin, dup has no close-on-exec flag.
    let handle = rustix::io::dup(&file).unwrap();
    let fd = format!("/proc/self/fd/{}", handle.as_raw_fd());
    let mut check = Command::new("test");
    check.arg(&fd).arg("-ef").arg(file.path());
    assert!(check.status().unwrap().success());
    isolate_pipes(&mut check);
    assert_eq!(check.status().unwrap().code(), Some(1));
    assert_eq!(std::fs::read_link(fd).unwrap(), file.path());
}
