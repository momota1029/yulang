//! A single local file goes to the toolkit. Do not shell-expand a file
//! name or a defline. Keep scratch files and the toolkit configuration
//! private; stdout alone contains the FASTQ data.
use std::fs::{self, File};
use std::io::{self, Read, Seek};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use tempfile::TempDir;

pub(super) struct Process {
    child: Child,
    reaped: bool,
    log: File,
    _workspace: TempDir,
}

impl Process {
    pub(super) fn open(path: &Path) -> io::Result<Self> {
        let workspace = tempfile::Builder::new().prefix("yulang-read-").tempdir()?;
        let dir = workspace.path().canonicalize()?;
        let settings = dir.join("user-settings.mkfg");
        fs::write(&settings, "/repository/remote/disabled = \"true\"\n")?;
        // A second pipe could fill while the process is writing stdout.
        let log = tempfile::tempfile_in(&dir)?;
        let mut cmd = Command::new("fasterq-dump");
        cmd.current_dir(&dir)
            .env("NCBI_SETTINGS", settings)
            .env("HOME", &dir)
            .args([
                "--split-spot",
                "--include-technical",
                "--stdout",
                "--threads",
                "2",
                "--seq-defline",
                "@$sn/$ri",
                "--qual-defline",
                "+",
                "--temp",
            ])
            .arg(&dir)
            .arg(path)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(log.try_clone()?);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            cmd.process_group(0);
        }
        let child = cmd
            .spawn()
            .map_err(|e| io::Error::new(e.kind(), format!("cannot start fasterq-dump: {e}")))?;
        Ok(Self {
            child,
            reaped: false,
            log,
            _workspace: workspace,
        })
    }

    pub(super) fn read(&mut self, scratch: &mut Vec<u8>) -> io::Result<Arc<str>> {
        let pipe = self
            .child
            .stdout
            .as_mut()
            .ok_or_else(|| io::Error::other("missing stdout"))?;
        let text = super::chunk(pipe, scratch)?;
        if !text.is_empty() {
            return Ok(text);
        }
        let status = self.child.wait()?;
        self.reaped = true;
        if status.success() {
            return Ok(text);
        }
        self.log.rewind()?;
        let mut bytes = Vec::new();
        (&mut self.log).take(4096).read_to_end(&mut bytes)?;
        let detail = String::from_utf8_lossy(&bytes);
        Err(io::Error::other(format!("{status}: {}", detail.trim())))
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        if self.reaped {
            return;
        }
        // A handler may stop before EOF. Close the pipe and terminate the
        // launcher as well as the toolkit worker before dropping scratch.
        drop(self.child.stdout.take());
        #[cfg(unix)]
        {
            use rustix::process::{Pid, Signal, kill_process_group};
            let _ = kill_process_group(Pid::from_child(&self.child), Signal::KILL);
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
