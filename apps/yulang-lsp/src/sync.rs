//! The sync lens delegates to the same local importer as the VS Code
//! toolbar. External updates leave outgoing edits pending. Reading
//! a lens, opening a project and saving a buffer never run TeX.
mod follow;
mod jobs;
mod preview;
use super::workspace::Workspace;
pub(crate) use jobs::Completed;
use lsp_types::Url;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

pub const COMMAND: &str = "yumark.syncManuscript";
pub const PREVIEW: &str = "yumark.previewManuscript";
pub const JUMP: &str = "yumark.jumpManuscript";
const TEX: &str = "TeX を採用";
const YU: &str = "Yumark を採用";

#[derive(Default)]
pub struct Manuscripts {
    queue: std::collections::VecDeque<Value>,
    busy: bool,
    follower: follow::Follower,
    roots: Vec<PathBuf>,
    enabled: bool,
    next: u64,
    pending: Option<(String, Value)>,
    preview: preview::Viewer,
}

fn path(uri: &Value) -> Option<PathBuf> {
    Url::parse(uri.as_str()?)
        .ok()?
        .to_file_path()
        .ok()?
        .canonicalize()
        .ok()
}

fn backend() -> Option<PathBuf> {
    if let Some(p) = env::var_os("FUZUKUE_SYNC_SERVER").filter(|s| !s.is_empty()) {
        let path = PathBuf::from(p);
        return (path.is_absolute() && path.is_file()).then_some(path);
    }
    let name = format!("fuzukue-v3-server{}", env::consts::EXE_SUFFIX);
    let mut locations = Vec::new();
    if let Ok(exe) = env::current_exe() {
        locations.push(exe.with_file_name(&name));
    }
    if let Some(base) = env::var_os("LOCALAPPDATA") {
        locations.push(
            PathBuf::from(base)
                .join("Programs/Fuzukue-v3/data/target/release")
                .join(&name),
        );
    }
    if let Some(home) = env::var_os("HOME").map(PathBuf::from) {
        for dir in ["Applications/Fuzukue v3.app/Contents/MacOS", ".local/bin"] {
            locations.push(home.join(dir).join(&name));
        }
        // The Linux installer makes ~/.local/bin/fuzukue a link to
        // <version>/scripts/start-v3-linux.sh.
        if let Ok(link) = home.join(".local/bin/fuzukue").canonicalize()
            && link.ends_with("scripts/start-v3-linux.sh")
            && let Some(dir) = link.parent().and_then(Path::parent)
        {
            locations.push(dir.join("linux").join(&name));
        }
    }
    locations
        .into_iter()
        .find(|p| p.is_absolute() && p.is_file())
}

fn call(request: &Value) -> Result<Value, String> {
    let exe=backend().ok_or("Fuzukue v3 の同期機能が見つかりません。FUZUKUE_SYNC_SERVER に fuzukue-v3-server の絶対パスを指定できます。")?;
    let mut cmd = Command::new(exe);
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        cmd.creation_flags(0x08000000);
    }
    let mut child = cmd
        .args(["--tex-sync", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let write = child
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes());
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err("Fuzukue を双方向同期に対応した版に更新してください。".into());
    }
    write.map_err(|e| e.to_string())?;
    let result: Value = serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
    if let Some(error) = result["error"].as_str() {
        Err(error.to_owned())
    } else {
        Ok(result)
    }
}

fn notice(kind: u8, text: &str) -> Value {
    json!({"jsonrpc":"2.0","method":"window/showMessage","params":{"type":kind,"message":text}})
}

fn normalized(s: &str) -> String {
    s.trim_start_matches('\u{feff}').replace("\r\n", "\n")
}

fn check_buffers(workspace: &Workspace, root: &Path, plan: &Value) -> Result<(), String> {
    let mut used = std::collections::HashSet::new();
    for field in ["inputs", "files"] {
        for row in plan[field].as_array().into_iter().flatten() {
            if let Some(file) = row.as_str().or_else(|| row["path"].as_str()) {
                let path = root.join(file);
                used.insert(path.canonicalize().unwrap_or(path));
            }
        }
    }
    for (uri, text) in workspace.buffers() {
        if let Ok(file) = uri
            .to_file_path()
            .map(|file| file.canonicalize().unwrap_or(file))
            && used.contains(&file)
            && !fs::read_to_string(&file).is_ok_and(|s| normalized(&s) == normalized(text))
        {
            return Err(format!(
                "先に保存または再読込してください。{}",
                file.display()
            ));
        }
    }
    Ok(())
}

impl Manuscripts {
    pub fn configure(&mut self, params: &Value, capabilities: &mut Value) {
        // VS Code supplies its own title button and diff viewer.
        self.enabled = params["initializationOptions"]["manuscriptSync"] != false;
        self.roots = params["workspaceFolders"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|f| path(&f["uri"]))
            .chain(path(&params["rootUri"]))
            .collect();
        if self.enabled {
            self.follower.configure(params);
            capabilities["codeLensProvider"] = json!({"resolveProvider":false});
            capabilities["codeActionProvider"] = json!(true);
            self.preview.enabled =
                params["capabilities"]["window"]["showDocument"]["support"] == true;
            let mut commands = vec![COMMAND];
            if self.preview.enabled {
                commands.extend([PREVIEW, JUMP]);
            }
            capabilities["executeCommandProvider"] = json!({"commands":commands});
        }
    }

    fn selected(&self, workspace: &Workspace, uri: &Value) -> Option<PathBuf> {
        if !self.enabled {
            return None;
        }
        let url = Url::parse(uri.as_str()?).ok()?;
        workspace.buffers().find(|(open, _)| **open == url)?;
        let file = path(uri)?;
        let ext = file.extension()?.to_str()?;
        (ext.eq_ignore_ascii_case("tex")
            || (ext == "yu"
                && (file.with_extension("tex").is_file()
                    || file.with_extension("TEX").is_file()
                    || file.with_extension("yu.map.json").is_file())))
        .then_some(file)
    }

    pub fn actions(&self, workspace: &Workspace, method: &str, params: &Value) -> Value {
        let uri = &params["textDocument"]["uri"];
        let Some(file) = self.selected(workspace, uri) else {
            return json!([]);
        };
        let mut commands =
            vec![json!({"title":"同期  TeX ↔ Yumark","command":COMMAND,"arguments":[uri]})];
        if self.preview.enabled
            && file
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("tex"))
        {
            commands.push(
                json!({"title":"PDF プレビュー  Yumark","command":PREVIEW,"arguments":[uri]}),
            );
        }
        if method == "textDocument/codeAction" {
            // Only code actions carry a real cursor. A top-of-file lens
            // would always navigate from the first character instead.
            let at = &params["range"]["start"];
            if self.preview.enabled && at["line"].is_u64() && at["character"].is_u64() {
                commands.push(json!({"title":"対応箇所へ移動  TeX ↔ Yumark",
                    "command":JUMP,"arguments":[uri,at]}));
            }
            return Value::Array(commands);
        }
        let at = json!({"line":0,"character":0});
        Value::Array(
            commands
                .into_iter()
                .map(|command| json!({"range":{"start":at,"end":at},"command":command}))
                .collect(),
        )
    }

    pub fn execute(&mut self, workspace: &Workspace, params: &Value) -> Option<Value> {
        let Some(file) = self.selected(workspace, &params["arguments"][0]) else {
            return Some(notice(2, "同期する .tex または .yu を開いてください。"));
        };
        let Some(root) = self
            .roots
            .iter()
            .filter(|p| file.starts_with(p))
            .max_by_key(|p| p.components().count())
            .map(PathBuf::as_path)
            .or_else(|| file.parent())
        else {
            return Some(notice(1, "作業フォルダを特定できません。"));
        };
        let relative = file
            .strip_prefix(root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        if params["command"] == JUMP {
            let at = &params["arguments"][1];
            if !self.preview.enabled || !at["line"].is_u64() || !at["character"].is_u64() {
                return Some(notice(2, "移動元の文字を選んでください。"));
            }
            self.submit(json!({"root":root,"path":relative,"action":"positions",
                "position":{"line":at["line"],"character":at["character"]}}));
            return None;
        }
        if params["command"] == PREVIEW {
            if !self.preview.enabled || !relative.to_ascii_lowercase().ends_with(".tex") {
                return Some(notice(
                    2,
                    "プレビュー可能な .tex ファイルを開いてください。",
                ));
            }
            let request = match preview::request(workspace, root, &relative) {
                Ok(value) => value,
                Err(msg) => return Some(notice(2, &msg)),
            };
            self.submit(request);
            return None;
        }
        self.pending = None;
        self.submit(json!({"root":root,"path":relative,"choices":[]}));
        None
    }

    fn jump(
        &mut self,
        workspace: &Workspace,
        request: &Value,
        reply: &Value,
    ) -> Result<Value, String> {
        let root = Path::new(request["root"].as_str().ok_or("作業フォルダがありません")?);
        if reply["status"] != "positions" {
            return Err("対応箇所への移動に対応した Fuzukue が必要です。".into());
        }
        check_buffers(workspace, root, reply)?;
        let target = &reply["target"];
        let Some(path) = target["path"].as_str() else {
            return Ok(notice(
                2,
                "この文字に対応する箇所がありません。本文や数式を選んでください。",
            ));
        };
        let opened = request["path"].as_str().ok_or("移動元がありません")?;
        let inputs = reply["inputs"].as_array().ok_or("移動元を確認できません")?;
        if !inputs.iter().any(|v| v == path) || !inputs.iter().any(|v| v == opened) {
            return Err("対応する原稿を確認できません。".into());
        }
        let dest = root
            .join(path)
            .canonicalize()
            .map_err(|err| err.to_string())?;
        if !dest.starts_with(root)
            || !dest.is_file()
            || !dest
                .extension()
                .is_some_and(|x| x == "yu" || x.eq_ignore_ascii_case("tex"))
        {
            return Err("対応する原稿を作業フォルダ内で開けません。".into());
        }
        // A checkout can replace an unopened target while the helper runs.
        for (file, revision) in [
            (&root.join(opened), &reply["opened_revision"]),
            (&dest, &target["revision"]),
        ] {
            if !fs::read(file)
                .is_ok_and(|bytes| *revision == format!("{:x}", Sha256::digest(bytes)))
            {
                return Err("原稿が変わりました。再読み込みしてから移動してください。".into());
            }
        }
        let uri = Url::from_file_path(dest).map_err(|_| "対応する原稿を開けません。")?;
        self.next += 1;
        Ok(
            json!({"jsonrpc":"2.0","id":format!("yumark-jump-{}",self.next),"method":"window/showDocument",
            "params":{"uri":uri,"takeFocus":true,"selection":{"start":target["start"],"end":target["end"]}}}),
        )
    }

    fn published(reply: &Value) -> Result<Value, String> {
        if reply["status"] != "applied" {
            return Err("ファイルが変更されました。もう一度同期してください。".into());
        }
        let files = reply["files"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|f| f["path"].as_str())
            .filter(|s| !s.ends_with(".map.json") && !s.ends_with(".snapshot"))
            .collect::<Vec<_>>()
            .join("、");
        let names = if files.is_empty() {
            "対応表"
        } else {
            &files
        };
        let text = if reply["outgoing"] == true {
            format!("TeX の変更を反映  {names}  自分の変更は［同期］で TeX に反映")
        } else {
            format!("同期完了  {names}")
        };
        Ok(notice(3, &text))
    }

    fn review(
        &mut self,
        workspace: &Workspace,
        mut request: Value,
        plan: Value,
    ) -> Result<Option<Value>, String> {
        let dir = Path::new(request["root"].as_str().ok_or("Invalid worktree")?);
        check_buffers(workspace, dir, &plan)?;
        request["ticket"] = plan["ticket"].clone();
        match plan["status"].as_str() {
            Some("conflict") => {
                let item = &plan["conflicts"][0];
                let context = |side: &str| {
                    let left = item["left"].as_str().unwrap_or_default();
                    let right = item["right"].as_str().unwrap_or_default();
                    let choice = item[side].as_str().unwrap_or_default();
                    let change = if choice.is_empty() {
                        "削除".into()
                    } else {
                        choice.chars().take(500).collect::<String>()
                    };
                    format!("{left}【{change}】{right}")
                };
                let message = format!(
                    "同じ箇所に変更があります。どちらを残しますか？\nTeX  {}\nYumark  {}",
                    context("tex"),
                    context("yumark")
                );
                self.next += 1;
                let id = format!("yumark-sync-{}", self.next);
                self.pending = Some((id.clone(), request));
                Ok(Some(
                    json!({"jsonrpc":"2.0","id":id,"method":"window/showMessageRequest","params":{
                        "type":2,"message":message,"actions":[{"title":TEX},{"title":YU},{"title":"キャンセル"}]
                    }}),
                ))
            }
            Some("clean") => Ok(Some(notice(3, "TeX と Yumark は同期済みです。"))),
            Some("ready") => {
                request["plan"] = plan["plan"].clone();
                request["action"] = json!("apply");
                self.submit(request);
                Ok(None)
            }
            _ => Err("Fuzukue の同期結果を読み取れません。".into()),
        }
    }

    pub fn answer(&mut self, workspace: &Workspace, message: &Value) -> Option<Value> {
        if message["id"]
            .as_str()
            .is_some_and(|s| s.starts_with("yumark-jump-"))
        {
            return (message["result"]["success"] != true)
                .then(|| notice(2, "対応する原稿を開けませんでした。"));
        }
        if let Some(id) = message["id"].as_str()
            && id.starts_with("yumark-preview-")
        {
            return self.preview.answer(id, message);
        }
        let (id, _) = self.pending.as_ref()?;
        if message["id"].as_str() != Some(id.as_str()) {
            return None;
        }
        let (_, mut request) = self.pending.take()?;
        let side = match message["result"]["title"].as_str() {
            Some(TEX) => "tex",
            Some(YU) => "yumark",
            _ => return Some(notice(3, "同期を取り消しました。")),
        };
        let file = Path::new(request["root"].as_str()?).join(request["path"].as_str()?);
        let uri = Url::from_file_path(file).ok()?;
        self.selected(workspace, &json!(uri))?;
        request["choices"].as_array_mut()?.push(json!(side));
        self.submit(request);
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_lens_is_only_an_action_for_an_open_manuscript() {
        let mut ws = Workspace::default();
        let mut sync = Manuscripts::default();
        let mut caps = json!({});
        sync.configure(&json!({}), &mut caps);
        assert_eq!(caps["executeCommandProvider"]["commands"][0], COMMAND);
        let dir = env::temp_dir().join(format!("yulang-lens-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let file = dir.join("reading notes.tex");
        fs::write(&file, "hello\n").unwrap();
        let uri = Url::from_file_path(&file).unwrap();
        let doc =
            json!({"textDocument":{"uri":uri,"languageId":"latex","version":1,"text":"hello\n"}});
        assert_eq!(sync.actions(&ws, "textDocument/codeLens", &doc), json!([]));
        assert!(ws.notify("textDocument/didOpen", &doc).is_empty());
        assert_eq!(
            sync.actions(&ws, "textDocument/codeLens", &doc)[0]["command"]["arguments"][0],
            json!(uri)
        );
        assert_eq!(
            sync.actions(&ws, "textDocument/codeAction", &doc)[0]["command"],
            COMMAND
        );
        ws.notify(
            "textDocument/didChange",
            &json!({"textDocument":{"uri":uri,"version":2},
            "contentChanges":[{"text":"unsaved\n"}]}),
        );
        assert!(check_buffers(&ws, &dir, &json!({"inputs":["reading notes.tex"]})).is_err());
        assert!(ws.notify("textDocument/didClose", &doc).is_empty());
        assert_eq!(sync.actions(&ws, "textDocument/codeLens", &doc), json!([]));
        fs::remove_file(file).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
