//! Read-only code action. The typesetter runs in the sync worker. Only
//! a PDF in the language server's private temporary directory can be opened.
use super::{Url, Value, Workspace, json, notice};
use base64::{Engine, engine::general_purpose::STANDARD};
use std::{io::Write, path::Path};
use tempfile::TempDir;

#[derive(Default)]
pub(super) struct Viewer {
    pub(super) enabled: bool,
    next: u64,
    current: Option<(String, TempDir, usize, usize)>,
}

fn buffer_names<'a>(ws: &'a Workspace, root: &'a Path) -> impl Iterator<Item = (String, &'a str)> {
    ws.buffers().filter_map(move |(uri, text)| {
        let file = uri.to_file_path().ok()?.canonicalize().ok()?;
        let relative = file.strip_prefix(root).ok()?.to_str()?.replace('\\', "/");
        if relative.split('/').any(|s| s.starts_with('.')) {
            return None;
        }
        match file.extension()?.to_str()?.to_ascii_lowercase().as_str() {
            "tex" | "inc" | "sty" | "cls" | "def" | "bib" => Some((relative, text)),
            _ => None,
        }
    })
}

pub(super) fn request(workspace: &Workspace, root: &Path, name: &str) -> Result<Value, String> {
    let mut buffers = serde_json::Map::new();
    let mut remaining = 4 * 1024 * 1024usize;
    for (file, text) in buffer_names(workspace, root) {
        remaining = remaining
            .checked_sub(text.len())
            .ok_or("開いている TeX と文献の容量が 4 MiB を超えました。")?;
        buffers.insert(file, Value::String(text.to_owned()));
    }
    Ok(json!({"root":root, "path":name, "action":"preview", "format":"pdf", "buffers":buffers}))
}

impl Viewer {
    pub(super) fn show(
        &mut self,
        workspace: &Workspace,
        request: &Value,
        reply: Value,
    ) -> Result<Value, String> {
        let root = Path::new(request["root"].as_str().ok_or("作業フォルダがありません")?);
        let inputs = reply["inputs"]
            .as_array()
            .ok_or("プレビューの原稿がありません")?;
        for (file, text) in buffer_names(workspace, root) {
            if inputs.iter().any(|f| f == &file) && request["buffers"][file] != text {
                return Err(
                    "編集中の原稿が変わりました。もう一度プレビューを開いてください。".into(),
                );
            }
        }
        let bytes = STANDARD
            .decode(reply["pdf"].as_str().ok_or("PDF がありません")?)
            .map_err(|err| err.to_string())?;
        if !bytes.starts_with(b"%PDF-") {
            return Err("PDF を受け取れませんでした。".into());
        }
        let mut builder = tempfile::Builder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            builder.permissions(std::fs::Permissions::from_mode(0o700));
        }
        let dir = builder
            .prefix("yumark-")
            .tempdir()
            .map_err(|err| err.to_string())?;
        let file = dir.path().join("Yumark.pdf");
        std::fs::File::create_new(&file)
            .and_then(|mut f| f.write_all(&bytes))
            .map_err(|err| err.to_string())?;
        let uri = Url::from_file_path(&file).map_err(|_| "PDF の場所を参照できません")?;
        self.next += 1;
        let id = format!("yumark-preview-{}", self.next);
        self.current = Some((
            id.clone(),
            dir,
            reply["pending"].as_u64().unwrap_or(0) as usize,
            reply["raw"].as_u64().unwrap_or(0) as usize,
        ));
        Ok(
            json!({"jsonrpc":"2.0","id":id,"method":"window/showDocument",
            "params":{"uri":uri,"external":true,"takeFocus":true}}),
        )
    }

    pub(super) fn answer(&self, id: &str, message: &Value) -> Option<Value> {
        let (current, dir, pending, raw) = self.current.as_ref()?;
        if id != current {
            return None;
        }
        if message["result"]["success"] != true {
            return Some(notice(
                2,
                &format!(
                    "PDF のプレビュー先  {}",
                    dir.path().join("Yumark.pdf").display()
                ),
            ));
        }
        if *pending + *raw > 0 {
            return Some(notice(
                2,
                &format!("変換保留 {pending} 件、未変換の数式 {raw} 件"),
            ));
        }
        None
    }
}
