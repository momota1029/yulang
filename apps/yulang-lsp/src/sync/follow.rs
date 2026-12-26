//! Observe only pairs open in this workspace. Filesystem events are hints.
//! The helper checks the saved digests, then verifies the same input set
//! again before committing any change.
use super::{Manuscripts, backend, check_buffers, notice, path};
use crate::workspace::Workspace;
use lsp_types::Url;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Default)]
struct Pair {
    files: BTreeSet<PathBuf>,
    last: Option<String>,
}

#[derive(Default)]
pub(super) struct Follower {
    enabled: bool,
    dynamic: bool,
    notify: bool,
    pairs: BTreeMap<PathBuf, Pair>,
}

impl Follower {
    pub(super) fn configure(&mut self, params: &Value) {
        let option = params["initializationOptions"]["manuscriptFollow"].as_str();
        self.enabled = option != Some("off");
        self.notify = option == Some("notify");
        self.dynamic = params["capabilities"]["workspace"]["didChangeWatchedFiles"]["dynamicRegistration"]
            == true;
    }

    fn registration(&self) -> Option<Value> {
        let patterns = [
            "tex",
            "TeX",
            "TEX",
            "inc",
            "sty",
            "cls",
            "def",
            "bib",
            "bbl",
            "yu.map.json",
            "png",
            "jpg",
            "jpeg",
            "svg",
            "pdf",
            "webp",
            // A literal lstinputlisting can be the last dependency a
            // coauthor supplies. Only paths in an open pair trigger status.
            "{py,jl,txt,r,R,m,c,h,cc,cpp,hpp,rs,lean,java,js,ts,scala,f,f90,hs,go,rb,sh,sql,lua}",
        ]
        .map(|ext| json!({"globPattern":format!("**/*.{ext}"),"kind":7}));
        self.dynamic.then(|| {
            json!({
                "jsonrpc":"2.0","id":"yumark-sync-watches","method":"client/registerCapability",
                "params":{"registrations":[{
                    "id":"yumark-sync-inputs","method":"workspace/didChangeWatchedFiles",
                    "registerOptions":{"watchers":patterns}
                }]}
            })
        })
    }
}

fn file_path(uri: &Value) -> Option<PathBuf> {
    let name = Url::parse(uri.as_str()?).ok()?.to_file_path().ok()?;
    Some(name.canonicalize().unwrap_or(name))
}

impl Manuscripts {
    pub fn observed(&mut self, workspace: &Workspace, method: &str, params: &Value) -> Vec<Value> {
        if !self.enabled || !self.follower.enabled {
            return Vec::new();
        }
        let doc = &params["textDocument"]["uri"];
        if method == "textDocument/didClose" {
            if let Some(file) = file_path(doc) {
                self.follower.pairs.remove(&file);
            }
            return Vec::new();
        }
        if !matches!(
            method,
            "initialized" | "textDocument/didOpen" | "workspace/didChangeWatchedFiles"
        ) || backend().is_none()
        {
            return Vec::new();
        }
        if method == "initialized" {
            return self.follower.registration().into_iter().collect();
        }
        let mut check = BTreeSet::new();
        if method == "textDocument/didOpen" {
            if let Some(file) = path(doc)
                && self.selected(workspace, doc).is_some()
                && (file
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("tex"))
                    || file.with_extension("yu.map.json").is_file())
            {
                check.insert(file);
            }
        } else {
            let changed: BTreeSet<_> = params["changes"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|item| file_path(&item["uri"]))
                .collect();
            for (file, pair) in &self.follower.pairs {
                if !changed.is_disjoint(&pair.files) {
                    check.insert(file.clone());
                }
            }
            // A first sync can create a pair while the editor is open.
            for (uri, _) in workspace.buffers() {
                if let Some(file) = path(&json!(uri))
                    && matches!(
                        file.extension().and_then(|s| s.to_str()),
                        Some("tex" | "TEX" | "TeX" | "yu")
                    )
                    && changed.contains(&file.with_extension("yu.map.json"))
                {
                    check.insert(file);
                }
            }
        }

        for file in check {
            let Some(root) = self
                .roots
                .iter()
                .filter(|r| file.starts_with(r))
                .max_by_key(|r| r.components().count())
                .cloned()
            else {
                continue;
            };
            if let Ok(path) = file.strip_prefix(&root) {
                let rel = path.to_string_lossy().replace('\\', "/");
                self.submit(json!({"action":"status","root":root,"path":rel}));
            }
        }
        Vec::new()
    }

    pub(super) fn follow(
        &mut self,
        workspace: &Workspace,
        request: &Value,
        status: Value,
    ) -> Result<Option<Value>, String> {
        let root = Path::new(request["root"].as_str().ok_or("Invalid root")?);
        let rel = request["path"].as_str().ok_or("Invalid file")?;
        let file = &root.join(rel);
        if status["status"] != "tracked" {
            self.follower.pairs.remove(file);
            return Ok(None);
        }
        let files: BTreeSet<_> = status["inputs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .map(|s| root.join(s))
            .collect();
        if self
            .follower
            .pairs
            .get(file)
            .is_none_or(|pair| !files.is_subset(&pair.files))
        {
            // Don't lose a checkout event that arrived during the initial
            // status query, before the new paths were in the subscription.
            self.submit(request.clone());
        }
        let pair = self.follower.pairs.entry(file.to_owned()).or_default();
        pair.files = files;
        if status["changed"] == json!([]) && status["missing"] == json!([]) {
            pair.last = None;
            return Ok(None);
        }
        let version = status["version"].as_str().ok_or("対応表の版が不明です。")?;
        if pair.last.as_deref() == Some(version) {
            return Ok(None);
        }
        pair.last = Some(version.to_owned());
        for sibling in self.follower.pairs.values_mut() {
            if sibling.files.contains(file) {
                sibling.last = Some(version.to_owned());
            }
        }
        check_buffers(workspace, root, &status)?;
        if self.follower.notify || status["missing"] != json!([]) {
            return Ok(Some(notice(
                2,
                &format!("{} の入力に変更があります。［同期］で確認できます。", rel),
            )));
        }
        let request = json!({"root":root,"path":rel,"paired_only":true,"follow":version});
        self.submit(request);
        Ok(None)
    }
}
