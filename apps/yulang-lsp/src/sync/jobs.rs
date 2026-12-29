use super::{Manuscripts, call, notice, path};
use crate::{Event, workspace::Workspace};
use serde_json::Value;
use std::{io, path::Path, sync::mpsc::SyncSender};

pub(crate) struct Completed {
    request: Value,
    result: Result<Value, String>,
}

fn open(workspace: &Workspace, request: &Value) -> bool {
    let Some(root) = request["root"].as_str() else {
        return false;
    };
    let Some(name) = request["path"].as_str() else {
        return false;
    };
    let file = Path::new(root).join(name);
    workspace
        .buffers()
        .any(|(uri, _)| path(&Value::String(uri.to_string())).is_some_and(|p| p == file))
}

impl Manuscripts {
    pub(super) fn submit(&mut self, request: Value) {
        if matches!(request["action"].as_str(), Some("positions" | "preview")) {
            self.queue.retain(|job| job["action"] != request["action"]);
        }
        if request["action"] == "status" {
            // One pending check is enough for a batch of checkout events.
            if !self.queue.contains(&request) {
                self.queue.push_back(request);
            }
        } else {
            self.queue.push_front(request);
        }
    }

    pub(crate) fn start(
        &mut self,
        workspace: &Workspace,
        tx: &SyncSender<Event>,
    ) -> io::Result<()> {
        if self.busy {
            return Ok(());
        }
        while let Some(request) = self.queue.pop_front() {
            if !open(workspace, &request) {
                continue;
            }
            let output = tx.clone();
            std::thread::Builder::new()
                .name("manuscript-sync".into())
                .spawn(move || {
                    let result = call(&request);
                    let _ = output.send(Event::Sync(Completed { request, result }));
                })?;
            self.busy = true;
            break;
        }
        Ok(())
    }

    pub(crate) fn completed(&mut self, workspace: &Workspace, done: Completed) -> Option<Value> {
        self.busy = false;
        let Completed { request, result } = done;
        let status = request["action"] == "status";
        let applied = request["action"] == "apply";
        if !applied && !open(workspace, &request) {
            return None;
        }
        let answer = result.and_then(|reply| {
            if request["action"] == "preview" {
                self.preview.show(workspace, &request, reply).map(Some)
            } else if request["action"] == "positions" {
                self.jump(workspace, &request, &reply).map(Some)
            } else if status {
                self.follow(workspace, &request, reply)
            } else if applied {
                Self::published(&reply).map(Some)
            } else {
                self.review(workspace, request, reply)
            }
        });
        match answer {
            Ok(event) => event,
            Err(err) => Some(notice(if status { 2 } else { 1 }, &err)),
        }
    }
}
