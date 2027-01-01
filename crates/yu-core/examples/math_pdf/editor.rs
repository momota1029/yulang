//! Standard input/output transport for native Yumark editors.
#[path = "../../native/allocator.rs"]
mod allocator;
use serde_json::{Value, json};
use std::{
    collections::HashSet,
    env,
    io::{self, BufRead, Write},
    path::PathBuf,
    sync::mpsc,
};
use yu_core::yumark::{Draft, Item, Problem, Reveal, Session};
use yumark_editor::protocol::{FEATURES, Header, Hello, Request, Tagged};

#[derive(Default)]
struct Connection {
    known: HashSet<u32>,
    last_draft: Option<Header>,
}

type Completion = mpsc::Sender<Result<(), String>>;

fn main() -> Result<(), String> {
    let (finish, finished) = mpsc::channel();
    std::thread::Builder::new()
        .name("yumark-canvas".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let result = std::panic::catch_unwind(|| serve(&finish))
                .unwrap_or_else(|_| Err("typesetter aborted".to_string()));
            let _ = finish.send(result);
        })
        .map_err(|e| e.to_string())?;
    finished.recv().map_err(|e| e.to_string())?
}

// A supervising editor keeps stdin open for the entire request, with
// exactly one outstanding call. EOF there means the owner was cancelled
// or died. Let main return even if a large book is still being composed.
// Ordinary one-shot CLI pipes close stdin before receiving their reply.
fn requests(finish: &Completion) -> Result<Box<dyn Iterator<Item = io::Result<String>>>, String> {
    if env::var_os("YUMARK_EXIT_ON_STDIN_CLOSE").as_deref() != Some("1".as_ref()) {
        return Ok(Box::new(io::stdin().lock().lines()));
    }
    let done = finish.clone();
    let (send, lines) = mpsc::sync_channel(0);
    std::thread::Builder::new()
        .name("yumark-input".into())
        .spawn(move || {
            for line in io::stdin().lock().lines() {
                if send.send(line).is_err() {
                    return;
                }
            }
            let _ = done.send(Ok(()));
        })
        .map_err(|e| e.to_string())?;
    Ok(Box::new(lines.into_iter()))
}

// Produce comparable LaTeX from the two closed editor buffers. Use the
// manuscript compiler and the structured printer without loading fonts,
// laying out pages, opening a document by name or running a TeX engine.
fn latex_pair(line: &str) -> Result<Value, String> {
    use std::{collections::HashMap, sync::Arc};
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Pair {
        entry: String,
        sources: [String; 2],
        #[serde(default)]
        files: HashMap<String, String>,
    }
    let Pair {
        entry,
        sources,
        files,
    } = serde_json::from_str(line).map_err(|e| e.to_string())?;
    let name = |s: &str| !s.starts_with('.') && !s.contains(['/', '\\', ':', '\0']);
    if !entry.ends_with(".yu")
        || !name(&entry)
        || files.keys().any(|k| !k.ends_with(".bib") || !name(k))
    {
        return Err("expected an entry name and sibling bibliographies".to_owned());
    }
    let entry = PathBuf::from(entry);
    let mut files: HashMap<PathBuf, Arc<str>> = files
        .into_iter()
        .map(|(path, s)| (path.into(), s.into()))
        .collect();
    let mut rendered = Vec::with_capacity(2);
    for source in sources {
        files.insert(entry.clone(), source.into());
        rendered.push(yu_core::yumark::latex(&entry, &files).map_err(|e| e.to_string())?);
    }
    Ok(json!({"sources":rendered}))
}

fn serve(finish: &Completion) -> Result<(), String> {
    let mut args = env::args().skip(1);
    let name = args.next().ok_or("missing entry file")?;
    // Isolate decoding from the long-lived typesetter. The host provides
    // exactly one bounded buffer and can cancel it independently of edits.
    if matches!(name.as_str(), "--preview-figure" | "--figure-size") && args.len() == 1 {
        use std::io::Read;
        let mut bytes = Vec::new();
        io::stdin()
            .lock()
            .take((16 << 20) + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        let file = args.next().unwrap();
        let data = if name == "--figure-size" {
            json!(yu_core::yumark::figure_size(&file, bytes)?)
                .to_string()
                .into_bytes()
        } else {
            yu_core::yumark::preview_figure(&file, bytes)?
        };
        return io::stdout()
            .lock()
            .write_all(&data)
            .map_err(|e| e.to_string());
    }
    let measure = name == "--measure-layout";
    let references = name == "--reference-index";
    let name = if measure || references {
        args.next().ok_or("missing entry file")?
    } else {
        name
    };
    if matches!(
        name.as_str(),
        "--tex-draft" | "--tex-document" | "--check-map" | "--latex-source"
    ) && args.len() == 0
    {
        let line = requests(finish)?
            .next()
            .transpose()
            .map_err(|e| e.to_string())?
            .unwrap_or_default();
        use yu_core::yumark::tex_map;
        let result = if name == "--latex-source" {
            latex_pair(&line)
        } else if name == "--check-map" {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Pair {
                tex: String,
                yu: String,
                map: Value,
            }
            serde_json::from_str::<Pair>(&line)
                .map_err(|e| e.to_string())
                .and_then(|pair| {
                    tex_map::verify(&pair.map, &pair.tex, &pair.yu)
                        .map(|count| json!({"items":count, "review":"pending"}))
                        .map_err(str::to_owned)
                })
        } else {
            serde_json::from_str::<tex_map::Request>(&line)
                .map_err(|e| e.to_string())
                .and_then(|request| {
                    if name == "--tex-document" {
                        request.convert_document()
                    } else {
                        request.convert()
                    }
                    .map_err(str::to_owned)
                })
        }
        .unwrap_or_else(|error| json!({"error":error}));
        return writeln!(io::stdout().lock(), "{result}").map_err(|e| e.to_string());
    }
    let dir = PathBuf::from(args.next().ok_or("missing font directory")?);
    let symbols = args.next().ok_or("missing math symbols")?;
    let mut session =
        Session::from_font_directory(&name, &dir, &symbols).map_err(|e| e.to_string())?;
    let mut connection = Connection::default();
    for line in requests(finish)? {
        let line = line.map_err(|e| e.to_string())?;
        let mut bytes = Vec::new();
        let response = if measure || references {
            use yu_core::typeset::pdf::mixed::measurement;
            let build = || {
                let reply = connection.reply(&mut session, &line, &mut bytes);
                if reply.get("error").is_some() {
                    Err(reply.to_string())
                } else {
                    Ok(())
                }
            };
            if references {
                measurement::capture_references(build)?
            } else {
                measurement::capture(build)?
            }
        } else {
            connection.reply(&mut session, &line, &mut bytes)
        };
        // Only an explicit export has a binary payload after the JSON line.
        let mut out = io::stdout().lock();
        writeln!(out, "{response}")
            .and_then(|_| out.write_all(&bytes))
            .and_then(|_| out.flush())
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

impl Connection {
    fn reply(&mut self, session: &mut Session, line: &str, bytes: &mut Vec<u8>) -> Value {
        let (header, result) = match serde_json::from_str::<Tagged>(line) {
            Ok(tagged) => {
                let header = tagged.header();
                let transient = match tagged.request {
                    Request::Draft { .. } | Request::Place { .. } => header,
                    // Even a failed new build invalidates the previous draft base.
                    Request::Build { revision, .. } => {
                        self.last_draft = self.last_draft.filter(|h| h.revision >= revision);
                        None
                    }
                    _ => None,
                };
                let result = match (transient, self.last_draft) {
                    (Some(new), Some(last))
                        if new.revision == last.revision && new.request_id <= last.request_id =>
                    {
                        Err(Problem::Message("outdated draft request".into()))
                    }
                    _ => answer(session, tagged.request, &mut self.known, bytes),
                };
                // A rejected future revision cannot block the current one.
                if result.is_ok()
                    && let Some(id) = transient
                {
                    self.last_draft = Some(id);
                }
                (header, result)
            }
            // A valid header can still identify a malformed payload.
            Err(e) => (
                serde_json::from_str::<Header>(line).ok(),
                Err(Problem::Message(e.to_string())),
            ),
        };
        let mut reply = result.unwrap_or_else(|error| json!({"error":error}));
        if let Some(header) = header {
            reply["revision"] = header.revision.into();
            reply["request_id"] = header.request_id.into();
        }
        reply
    }
}

fn answer(
    session: &mut Session,
    req: Request,
    known: &mut HashSet<u32>,
    bytes: &mut Vec<u8>,
) -> Result<Value, Problem> {
    match req {
        Request::Hello => Ok(json!(Hello::current())),
        Request::Build {
            revision,
            changes,
            english,
            reveal,
        } => {
            let changes = changes
                .into_iter()
                .map(|(path, text)| (PathBuf::from(path), text));
            let reveal = reveal.map(|target| Reveal {
                file: target.file.into(),
                start: target.start,
                end: target.end,
            });
            let frame = session.build(revision, changes, english, reveal.as_ref())?;
            let info = serde_json::to_string(frame).map_err(|e| e.to_string())?;
            Ok(json!({"info":info,"features":FEATURES}))
        }
        Request::View {
            revision,
            first,
            end,
            base,
            reset,
        } => {
            if reset {
                known.clear();
            }
            session.canvas(revision, first..end, base.filter(|_| !reset), known)
        }
        Request::Navigation {
            revision,
            first,
            end,
        } => Ok(json!({"navigation":session.navigation(revision,first..end)?})),
        Request::Locate {
            revision,
            file,
            offset,
        } => Ok(json!({"hit":session.locate(revision, file.as_ref(), offset)?})),
        Request::Draft {
            revision,
            text,
            page,
        } => {
            let draft = session.draft(revision, &text)?;
            draft_reply(session, &draft, page)
        }
        Request::Place {
            revision,
            panel,
            x,
            y,
        } => {
            let draft = session.place(revision, panel, x, y)?;
            let page = draft.frame().area.panels[panel].page;
            draft_reply(session, &draft, page)
        }
        Request::Latex {
            revision,
            labels,
            label_aliases,
        } => {
            // Both fields refer to the accepted revision, even during a
            // placement trial. Clients can collect the named buffers without
            // interpreting TeX commands or scanning the project directory.
            let latex = session.latex_with_aliases(revision, &labels, &label_aliases)?;
            let figures = session.pdf_image_names(revision)?;
            Ok(json!({"latex":latex, "figures":figures}))
        }
        Request::Pdf { revision } => {
            let images = session.pdf_image_names(revision)?;
            if !images.is_empty() {
                // Keep the error field for older clients. No binary payload
                // follows this reply, so they stay in sync with the worker.
                return Ok(
                    json!({"error":"slide image buffers required", "required_images":images}),
                );
            }
            *bytes = session.pdf(revision)?;
            Ok(json!({"bytes":bytes.len()}))
        }
        Request::PdfWithImages {
            revision,
            mut images,
        } => {
            use base64::{Engine as _, engine::general_purpose::STANDARD};
            let names = session.pdf_image_names(revision)?;
            if names.len() != images.len() {
                return Err("unexpected slide image count".to_owned().into());
            }
            let mut budget: usize = 64 << 20;
            let mut buffers = std::collections::HashMap::new();
            for name in names {
                let data = images
                    .remove(name)
                    .ok_or_else(|| format!("missing slide image {name:?}"))?;
                let limit = budget.min(16 << 20);
                if data.len() > limit.div_ceil(3) * 4 {
                    return Err("slide image byte limit exceeded".to_owned().into());
                }
                let raw = STANDARD
                    .decode(data)
                    .map_err(|_| format!("invalid slide image encoding {name:?}"))?;
                if raw.len() > limit {
                    return Err("slide image byte limit exceeded".to_owned().into());
                }
                budget -= raw.len();
                buffers.insert(name.to_owned(), raw);
            }
            *bytes = session.pdf_with_images(revision, buffers)?;
            Ok(json!({"bytes":bytes.len()}))
        }
    }
}

fn draft_reply(session: &Session, draft: &Draft, page: usize) -> Result<Value, Problem> {
    let index = page.min(draft.frame().count.saturating_sub(1));
    let sheet = draft.page(index)?;
    // Drafts never seed the canonical patch base or path dictionary.
    let mut sent = HashSet::new();
    let mut paths = vec![];
    for item in sheet.items {
        if let Item::Glyph(key, ..) = item
            && sent.insert(*key)
        {
            paths.push((*key, session.glyph(*key)?));
        }
    }
    Ok(
        json!({"info":serde_json::to_string(draft.frame()).map_err(|e| e.to_string())?,
                "view":draft.view(index)?, "patch":false, "paths":paths, "deferred":draft.deferred}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use yumark_editor::protocol::{Feature, VERSION};

    #[test]
    #[ignore = "needs YUMARK_FONTS containing the standard fonts"]
    fn latex_reply_lists_only_the_figures_in_the_requested_edition() {
        std::thread::Builder::new()
            .stack_size(32 << 20)
            .spawn(|| {
                let folder = PathBuf::from(env::var_os("YUMARK_FONTS").unwrap());
                let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
                let mut bytes = Vec::new();
                let mut known = HashSet::new();
                for (revision, figure) in [(1, "a.png"), (2, "two.pdf")] {
                    let source = format!(
                        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())

...

\graphic(points=60, height=15, "{figure}")

\graphic(points=70, height=14, "{figure}")
"#
                    );
                    session
                        .build(
                            revision,
                            [(PathBuf::from("main.yu"), Some(source.into()))],
                            true,
                            None,
                        )
                        .unwrap();
                    let request = |revision| Request::Latex {
                        revision,
                        labels: vec![],
                        label_aliases: vec![],
                    };
                    let result =
                        answer(&mut session, request(revision), &mut known, &mut bytes).unwrap();
                    assert_eq!(result["figures"], json!([figure]));
                    assert_eq!(result["latex"].as_str().unwrap().matches(figure).count(), 2);
                    assert!(
                        answer(&mut session, request(revision - 1), &mut known, &mut bytes)
                            .is_err()
                    );
                    assert!(bytes.is_empty());
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn latex_sync_compares_only_supplied_buffers() {
        for (entry, files) in [
            ("../main.yu", json!({})),
            ("main.yu", json!({"other.yu": ""})),
            ("main.yu", json!({"sub/references.bib": ""})),
        ] {
            let input = json!({"entry":entry, "sources":["", ""], "files":files});
            assert!(
                latex_pair(&input.to_string())
                    .unwrap_err()
                    .contains("sibling")
            );
        }
    }

    #[test]
    fn negotiation_ignores_new_features_but_checks_the_version() {
        assert_eq!(json!(Request::Hello), json!({"op": "hello"}));
        let mut hello: Hello = serde_json::from_value(json!({
            "version": VERSION, "features": ["new_feature", "draft", "request_id"]
        }))
        .unwrap();
        assert!(hello.supports(Feature::Draft));
        assert!(hello.supports(Feature::RequestId));
        assert!(Hello::current().supports(Feature::PdfImages));
        assert!(Hello::current().supports(Feature::Navigation));
        assert!(!hello.supports(Feature::PdfImages));
        let images = json!({"op":"pdf_with_images","revision":7,"images":{"a.png":"AQID"}});
        let request: Request = serde_json::from_value(images.clone()).unwrap();
        assert_eq!(request.revision(), Some(7));
        assert_eq!(json!(request), images);
        assert!(!hello.supports(Feature::Unknown));
        assert!(!hello.supports(Feature::Place));
        hello.version += 1;
        assert!(!hello.supports(Feature::Draft));
    }

    #[test]
    fn desktop_request_and_reply_ids_round_trip_as_u64() {
        let tagged = Request::Draft {
            revision: 3,
            text: "$".into(),
            page: 0,
        }
        .with_id(u64::MAX);
        let line = serde_json::to_string(&tagged).unwrap();
        let decoded: Tagged = serde_json::from_str(&line).unwrap();
        let header = decoded.header().unwrap();
        assert_eq!(
            header,
            Header {
                revision: 3,
                request_id: u64::MAX
            }
        );
        assert!(matches!(decoded.request, Request::Draft { page: 0, .. }));
        let reply: Header = serde_json::from_value(json!({
            "revision": 3, "request_id": u64::MAX, "error": "outdated preview"
        }))
        .unwrap();
        assert_eq!(header, reply);
    }
}
