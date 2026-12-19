use serde_json::{Value, json};
use yumark_app::{
    App, Change,
    screen::{Node, walk},
};

const BOOK: &str = include_str!("../examples/book.yu");

fn session(test: impl FnOnce(&mut App) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(move || test(&mut App::new(BOOK).unwrap()))
        .unwrap()
        .join()
        .unwrap();
}

fn text<'a>(app: &'a App, id: &str) -> &'a str {
    match walk(app.screen()).find(|n| n.id() == Some(id)) {
        Some(Node::Editor { value, .. }) => value,
        Some(Node::Button { title, .. }) => title,
        other => panic!("missing editor or button {id}: {other:?}"),
    }
}

fn call(app: &mut App, tool: &str, args: Value) -> Result<Change, String> {
    app.call(tool, args.as_object().unwrap())
}

#[test]
fn both_entry_points_drive_the_same_parent_handlers_and_diff() {
    session(|ui| {
        let mut client = App::new(BOOK).unwrap();
        let revision = ui.revision();
        let click = ui.click(revision, "add").unwrap();
        let event = call(&mut client, "add_chapter", json!({"title":"第1章"})).unwrap();
        assert_eq!(ui.screen(), client.screen());
        assert_eq!(click.revision, event.revision);
        assert!(!click.patches.is_empty());
        assert_eq!(click.patches, event.patches);
        assert_eq!(text(ui, "outline"), "第1章");
        assert_eq!(text(ui, "status"), "追加　第1章");
        assert!(ui.click(revision, "add").is_err());
        assert!(ui.click(click.revision, "outline").is_err());
        assert_eq!(ui.revision(), click.revision);
        let title = "🦉\n%{ignored} \"\\\" 0:;YU1\n";
        call(ui, "add_chapter", json!({"title":title})).unwrap();
        assert_eq!(text(ui, "outline"), format!("第1章\n{title}"));
        ui.click(ui.revision(), "add").unwrap();
        assert_eq!(text(ui, "outline"), format!("第1章\n{title}\n第3章"));
    });
}

#[test]
fn typed_inputs_and_yulang_failures_cannot_commit_an_event() {
    session(|app| {
        app.click(app.revision(), "add").unwrap();
        let revision = app.revision();
        let screen = app.screen().to_vec();
        for (name, args) in [
            ("book", json!({})),
            ("add_chapter", json!({})),
            ("add_chapter", json!({"title":""})),
            ("add_chapter", json!({"title":42})),
            ("add_chapter", json!({"title":"X","hidden":true})),
            ("undo_chapter", json!({"count":1,"confirm":"true"})),
            ("undo_chapter", json!({"count":1.5,"confirm":true})),
            ("undo_chapter", json!({"count":2,"confirm":true})),
            ("undo_chapter", json!({"count":1,"confirm":false})),
        ] {
            assert!(call(app, name, args).is_err());
            assert_eq!(app.revision(), revision);
            assert_eq!(app.screen(), screen);
        }
        call(app, "undo_chapter", json!({"confirm":true,"count":1})).unwrap();
        assert_eq!(text(app, "outline"), "");
        assert_eq!(text(app, "status"), "取り消し　第1章");
    });
}

#[test]
fn edits_replace_behavior_and_view_together_and_leave_the_state_alone() {
    session(|app| {
        app.click(app.revision(), "add").unwrap();
        let revision = app.revision();
        let before = app.screen().to_vec();
        let tools = app.tools();
        for bad in [
            BOOK.replace("outline::append ch.title", "outline::append 1"),
            BOOK.replace("editor(\"status\"", "editor(\"outline\""),
            BOOK.replace("next_chapter)[", "removal {count:1, confirm:true})["),
            BOOK.replace("show_app state", "show_app []"),
        ] {
            assert_ne!(bad, BOOK);
            app.reload(&bad).unwrap_err();
            assert_eq!(app.revision(), revision);
            assert_eq!(app.tools(), tools);
            assert_eq!(app.screen(), before);
        }
        app.click(revision, "add").unwrap();
        let edited = BOOK.replace("章を追加]", "新規章]").replace(
            "outline::append ch.title",
            "outline::append: \"改訂 \" + ch.title",
        );
        let change = app.reload(&edited).unwrap();
        assert!(!change.tools_changed);
        assert_eq!(text(app, "add"), "新規章");
        assert_eq!(text(app, "outline"), "第1章\n第2章");
        app.click(change.revision, "add").unwrap();
        assert_eq!(text(app, "outline"), "第1章\n第2章\n改訂 第3章");
    });
}

#[test]
fn a_button_can_use_integer_and_boolean_fields_but_only_registered_tools() {
    session(|app| {
        let source = BOOK.replace(
            "struct chapter derives mcp::Input:\n    -- 新しい章の題名。\n    title: str",
            "struct chapter {title:str} derives mcp::Input\nstruct private_input {x:int} derives mcp::Input",
        ).replace("[章を追加]", "[章を追加]\n\n\\button(\"undo\", \"undo_chapter\", removal {count:count, confirm:true})[取り消し]");
        app.reload(&source).unwrap();
        assert_eq!(app.tools().len(), 4);
        assert!(app.tools().iter().any(|t| t["name"] == "edit_manuscript"));
        assert!(app.tools().iter().any(|t| t["name"] == "edit_outline"));
        assert!(call(app, "private_input", json!({"x":42})).is_err());
        app.click(app.revision(), "add").unwrap();
        app.click(app.revision(), "undo").unwrap();
        assert_eq!(text(app, "status"), "取り消し　第1章");
        assert!(app.click(app.revision(), "undo").is_err());
        let unknown = source.replace("\"undo_chapter\", removal", "\"other\", removal");
        assert!(
            app.reload(&unknown)
                .unwrap_err()
                .contains("unregistered tool")
        );
    });
}

#[test]
fn the_app_has_no_ambient_file_access() {
    session(|app| {
        let source = BOOK.replace("model.items.join \"\\n\"", "std::io::file::read_text(std::text::path::of_bytes:std::text::str::to_bytes \"Cargo.toml\")");
        let error = app.reload(&source).unwrap_err();
        assert!(
            error.starts_with("Yulang execution:") && error.contains("std::io::file::file"),
            "{error}"
        );
        assert_eq!(app.revision(), 1);
    });
}

#[test]
fn generated_callbacks_preserve_names_and_check_registry_execution() {
    session(|app| {
        let alias = BOOK
            .replace("my add_chapter(", "my packet(")
            .replace("\"add_chapter\" add_chapter", "\"add_chapter\" packet");
        app.reload(&alias).unwrap();
        let rev = app.revision();
        for expr in ["()", "{ tools(); tools() }"] {
            let absent = BOOK.replace("book(tools(),", &format!("book({expr},"));
            let error = app.reload(&absent).unwrap_err();
            assert!(
                error.contains("tools()") || error.contains("YU1"),
                "{error}"
            );
            assert_eq!(app.revision(), rev);
        }
        app.click(rev, "add").unwrap();
        assert_eq!(text(app, "outline"), "第1章");
    });
}

#[test]
fn live_diagnostics_point_into_the_draft_before_derive_expansion() {
    session(|app| {
        let source = BOOK.replace("outline::append ch.title", "outline::append ch.unknown");
        let line = source
            .lines()
            .position(|s| s.contains("ch.unknown"))
            .unwrap()
            + 1;
        let error = app.reload(&source).unwrap_err();
        assert!(error.starts_with(&format!("{line}:")), "{error}");
        assert!(
            error.contains("\nelse: outline::append ch.unknown"),
            "{error}"
        );
        assert!(!error.contains("--> line"), "{error}");
        let error = app.reload("my broken = (").unwrap_err();
        assert!(
            error.starts_with("1:") && error.contains("syntax error"),
            "{error}"
        );
        assert_eq!(app.revision(), 1);
    });
}

#[test]
fn editing_by_id_and_calling_by_name_run_the_same_tool() {
    session(|app| {
        let mut client = App::new(BOOK).unwrap();
        let value = "🦉 序論\n%{ignored} 0:;YU1\n";
        let edit = app.edit(app.revision(), "outline", value).unwrap();
        let call = call(&mut client, "edit_outline", json!({"text":value})).unwrap();
        assert_eq!(edit.patches, call.patches);
        assert_eq!(edit.revision, call.revision);
        assert_eq!(app.screen(), client.screen());
        assert_eq!(text(app, "status"), "目次を編集");
        assert_eq!(text(app, "outline"), value);

        let before = app.screen().to_vec();
        assert!(app.edit(1, "outline", "stale").is_err());
        for id in ["add", "status", "unknown"] {
            assert!(app.edit(edit.revision, id, "not allowed").is_err());
        }
        assert_eq!(app.revision(), edit.revision);
        assert_eq!(app.screen(), before);

        app.edit(edit.revision, "outline", "").unwrap();
        app.click(app.revision(), "add").unwrap();
        assert_eq!(text(app, "outline"), "第1章");
    });
}

#[test]
fn manuscript_and_chapter_edits_survive_each_other_and_reload() {
    session(|app| {
        let manuscript = "序章\n\n川べりの梟 🦉\n%{literal} 0:;YU1\n";
        assert_eq!(text(app, "manuscript"), "");
        app.edit(app.revision(), "manuscript", manuscript).unwrap();
        assert_eq!(text(app, "status"), "原稿を編集");
        assert_eq!(text(app, "outline"), "");

        app.edit(app.revision(), "outline", "序章\n本文").unwrap();
        app.click(app.revision(), "add").unwrap();
        assert_eq!(text(app, "manuscript"), manuscript);
        assert_eq!(text(app, "chapters-list"), "序章\n本文\n第3章");
        call(app, "undo_chapter", json!({"confirm":true,"count":3})).unwrap();
        app.reload(&BOOK.replace("[章を追加]", "[追加]")).unwrap();
        assert_eq!(text(app, "manuscript"), manuscript);
        assert_eq!(text(app, "outline"), "序章\n本文");
        assert_eq!(text(app, "add"), "追加");

        call(app, "edit_manuscript", json!({"text":""})).unwrap();
        assert_eq!(text(app, "manuscript"), "");
        assert_eq!(text(app, "chapters-list"), "序章\n本文");
        app.reload(BOOK).unwrap();
        assert_eq!(text(app, "manuscript"), "");
        assert_eq!(text(app, "outline"), "序章\n本文");
    });
}

#[test]
fn editors_bind_only_to_registered_actions_with_one_string_field() {
    session(|app| {
        let bind =
            |name: &str| BOOK.replace(r#"toc, "edit_outline""#, &format!(r#"toc, "{name}""#));
        let initial = app.screen().to_vec();
        let rev = app.revision();
        assert!(
            app.reload(&bind("missing"))
                .unwrap_err()
                .contains("unregistered tool")
        );
        assert!(
            app.reload(&bind("undo_chapter"))
                .unwrap_err()
                .contains("one str field")
        );
        let number = BOOK.replacen("text: str", "text: int", 1).replace(
            "outline::replace req.text",
            "outline::replace req.text.show",
        );
        assert!(app.reload(&number).unwrap_err().contains("one str field"));
        assert_eq!(app.screen(), initial);
        assert_eq!(app.revision(), rev);

        // Derive the field name from the declaration. The add tool takes
        // a title rather than the edit tool's text.
        app.reload(&bind("add_chapter")).unwrap();
        let revision = app.revision();
        assert!(app.edit(revision, "outline", "").is_err());
        assert_eq!(app.revision(), revision);
        app.edit(revision, "outline", "終章").unwrap();
        assert_eq!(text(app, "status"), "追加　終章");
    });
}

#[test]
fn ordinary_columns_and_the_old_inbox_handler_still_work() {
    session(|app| {
        let (preamble, _) = BOOK.split_once(r"\workspace{").unwrap();
        let legacy = preamble.replace("collect_notices", "inbox")
            + r#"\column("main"){
\editor("outline", toc, "edit_outline")
}

\column("inbox"){
\editor("status", model.note)
}"#;
        app.reload(&legacy).unwrap();
        assert!(
            matches!(app.screen(), [Node::Column{id:a,..}, Node::Column{id:b,..}] if a=="main" && b=="inbox")
        );
        app.edit(app.revision(), "outline", "序論").unwrap();
        assert_eq!(text(app, "status"), "目次を編集");
        app.reload(BOOK).unwrap();
        assert_eq!(text(app, "chapters-list"), "序論");
        assert!(
            app.edit(app.revision(), "chapters-list", "read only")
                .is_err()
        );
    });
}

#[test]
fn explicit_layouts_use_one_workspace_and_distinct_top_level_tabs() {
    session(|app| {
        let (preamble, _) = BOOK.split_once(r"\workspace{").unwrap();
        let source = |body: &str| format!("{preamble}{body}\n");
        app.reload(&source(r"\workspace{}")).unwrap();
        assert!(matches!(app.screen(), [Node::Workspace { children }] if children.is_empty()));
        let rev = app.revision();
        let screen = app.screen().to_vec();
        for (body, message) in [
            (r#"\inbox("x")[X]{受信}"#, "one workspace"),
            (
                r"\workspace{中央}

\workspace{重複}",
                "one workspace",
            ),
            (r#"\workspace{\inbox("x")[X]{入れ子}}"#, "top-level"),
            (r#"\column("c"){\workspace{中央}}"#, "top-level"),
            (
                r#"\workspace{中央}

\editor("x","外側")"#,
                "ordinary root",
            ),
            (
                r#"\workspace{\editor("x","本文")}

\inbox("x")[題]{重複}"#,
                "duplicate screen id",
            ),
        ] {
            let error = app.reload(&source(body)).unwrap_err();
            assert!(error.contains(message), "{error}");
            assert_eq!(app.revision(), rev);
            assert_eq!(app.screen(), screen);
        }

        // A control on a tab dispatches to the same handlers as the workspace.
        let tab = source(
            r#"\inbox("first")[作業]{
\button("append","add_chapter",next_chapter)[追加]
}

\workspace{\editor("w",toc)}"#,
        );
        app.reload(&tab).unwrap();
        app.click(app.revision(), "append").unwrap();
        assert_eq!(text(app, "w"), "第1章");
    });
}
