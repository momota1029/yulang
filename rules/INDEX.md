# Yulang repository rules

`rules/` holds durable repository policy. Root `AGENTS.md` is the operating map and conversation contract; it points here instead of copying these rules.

- [`workflow.md`](workflow.md) — context, work shape, delegation, records, completion report.
- [`git-concurrency.md`](git-concurrency.md) — staging, commits, pushes, worktrees.
- [`compiler-engineering.md`](compiler-engineering.md) — responsibility boundaries, phases, diagnostics, file shape, comments.
- [`parser-chasa.md`](parser-chasa.md) — `chasa-recover` parser-combinator conventions.
- [`bug-fixing.md`](bug-fixing.md) — root-cause diagnosis and repair placement.
- [`performance.md`](performance.md) — hot paths and measurement budgets.
- [`testing.md`](testing.md) — focused verification, expected-output protection, heavy-suite safety.
- [`notes/style/yulang.md`](../notes/style/yulang.md) — Yulang source style for function definitions, application, and composition.
- [`documentation.md`](documentation.md) — public documentation and style-guide routing.
- [`codex-quirks.md`](codex-quirks.md) — observed agent failure patterns and countermeasures.
- [`codex-delegation.md`](codex-delegation.md) — dispatching Codex workers asynchronously: parameters, collecting, waking on completion.

Design documents: [`notes/design/INDEX.md`](../notes/design/INDEX.md).
