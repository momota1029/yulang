# Testing and verification

## Start focused

Run the smallest check that directly exercises the changed responsibility, then broaden only when the focused result is understood.

For policy-only or repository-layout changes, the current deterministic baseline is:

```text
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```

These commands do not prove compiler behavior. Behavioral changes require relevant tests; broad checks do not replace focused tests.

## Verification budget

- Record/comment/link-only changes: inspect the diff and run only the checks needed for syntax or references.
- Local change: run focused tests for the owning responsibility. Defer the broad workspace check to a coherent boundary.
- Cross-layer or contract change: focused checks plus one broad check after the repair settles.
- Final certification: run the full required gate once on the final candidate, not after every intermediate patch.

Do not rerun an unchanged expensive suite after bookkeeping-only or comment-only changes.

## Test shape

Prefer:

- a small direct reproduction;
- the repository's existing fixture/golden form;
- a readable regression that names the contract;
- a sibling/generalized case derived from the root cause;
- explicit diagnostic text/span checks when those are contractual.

Avoid:

- giant tests with ambiguous failure causes;
- several independent spec changes in one case;
- tests that freeze incidental implementation detail;
- a new bespoke test format when an established one exists.

## Expected-output protection

Never update an expected value merely to match current implementation output. Expected values include:

- `assert_eq!` strings or structures;
- snapshots and golden files;
- expected types, effect rows, residuals, diagnostics, and spans;
- fixture metadata;
- a test name's semantic claim, such as `distinguishes` versus `coalesces`.

When a test fails, first assume the expectation may encode the intended contract. An expected-output update requires all of:

1. a reason, traced to the causal semantics, why the new behavior is correct;
2. confirmation that it matches an authoritative design/spec or an explicitly approved change;
3. a recorded explanation in the design, review record, or commit;
4. the user's approval when the change alters language-visible behavior.

Do not remove residual information, change a test's stated meaning, or weaken a diagnostic just to obtain green output.

## Heavy-suite safety

Do not run an unscoped or potentially heavy suite until its current resource behavior is known. If safety is uncertain:

1. inspect the current workspace and test inventory;
2. choose a module/test filter;
3. cap concurrency when appropriate;
4. establish monitoring or a kill condition for intentionally broad runs;
5. report what remains unverified.

Performance experiments and repeated timing runs follow `rules/performance.md`; test thoroughness alone does not authorize unbounded repetition.

## Comparison cleanup

- Check free space before a comparison. Give the task its own scratch directory and `CARGO_TARGET_DIR`. Reuse build outputs across compatible runs. Keep separate builds only while isolation or a cold build is needed.
- After each comparison, save the revisions, commands, measurements, and logs needed to reproduce or diagnose it. Once the relevant processes have exited, remove disposable targets, incremental caches, copied dependencies, test binaries, and temporary source copies.
- Clean up on failure, interruption, and handoff too. In scripts, register cleanup for disposable outputs before starting the test.
- Delete only paths created for this task that are safe to discard. Protect shared caches, other tasks' files, uncommitted work, and requested deliverables. Never clear `~/.cache` or a shared `target` wholesale.
- For a temporary Git worktree, check for modified, untracked, or valuable ignored files, commits that would be lost, and other users of the tree. Once clear, use `git worktree remove` without force.
- Recheck scratch paths and free space before finishing. Report the path, size, and reason for any temporary output left behind.

## Completion evidence

Report exact commands and results. Do not treat a historical test count as a permanent expected count. A green build verifies only what it ran; explain omitted suites and remaining risk. Also report when a broad suite was deliberately deferred to the phase/final boundary.
