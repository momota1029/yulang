# I-136 独立監査（C651）

2026-12-06。仕様と監督指示は `integration/m1-final` の `1258475ea30ce155b49846f96b4a588a854902c7` に固定した。対象は命題固定 `8521230f6296733770d30adaf7de20fc1c801b97`、証明 `f19454bcf109779f121eec81f177289cb3281e6c`、原本への適用を含む公開ソース `e6bdab26ea1c7767eaadc4b89bbf67018ae19705`。周報は `082b3c4ad65bcd08866828cdb2f8a27ee84416cf` から読んだ。この周報コミットと公開ソースの間に Lean ソースやリプレイの差分はない。[I-136](../../plan/dots-inbox.md#L1693-L1707) · [C651 周報](https://github.com/momota1029/yulang/blob/082b3c4ad65bcd08866828cdb2f8a27ee84416cf/notes/handoff/dots-cycle-651.md) · [C651 guard 一覧](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/notes/design/i136-c651/README.md)

| 項目 | 判定 | 根拠 |
| --- | --- | --- |
| 1. 固定 | **Pass** | C648 の 47、C650 の 28、C651 の 10 blob と各 manifest が一致。C650 の成果物と独立監査も維持。 |
| 2. 入力 | **Partial** | `input_only_iff651` は元ファイル束と出現のパス・ordinal のみ。固定命題の第1節には射影と roster を受け取る局所的な前提が残る。 |
| 3. 仕様との一致 | **Partial** | 正常側と訂正 docstring は合格。診断側は元窓を読むが、窓の外で始まったコメントと引数の文法を見落とす。 |
| 4. 両方向と対照 | **Partial** | 原本適用、呼び出しなし、ordinal ±1、別ファイル、行コメント、UTF-8、選出不能は期待どおり。閉じていないブロックコメントの中でも同じ診断を受理する。 |
| 5. 未読込ファイルの不変性 | **Pass** | 条件付き等式を厳格に再検査し、未読込の既存パスを不正 UTF-8 に替えて診断・正常の両経路で同一出力を確認。 |
| 6. 厳格ビルドとリプレイ | **Pass** | Lean 4.35.0 で C651 の公開リプレイ、独立対照、C650 の厳格ビルドと対照を再実行。 |
| 7. 範囲の記載 | **Partial** | 子 role と裸の子 impl の延期は記載済み。公開版 README 内の参照先に問題があり、コメント文脈と引数文法の制限も記載されていない。 |

## 1. 固定

C650 終了 `b14bd0375b5e862d35ba4d0ad26191a961ab1553` から周報まで、さらに取得済みの `origin/work/dots-main` `23b3fd801db69ecf67ee1a4639539f80d55c75b4` までの ancestry path を全て照合した。後者まで C648/C650 は各 19 revision、C651 は固定後 17 revision で一致した。固定した `I136Goal651.lean` の blob は `7973aa73bdcbc32c1ac284d759a0360701ec4770`。C650 の設計一式、周報、C650 名の Lean ファイル群も各 revision で同一。統合側の C650 監査一式は親コミットと同一である。[固定検査](probes/freeze.py)

## 2. 入力と量化

`ScopedDiagnosticOccurrenceI136651` の外側は `∀ files q`。ファイルはパスと元バイト列、`q` はパスと ordinal を持つ。第1節はさらに `∀ p s, StaticWritten files q p s → …` と書かれている。ここで `p : PackedEntry` と `s : LoadedMethods` は局所全称変数であり、その方向を適用するには `StaticWritten` の証拠が要る。第2節は任意の受理済み出力について書かれた結果を得る。`input_only_iff651` では左辺を `∃ p s, …`、右辺を `∃ out, …` とし、利用側に残る引数は `files q` だけになる。候補、勝者、診断、各窓は元の関係内で構成される。I-136 の「存在証人のみ」を固定命題の第1節にも適用すると、当該節の量化に差が残る。[固定命題の具体箇所](https://github.com/momota1029/yulang/blob/8521230f6296733770d30adaf7de20fc1c801b97/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.lean#L25-L41) · [入力のみの系](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Proof651.lean#L153-L172)

## 3. 元の呼び出しと静的検査

`ScopedCall` は末尾の二行ブロックから、先行行の UTF-8 バイト長を使って出現窓を作る。`readOccurrence` は一意の元ファイルから半開窓を切り出し、UTF-8 の往復と `readsConsumerLine` を検査する。`OccurrenceWritten` もその窓の文字列だけを読む。`consumer_line_exact` と `occurrence_exact` が結び付けるのは、この局所的な読取りとその書かれた関係である。呼び出し行より前の字句状態は両者の条件に入らない。[窓と行の定義](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Syntax651.lean#L19-L46)

- **コメント内の誤受理。** `my released = [grain::sprout].pack ()` の末尾に ` /*` を足す。Lean は元の診断 packet を返し、その提出も受理する。`yu-syntax` は次の行を末尾まで `BlockComment` として読み、そこに `FieldTail` や引数は出ない。[open-block-comment.yu](fixtures/open-block-comment.yu) · [仕様 §1.2](../../../spec/01-lexical.md#L16-L31)
- **不正な引数の誤受理。** 引数だけを `if else` に替えても元の packet を返し、受理する。`parseArg` の通常の二語分岐は二つの `ident` で受け取り、`ConsumerLineWritten` が成立する。構文解析器では `if` の条件と `else` の本体が欠け、末尾行のバイト位置 1192 と 1196 で構造回復が起きる。[reserved-argument.yu](fixtures/reserved-argument.yu) · [仕様 §3.6](../../../spec/03-expressions.md#L198-L212) · [Lean の行対照](probes/Directions.lean)
- **正準綴りによる対象外。** `answer` と `=` の間の空白を一つ増やしても `yu-syntax` は回復なしで呼び出しを読む。旧静的スキャンも同じ故障を返すが、C651 は診断を返さず packet も受理しない。公開 README の正準綴りから生じる範囲制限の実例である。[extra-space.yu](fixtures/extra-space.yu)

正常側の `check651_resolved_iff` は任意の元入力と任意の `Pilot648` について旧チェッカーの受理と同値。`ResultWritten651` の正常側も旧関係をそのまま使う。静的故障を除いた原本の対照で、解決済みの結果・trace・配線全体の同一性を確認した。

`CleanSourceWritten651` の docstring は実際の連言と一致する。第1項 `StaticScopeWritten p` は `p.staticBlocks` を読み、許可された非公開の子 impl を含む。第2項の `SourceWritten645` は可視ブロックの `p.emit` を読む。C650 の旧 docstring は固定時のまま保存されている。[C651 の宣言](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.lean#L20-L30)

## 4. 原本と改変

C650 監査の `entry.yu`、`winner.yu`、`spare.yu` として読んだ `1-my-extra.yu` の全バイトを `auditFiles651` と照合した。原本の指定は `entry.yu` の ordinal 21、窓は `[1145,1202)`。元の余分な method は `spare.yu` の `[131,136)` の `wrong` で、role・impl・署名・method の四つの名窓を原本バイトに照らした。[C650 の原本](../supervisor-audit-2026-12-05-c650/fixtures/entry.yu)

Lean では、公開版の原本の静的関係、出現、故障の検証から `input_only_iff651` の順方向を適用した。逆方向では、具体的な元 packet の受理から固定定理の第2節で `ResultWritten651` を得た。呼び出しを欠くときは、故障があるなら固定命題の iff の両辺が偽になることも別に示した。個々の改変ファイルでの両実行入口の結果はランタイムで確認した。[Lean 適用](probes/Directions.lean) · [バイト列と実行の対照](probes/Runtime.lean) · [構文対照](probes/Parser.rs)

| 元入力に対する差分 | C651 実行・元 packet の提出 |
| --- | --- |
| 原本、ordinal 21 | 元の非空診断を返し、受理。 |
| [末尾を `my answer = true` に変更](fixtures/no-call.yu) | 出力なし、拒否。C650 では同じ packet が受理される。 |
| バイト列維持、ordinal 20 または 22 | 両方とも出力なし、拒否。 |
| バイト列維持、読み込み済み `winner.yu` の ordinal 21 | 出力なし、拒否。 |
| [末尾を行コメントに変更](fixtures/line-comment.yu) | 出力なし、拒否。 |
| [前行で開いたブロックコメント](fixtures/open-block-comment.yu) | 元の診断を返し、受理。 |
| [前方の UTF-8 文字列に `雪` を追加](fixtures/utf8-prefix.yu) | `[1148,1205)` に移った元の呼び出しを読み、元の診断を返し、受理。 |
| [呼び出す名を `auditImpossible` に変更](fixtures/unselectable.yu) | 静的故障を除いた束では選出不能。故障を持つ束では同じ診断を返し、受理。 |

旧 C650 の固定命題には呼び出し出現の義務がない。呼び出しなしの旧受理はその義務の追加が必要だったことを示す。C651 でも書かれた診断関係の `d ∈ ds ↔ …` 自体はリストの重複や順序を定めない。原本の同じ故障を二回並べた packet は `ResultWritten651` を満たすが、実行チェックの等値条件で拒否される。README の順序・多重度に関する記載は、この実行チェックを伴う主張の範囲で読む。[重複の Lean 対照](probes/Directions.lean) · [原本 fixture](../supervisor-audit-2026-12-05-c650/fixtures/entry.yu)

## 5. 未読込ファイル

`replace_unloaded_occurrence_equal651` は既存パスの payload 置換について、元の読込、pack、roster の証拠の下で実行結果全体の等値を示す。対象パスは entry と直下の読込対象外である。診断を持つ束と正常に解決する束に同じ未読込ファイルを付け、その既存パスのバイトだけを `ff fe c0 0a` に置換した。どちらも置換前後の出力は同じで、診断側では元 packet の提出も受理された。[等式](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Inert651.lean#L6-L23) · [置換対照](probes/Runtime.lean)

## 6. 再検証

Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）、`-j 1 --trust=0 -DwarningAsError=true`。公開 `replay.sh` は検証済み C650 オブジェクトを使い、C651 の Yulang 4、Audit 7 モジュールを新規出力に再構築した。15 宣言の公理は `propext`・`Classical.choice`・`Quot.sound` のみ。新規 Lean モジュールと公開実行プローブに `sorry`・`admit`・`native_decide` はない。公開対照 15、C650 独立対照 54、旧実行 87・互換 19・原本束 84 が通った。独立の Lean 検査では 6 件の公理出力が同じ三公理に収まり、実行対照 17 と `yu-syntax` の末尾構文対照 8 も通った。構文対照は公開ソース版と統合版の両方で同じ判定だった。構造回復の内部 ordinal には版による差がある。

C650 の既存 `freeze.py`、`check-audit-originals.py`、`strict.py` を再実行。依存 4,728 モジュールのうち 4,718 のキャッシュを C649 の manifest と照合し、10 モジュールを再構築した。公理監査は公開証明 24、原本 9 宣言で合格。独立の `Directions.lean` は四宣言の公理監査と型付き適用を再確認した。旧実行・互換・原本束の出力は前回の独立ビルドのログとバイト単位で一致した。C650 監査で回した C649 の固定検査と厳格ビルドも再実行し、4,717 モジュールのキャッシュを照合して 32 モジュールを再構築した。C649 の公開対照と独立リプレイは合格し、独立の方向検査と 61 件の実行対照のログが前回と一致した。[C650 の検査手順](../supervisor-audit-2026-12-05-c650/README.md#L61-L89)

C651 の周報にある、原本束全体を一度にカーネルで計算する試行は、協力者が時間とメモリの増加で停止している。この監査では再開せず、公開版の分割証明を厳格に再検証した。全 Lake、全 Rust テスト、Yulang2 実機は対象外とした。

### 再実行手順

統合側から実行する。`dot` は公開ソースの detached worktree、`verified_c650` は C650 の厳格検査で得た `objects` ディレクトリ、`scratch` は新規の出力先。

```bash
audit="$PWD/notes/design/supervisor-audit-2026-12-06-c651"
prior="$PWD/notes/design/supervisor-audit-2026-12-05-c650"
lean="$(elan run leanprover/lean4:v4.35.0 lean --print-prefix)/bin/lean"
python3 "$audit/probes/freeze.py" "$dot"
bash "$dot/notes/design/i136-c651/replay.sh" "$dot" "$lean" "$verified_c650" "$prior" "$scratch/c651"
export LEAN_PATH="$scratch/c651/objects"
flags=(--root="$audit/probes" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" "$audit/probes/Directions.lean"
"$lean" "${flags[@]}" --run "$audit/probes/Runtime.lean" "$prior/fixtures" "$audit/fixtures"
```

構文用プローブは一時 Cargo package の `[[bin]].path` に `$audit/probes/Parser.rs`、依存 `yu-syntax.path` に `$dot/crates/yu-syntax` を指定し、edition 2024 で `cargo run --manifest-path "$scratch/parser/Cargo.toml" -- "$prior/fixtures" "$audit/fixtures"` を実行する。統合版を使うときは、依存パスを統合 checkout の `crates/yu-syntax` に替える。

## 7. 延期と範囲

- 公開 README は子 module の role と可視性の語を付けない子 impl を延期に置いている。ただし、公開 revision の README の spec 相対リンクは §6.2 の候補可視性を指し、読み込んだ全 impl の検査という統合側の L73–L75 には届かない。C650 監査の相対リンク先は公開 revision に存在しない。周報の C650 監査リンクは統合側の固定 revision を指している。[公開 README の該当箇所](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/notes/design/i136-c651/README.md#L25-L33) · [意図された仕様](../../../spec/06-roles.md#L71-L75) · [意図された C650 監査](../supervisor-audit-2026-12-05-c650/README.md#L91-L97)
- 継承した packer の子 module は直接の `mod name;` と `name.yu` に限られ、代替の `name/mod.yu` が存在すると範囲外になる。明示 `use child::name` と選択された単一タグの public enum、明示可視性の impl に制限する。一般の子束縛や `with:` 内の impl は対象外。LF と空行の構成、末尾二行とその ordinal、名前衝突の制限も継承する。[loader](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Loader648.lean#L43-L81) · [packer](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Pilot648.lean#L93-L143)
- 新しい診断条件も、元ファイルの字句状態を読まない行認識、限られた receiver・引数の reader、正準の空白と括弧に限られる。そこから実際の構文との誤受理と取りこぼしが生じる。診断側の出現判定は選出や配線の成功を要求せず、選出不能の対照でも診断を保持する。I-136 の「実際に書かれている」という条件との残差は §3 の二つの誤受理で再現できる。[コメント内の呼び出し](fixtures/open-block-comment.yu) · [不正引数](fixtures/reserved-argument.yu) · [空白差](fixtures/extra-space.yu)
