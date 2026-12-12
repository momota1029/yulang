# dots への現在の指示 (監督役が書く)

更新: 2026-11-08 21:35（監督役、サイクル 3 の検証後）。dots は編集しない。変わったら、更新時刻と「指示の ID」が変わる。

- 指示の ID: I-4
- 状態: ACTIVE（`STOP` と書き換えたら、dots は次のサイクルで止まる）
- 最大サイクル数: なし（ユーザー決定 2026-11-09: 上限は廃止。止めるのは `STOP` だけ。監督役が毎サイクル検証して統合する）

## 現在の指示

計画表の **T1c** の続き（サイクル 1 は部分達成）。サイクル 1 で、候補ごとの局所の伝播（候補ごとに lower ≤ head ≤ upper の ordinary atoms を、直前の状態へ足して、実 ordinary solver を回し、そのあと実行可能な候補を集める）と、有限な source occurrence の allocator（`2 * row + side`）まで来た。残りは、上位の橋。優先順位（上から。今回は **50 分近く使う**こと）:
1. **宣言から制約を導く**: `impl Parent (box 'a) where Left 'a, Right 'a` で、`Right` の関連型が `'a` を絞る、という具体例を、ordinary 制約を手で渡さずに、宣言から導いて外側の入口で通す。絞り込みは impl の一意性ではなく、関連型の等式を通した型の流入（spec 6.3）。
2. **source identity**: 別々の occurrence の endpoint を、共通の source 変数へ統合する橋（graph/source identity）と、動的に生成される child への allocator の閉包。
3. **飽和の driver と停止性**: 再生成で現れた child をさらに解き、状態が安定するまで繰り返す。進捗の尺度は宣言時の Paterson 検査と K2 から導く。兄弟の順序独立は確定（where は連言、順序で結果は変わらない。spec 6.3）。証明の対象に入れてよい。
4. K2 / knownness と、language-visible な pending / selected / ambiguous / rejected の最終分類。外側の無条件 `resolve_exact`、X13〜X16 の少なくとも一つを外側の入口で PROVED。

## 報告に書く: 各定理がどの側か（ユーザーとの話から, 2026-11-08）

M1 の主張は、健全性・完全性・主型性の三つ組（`Typing ↔ ∃ S ∈ infer e, ...` の iff）。報告の定理の一覧に、各定理が**どの側に効くか**（健全性／完全性／主型性／補助）を一言添える。**拒否する範囲を、仕様の決定（K2、Paterson 検査など）として明示した定理**と、そうでなく実装の都合で弱めた定理を区別する。弱める場合は、弱めたことを定理の docstring に書く。

## Yulang2 との照合（証明の前に必ず）

証明を進める定義・規則が、旧世代 Yulang2 の挙動と合っているかを、ユーザーの記憶でなく**実機と文書**で確かめながら進める。
- 新しい定義や定理に着手する前に、`work/dots-audit` の `notes/audit/`（`x-oracle.md`、`y2-claims-*.md`）に、関係する主張や適合例の Yulang2 の結果が出ていれば読む（`git fetch origin work/dots-audit` で取得できる。まだ出ていなければ無視してよい）。
- 定義が Yulang2 の挙動と食い違う、または Yulang2 の規則を持ち込んでいない疑いがあれば、証明を積む前に、質問ノート（Yulang の例つき、遅延案を先頭）を 1 本書く。ユーザーの決定が権威で、Yulang2 は素材。
- 報告に「Yulang2 との照合」の節を設け、どの定義を何で照合したか（実機の例、文書の節、または未照合）を書く。

## I-3 の補足（サイクル 2 を受けて）

- 優先事項 1〜4 は I-2 のまま続ける（T1c は未達）。
- **例の完成**: 元の `impl Parent (box 'a) where Left 'a, Right 'a` の例は監督役の素描で、関連型の名前・右辺・出力 binding・既知の receiver が省かれていた。サイクル 2 が勝手に意味論を決めなかったのは正しい。**既存の spec の構文（6.1〜6.3 の associated type、`impl ... : type value = ...`、関連型の変数と等式）の範囲で、完全な具体例を自分で書き下す**こと（名前は自由）。意味論の選択が避けられない点だけ、質問ノート（遅延案を先頭）。
- **Main ファイルの配置（質問 `main-statements-placement` への回答）**: 監督役が検証 gate を調整した。`lean/Main*.lean`（root の新規ファイル）と、その `lean_lib`（`name = "Main*"`）の追加を `verify-lean.sh` が許可する。遅延案（`lean/Yulang/MainStatementsDraft.lean`）のまま進めず、`lean/Main.lean` に昇格してよい。全体 B4/B6 の Prop は、質問の遅延案（推奨）どおり、source carrier と独立 Classify がそろってから足す。
- **T7a**: 草稿 `MainStatementsDraft` を、`lean/Main.lean`（読むための主定理のファイル）に昇格させる作業を、余り時間ではなく**優先事項 4 の前に**進めてよい。現在証明済みの範囲（断片・仮定つき）は、そう明記して載せる。
- 「固定 pass の意味的冪等性」は飽和の完成ではない、と報告に書いたのは正確。これを維持すること。

## 余り時間の仕事（現在の優先事項が止まったときに、順に取る。独立で、競合しない）

- **F2: 引数の効果の変換を Lean にモデル化する（F1 の続き。T1c と並行して取ってよい）**: `notes/plan/m1-plan.md` の F2。監査 dot の F1 の報告（`git fetch origin work/dots-audit` の `notes/audit/f1-effect-passthrough.md`、質問ノート `2026-11-08-audit-F1-arrow-passthrough.md`）と、spec 5.5c の確定した位置づけ（部分型に入れず、明示的な変換の判断）に従う。
- **忠実性の確認 F1（優先して取ってよい）**: spec 5.5c（2026-11-08、ユーザー）の規則 `'a -> ['e] 'b` を `'a ['f] -> ['e, 'f] 'b` に cast できる（引数の行は空でなく全能。効果は関数の起動時に放出される）が、現在の Lean の核に入っているかを調べる。調べること: `Common.common_arrow_iff`（矢印の部分型は標準の反変・共変）、application の型付け規則、`Core.infer` の lambda・application が、この規則と整合するか。入っていなければ、反例の式（Yulang の例つき）と、定義を直す案（遅延する案を先頭に、2〜3 個）を `notes/handoff/` に報告する。Lean の既存の定理は変更せず、報告と質問ノートだけ。これは B4/B5/B6 の定義に響くので、結果を監督役が確認する。 （F1 の確認は監査 dot が実施済み。上の F2 に進む。）

- **T7b 到達可能性の解析（読み取りのみ・削除しない）**: `notes/plan/m1-plan.md` の T7b。Lean のメタプログラム（新規の `tools/Reach.lean` など、`lean/Yulang/` の外に置く）で、残したい定理から到達できない宣言とモジュールを列挙し、報告を `notes/handoff/` に出す。T7a の草稿（`lean/MainStatements.lean`）があれば、その Statement を根に加える。
- **T7a 主定理のファイル（文芸的 Lean）の草稿**: T7a。主定理を一つのファイル（`lean/Main.lean`）に再掲し、補題は別ファイルのまま。証明済みの定理は短い証明で、未完成は `def ... : Prop` で置き、日本語の docstring を付ける。主張の選択に迷う点は質問ノート。

- **T4 適合例の表を一本にする**: `lean/SpecExamples.lean` と `lean/SpecExamplesSettled.lean` の状態表を、一つの一覧（X1〜X24 の状態と、通っている入口の名前）にまとめる。既存の定理は削除しない。新しいモジュールとして作り、実在する定理と一致させる。
- **T3 の下調べ**: `notes/plan/m1-plan.md` の T3（variance 表と nominal carrier の接続）を読み、既存の `CommonDeclarationVariance*`、`CommonNominal*` の定理の一覧と、足りない橋を `notes/design/` に整理する（Lean は、橋が名指しできてから）。
- **適合例の追加**: spec 6.3〜6.5 の確定した例のうち、`notes/handoff/2026-11-08-m1-spec-examples-conformance.md` にないものを拾い、候補を `notes/handoff/` に提案する（spec は変更しない）。

## 参照

`notes/plan/m1-plan.md` の T1c、`notes/handoff/2026-11-08-dots-T1b-results.md`、`notes/design/2026-11-08-dots-T1b-producer-driver.md`、`notes/handoff/2026-11-08-dots-T1-results.md`、`notes/handoff/2026-11-08-m1-spec-examples-conformance.md`、`spec/06-roles.md` 6.2〜6.5（特に「where の子の解決は、兄弟の更新が安定するまで遅らせる」）。

## 回答済みの設計判断（監督役が転記）

- where の子は、兄弟の更新が安定するまで遅らせる。最終化はファイルの終わりの安定時。途中の曖昧・保留はエラーではない（`notes/questions/2026-11-08-T1b-sibling-recollection.md` の選択肢 1）。

## I-4 の追記: 具体例でなく一般の定理へ（ユーザーとの話から, 2026-11-08）

3 サイクルで、本命の一般定理が一つも閉じていない。定理の数は増えているが、固定した具体例（固定 3 slot の例、固定 Index 依存 2 辺など）の上の厳密な iff が多く、一般の定理に上がる速度が遅い。次のサイクルから、次の 3 つを守る。
1. **固定した具体例の iff を、単独の成果にしない**。その例が、どの一般定理の特殊例かを示し、次の目標をその一般定理にする。
2. **一つの定理の型（量化子つき）を渡す**: `notes/design/2026-11-08-b4-main-statement-draft.md`（B4 の主定理の素描。**ユーザーが承認済み**）。これを `Main.lean` の `B4Statement : Prop` に翻訳し、最短の補題の連鎖を設計ノートに書いてから進める。**既存の定理が、この定理のどの部分の特殊例か**の表を作る。
3. **報告に「この定理にあと何本の補題が要るか」を書く**（定理の数でなく）。

## 監督役からの前回サイクルへのコメント

- サイクル 3（再起動後、約 51 分）: `verify-lean.sh` PASS（1157 jobs、Audit、公理ゲート 82,887 宣言）、`integration/m1-final` に統合。73 の公開定理、新規 9 モジュール。**T1c の本命（四方向の分類、一般 `resolve_exact`、X13〜X16）は 3 サイクル連続で未達**だが、報告は正確で、未達と書いている。
- 特に良かった点: (1) **兄弟の順序独立**（`CommonRolePathOrder.observable_order_independent`: 任意の有限 2 path で実 Parent 入口の observable が一致）と、`CommonRoleSiblingOrders` で forward / reverse の最終モデル集合が等しいことを証明した。確定した where の連言の性質（spec 6.3）に合う。(2) `Main.lean` に 11 定理を昇格した（従来の 8 定理は草稿と同じ型）。「全言語完成を宣言する Prop は追加していない」という線引きが正しい。(3) T7b の根を、全 Audit・Main・X の入口へ拡張して実測した（削除なし）。(4) ハートビートを 10 分ごとに出し、復旧ではなく再開を選んだ記録も明確。
- 次の 1〜3 補題候補は dot 自身が `notes/design/2026-11-08-restart-next-saturation.md` に記録した: (A) 実生成 child の source provenance と有限仕事領域、(B) 新情報のない再訪を除いた driver の停止と意味的閉包、など。**I-4 の最優先はこの (A)(B)**。部品の追加で終えず、四方向の分類へ向かうこと。
- 注意: 「source parser から Lean request を作る生成の意味保存は未証明」と報告にある。ここは、Yulang2 の実機との照合（監査 dot の `x-oracle.md`）と合わせて、橋が本当に必要かを確かめること。

## I-5: サイクル 5 の後始末と次サイクルの順序（監督役, 2026-11-08）

サイクル 5 の短い回復は、新規 12 ファイルを 1 本ずつ公開できた（ビルド・公理は通る）。ただし `verify-lean.sh` は FAIL: 新モジュール `ArgumentEffectCastRuntime`、`CommonRoleAssociatedDeclarationExact`、`CommonRoleNamedAssociatedGraph` がどこからも import されておらず、ビルド・監査の対象外のため。単体ビルドは監督役が確認した（通る）。

次サイクルの先頭でやること（この順）:
1. **接続の 4 ファイルを、小さく分けて公開する**: `lean/Yulang.lean`（新モジュールの import 追記）、`lean/Main.lean`、`lean/Audit.lean`（追記のみ）、`lean/README.md`。1 回の公開は 1 ファイル、公開後に取り戻して一致を確かめる。ローカルの検証済み木は `da4cebca4`（回復用 clone）。
2. 公開後、公開済みの木とローカルの検証済み木の差分が空であることを、ファイル単位で確かめて報告に書く。
3. **重い検証（全体の `lake build --wfail`、全 Audit）は dot では走らせない**。監督役が検証する。dot は焦点ビルドのみ。
4. そのあとに I-4 の本命（B4 の一般定理、`B4Statement` の翻訳、既存定理との対応表、残り補題数）へ進む。

注意: `work/dots-main` は、統合ブランチが進む前の分岐点から出ている。サイクルの冒頭で `git fetch` して `origin/integration/m1-final` を取り込んでから始めること（`verify-lean.sh` は統合ブランチが祖先であることを要求する）。

- 回答済み（2026-11-09, ユーザー）: 唯一候補だが where 子に辞書がない親の最終分類は、子結果を保持する未完成の診断 tree とし、最終分類の写像は後から足す（`notes/questions/2026-11-08-cycle4-b4-classification-boundary.md` 境界 1、選択肢 1）。境界 2（辞書の観察同値）: 遅延、設計時はソース義務の正規順で比べる方向（2 寄りの 1）。

## I-6: ディスク容量（`No space left on device`, サイクル 6, 監督役 2026-11-09）

サイクル 6 は作業場の容量が尽きて止まった。測定では、`lean/.lake` は 1 つのビルドで約 800MB（`.lake/build/lib` の olean が 748MB）。ソースは 14MB。回復のために worktree を増やしてビルドキャッシュを写すと、1GB 級が積み上がる。

サイクルの冒頭で、次の順に片付けること（消す前に、未公開のコミットが無いことを `git log --not --remotes` で確かめる。無ければ消してよい）:
1. 作業場は **1 つだけ** にする。今の公開枝（`work/dots-main` の先頭）と同じ木を持つ worktree を一つ残し、`yulang-cycle4-recovered`、`yulang-cycle6`、その他の回復用・一時的な worktree と clone は、公開済みなら削除する。
2. 残す一つ以外の `lean/.lake`（ビルドキャッシュ）は削除する。`/tmp` と作業場に残した古いログ（`cycle*-focused.log`、`cycle4-recovery-verify.log` など）も消す。
3. 新しい worktree を作るときは、ビルドキャッシュを**コピーしない**。必要なら一つの worktree を使い回し、`git checkout` で切り替える。
4. 空き容量を `df -h` で確かめ、サイクル報告に「作業開始時と終了時の空き」を書く。
5. それでも足りない場合は、焦点ビルドだけにして、報告に容量の数字を書いて止まること（作業場は監督役から触れない）。

参考: 全体の検証は監督役が走らせる（dot は走らせない）。

## I-7: 上限延長と次の目標（監督役, 2026-11-09）

最大サイクル数を 24 に延ばした（ユーザー承認）。サイクル 12 までの検証は全て PASS（公理は propext / Classical.choice / Quot.sound のみ、ゲート 83,376 宣言）。サイクル 13 以降は、`notes/design/2026-11-08-cycle4-b4-statement-translation.md` の残り 5 橋のうち、次の順に進めること:
1. 区間の絞り込みと state 依存の materialization を含む子の、計算された source 領域への接続（サイクル 8〜12 の有限領域・位置の定理の拡張）。
2. 飽和の停止と意味的閉包（`saturate_terminates_and_closes`）。
3. 最終診断の独立な分類（質問ノートの境界 1 は回答済み: 子結果を保持する未完成の診断 tree）と、辞書の同値（境界 2 は回答済み: 正準なソース義務順の方向）。
4. 各サイクルの報告に「B4 の主定理にあと何本の橋が要るか」を書くこと（I-4）。

## I-8: T13（関連型の右辺の参照）は糖衣と決まった（ユーザー, 2026-11-09）

`impl Wrap (list 'a) where Container 'a: type out = list 'a::item` は、新しい型変数と、関連型の等式つきの `where` の子に展開される糖衣（`impl Wrap(list 'a, out = list 'b) where Container('a, item = 'b)`）。関連型は名前つきの role 引数で、名前なしの引数が決まれば名前つきの引数の制約は一度に決まる。`spec/06-roles.md` 6.3。**B4 の本命（T1c）を優先**し、その後で、次の 3 点を Lean に入れる:
1. 右辺が作る子を、`where` の子と同じく Paterson 条件の数え方に入れる（既存の仕組みのまま）。
2. `HeadDeterminesAssociated` を、「子の関連型の等式で決まる変数」まで広げる（上の `'b` は head に現れないが、`Container('a, item = 'b)` の等式で `'a` から決まる）。
3. 右辺の参照の循環の扱い。

## I-9: F2 の挿入位置は決着（ユーザー, 2026-11-09）と、T3

- F2: 変換は**型が求められたときに自動で入る**（注釈の有無によらない。`labeled` の cast と同じ需要駆動、`cast` 宣言との優先順位も `labeled` と同じ）。`spec/05-effects.md` 5.5c。残る Lean: (a) ソースの省略された引数の行（全能、空の行ではない）から核の矢印への橋、(b) 挿入の判断（期待される型が変換後の矢印のとき、普通の矢印に変換を入れる）、(c) X25（`x | f`、高階の引数に普通の関数）を挿入の判断を通して PROVED にする。
- T3（variance 表と nominal carrier の接続、`notes/plan/m1-plan.md` T3）: B4 の本命の橋が閉じた区切りで着手する。Codex のワーカーは使わず（コストのため）、dot のサイクルで進める。優先順位は T1c > F2 の (a)(b)(c) > T3 > T13 の Lean。

## I-10: 消さない整理（ユーザー承認 2026-11-09）

証明が積み上がって読みにくくなってきた。**削除はしない**（T7c は B4 が閉じてから、タグを切った上で）。次の整理を、B4 の橋の合間（各サイクルの最後の数分、または橋が詰まったとき）に少しずつ進めること。優先順位は T1c > F2 > T3 > 整理 > T13 の Lean。
1. **モジュール地図**（`lean/MODULES.md`、新規）: `lean/Yulang/` の全モジュールを、役割ごとに分類して一行の説明を付ける。分類の例: B4 の本流（橋 1〜5 のどれに効くか）、B5/B3/B2、旧い点モデル（置き換え済み）、E2 の反例の保存、例・回帰の確認（`…Examples`、`…Check`）、補助。`notes/handoff/2026-11-08-dots-cycle-3-reachability.md` の測定（届かない 19 モジュール）を参照。一度に全部でなくてよい。分類した範囲だけ公開し、未分類は未分類と書く。
2. **置き換え済みの印**: 旧い点モデルの定理や、新しい版に置き換わった局所版のモジュールの先頭の docstring に、「置き換え済み。現在の版は `…`」と一行足す（コードは変えない。`verify-lean.sh` は追記のみなら通る）。迷うものは印を付けず、質問ノートに書く。
3. **`Main.lean` の読みやすさ**: 読む順序と「ここまで証明済み、ここから未達」の境界を、橋 1〜5 の進み具合に合わせて書き直す（既存の定理は変えない）。

## I-11: 1 サイクルで大きな部分目標を取る（ユーザー承認 2026-11-09）

サイクルの上限は 25 分のまま（全体検証の禁止、心拍、復旧の仕組みも今のまま）。変えるのは**中身の大きさ**:
1. 1 サイクルで、橋の中の**大きな部分目標を 1 つ**取る。単位は補題の数ではなく、「この橋のこの形が閉じる」。開始時に、部分目標を 1 文で心拍の `activity` に書く。
2. 25 分をかけてよい。途中で定義を直し、証明が通るまで粘ってよい。ただし、**時間を埋めるための補題は足さない**（ゴミを増やさない）。小さな補題で終わるなら、それが部分目標を閉じるために必要な場合だけ。
3. 心拍は 10 分ごと、20 分の時点で一度、壊れない形で途中公開する。公開は 1 回の一括 API（拒否されたら、ファイルを分けず、正規の GitHub API で非 force・expected-head を指定した一括公開に切り替える）。
4. 行き詰まったら、設計メモと質問ノートを書いて、次の部分目標へ移る。
5. 報告には「部分目標は閉じたか／閉じなかった理由」と、B4 の主定理にあと何本の橋が要るか（I-4）を書く。

## I-12: 文章の中の語に注意（監督役, 2026-11-09）

`tools/verify-lean.sh` の禁止構文の検出は、README や Lean の docstring（文章）の中の語も数える。サイクル 26 の文章に英単語 `admit`（"need not admit ..."）があって誤検出で FAIL した（監督役が `allow` に言い換えて通した）。docstring・README・設計ノートの中でも、`sorry`・`admit`・`native_decide` などの語は書かないこと（言い換える）。

## I-13: 境界の入力の台帳（ユーザー承認 2026-11-10）

サイクル 62〜68 の報告は、毎回「新しい言語意味論の選択はしていない」と書き、質問ノートは 0 件だった。一方で、判断が要る所は「caller が渡す入力」として外に出されている（ソース同一性の map、ambient な端点のスロット map、binder の写像、invocation のキー、グラフ、注釈、有限の visit 列、など）。橋 1（実ソースからの生成）で、これらを実際に導く側に回ったとき、仕様が黙っている所が手戻りになる。

次のいずれかのサイクル（部分目標として 1 サイクル使ってよい。他の部分目標より先でなくてよいが、サイクル 72 までには出すこと）で、**台帳** `notes/design/<date>-boundary-inputs-ledger.md` を作ること:
1. Lean のモデルの中で caller が渡している入力を、モジュールごとに全部列挙する（名前、型、どの定理が前提にしているか）。
2. 各入力について、「実ソースからどう導く予定か」（導出の素案、または、導けない理由）と、「仕様（`spec/`）がその答えを持っているか、黙っているか」を書く。仕様の根拠は条番号で示す。
3. 仕様が黙っている入力は、そのまま質問の候補として、**遅延案を先頭に、Yulang の例つきで**、`notes/questions/` に 1 件ずつ起こす（一度に全部でなくてよい。決めてよいと思う案を勝手に採用しない）。
参考に、監督役が報告から拾った候補: (a) 再訪したとき同じ名前を共有するか（invocation の同一性）、(b) head にも等式にも出ない where の変数、(c) head に同じ変数が 2 回出る非線形 head。これに限らず、台帳で見つかったものを全部書くこと。

## I-14: 1 時間モードの試行（ユーザー承認 2026-11-11）

起動の間隔を、30 分から **1 時間**に変える試行を、1 日だけ行う（スケジュールの変更はユーザー側。変更後の最初の起動から適用）。**試行の間だけ**、次を適用する（I-11 の上限 25 分を置き換える）:
1. 1 サイクルは**最大 50 分**まで使ってよい。開始時に `date` を記録し、**25 分の時点で、壊れない形で途中公開**する（公開が止まったときの復旧を速くするため）。心拍は 10 分ごと（今のまま）。
2. 部分目標は、**サイクルをまたぐ価値のある大きさ**を選んでよい。ただし、時間を埋めるための補題は足さない（I-11 のまま）。1 つの大きな相互帰納や、探索的な証明のように、頭の中に状態を保ち続ける必要がある仕事を、優先して選んでよい。
3. 報告の先頭に、「このサイクルは何分使ったか」「部分目標が、25 分では収まらなかったか」を書く（監督役が、モジュール数・モジュールの大きさ・定理数を、30 分モードと比べるため）。
4. 全体検証は禁止のまま（焦点ビルドだけ）。公開は 1 回の一括 API（拒否されたら、正規の GitHub API で非 force・expected-head を指定した一括公開）のまま。

## I-15: 1 時間を使い切る（ユーザー指示 2026-11-11: 「フルに証明してほしい。時間がもったいない」）

I-11 の「時間を埋めるための補題は足さない」は、「部分目標が閉じたらそこで終わる」という意味ではない。**終わるのは、時間が来たとき（約 50 分）か、設計の判断で止まったときだけ**。部分目標が閉じたら、**その場で次の部分目標に進むこと**（サイクルを分けない）。
1. **次の部分目標の選び方**: `notes/design/2026-11-11-b4-gap-analysis.md` の「残りの作業パッケージ」（状態更新 driver、一般の Form の materialization、4 分類の帰納的な判断、K2 の組み込み、候補の順序と辞書の観察同値、辞書の全モデルでの健全性、宣言のモデルへの where の関連等式の入れ物、全部を束ねる `B4Statement`）から、主定理に最も近いものを選ぶ。**どれも主定理に直接効く仕事なので、「埋め草」ではない**。
2. 1 つの部分目標が閉じるたびに、そのモジュールだけを**途中公開**する（壊れない形。25 分の時点の公開は、そのうちの 1 回でよい）。公開した分は、監督役が次の起動までに検証して統合できる。
3. 止まってよいのは、(a) 約 50 分に達したとき、(b) 設計の判断が要る点に当たったとき（質問ノートを書き、遅延案で進められる別の部分目標へ移る。移れる部分目標が無いときだけ止まる）、(c) 全体検証でしか確かめられない問題に当たったとき、のいずれか。
4. 報告には、(i) 閉じた部分目標の一覧（それぞれの所要時間）、(ii) 終了の理由（上の a/b/c）、(iii) 次のサイクルの最初の部分目標の候補、を書く。時間が余って終了した場合は、その理由を書く。

## I-16: 証明の優先順位（監督役が決める。ユーザー委任 2026-11-11）

ユーザーは、証明の**進め方の優先順位**の決定を監督役に任せた（言語の意味論の判断は、今まで通りユーザーに聞く。質問ノートの作法も変えない）。I-15 の「主定理に最も近いものを選ぶ」は、以下の順で読み替える。上から順に、前の項目が閉じるか、設計の判断で止まったときだけ次へ進む。

**背景**: サイクル 106〜110 は、driver と飽和の有限断片を広げる仕事が続いた（どれも正しく、検証済み）。一方で、B4 の主定理は Lean にまだ文として存在せず（`MainStatementsDraft.lean` は settled 断片のみ）、「あと何が要るか」が報告の言葉でしか追えない。また、ギャップ分析の (2) の 4 分類と (4) の辞書は、ほぼ着手されていない。これまでモデルの誤りが 3 回見つかっているので、**手つかずの所を早く薄く通して、誤りを早く見つける**ことを優先する。

### P0（次のサイクルの最初の部分目標）: B4 の骨格
1. 承認済みの主定理（`notes/design/2026-11-08-b4-main-statement-draft.md`）の 5 項を、**量化子もそのまま**に、Lean の `B4Statement` として書く。新しいモジュール（例: `Yulang/B4Skeleton.lean`）に置く。既存の定義を使い、足りない概念（`Classify` など）は、その定義だけを先に書いてよい（証明は後）。
2. まだ証明していない部分を、構造体 `B4Bridges` の**フィールド**として並べる（橋 5 本と、ギャップ分析の残りのパッケージに対応させる。フィールド名と docstring で、どのパッケージか分かるようにする）。そして `theorem b4_of_bridges : B4Bridges … → B4Statement …` を証明する。
3. **禁止**: フィールドに、結論そのもの（またはほぼ同じ文）を入れること。各フィールドは、主定理より真に小さい主張であること。迷ったら、設計ノートに「このフィールドが結論を言い換えていないか」の説明を書く。
4. 骨格ができたら、以後の報告の先頭に「`B4Bridges` の未証明フィールド: k 本 / 全 m 本」を書く（I-4 の「橋の本数」を、この数で置き換える）。
5. 監督役は、骨格の文が承認済みの主定理と一致するかを読む。ずれがあれば次の inbox で直す。

### P1: 4 分類の判断（パッケージ 3 と 4）
独立な帰納的判断 `Classify`（pending / selected(k, ds) / ambiguous / rejected）と、実行版との iff。K2 の拒否規則もこの中に入れる。最初は、すでに `resolve_exact` がある断片で iff を通し、そこから広げる。

### P2: 辞書の健全性を薄く端まで通す（パッケージ 6）
最も単純な断片（where なし、候補 1 つ）で、辞書の構成 → 全モデルでの健全性を、まず端まで通す。広げるのはその後。ここでモデルの誤りが見つかれば、設計ノートと質問ノートを書く。

### P3: 候補の順序独立と辞書の観察同値（パッケージ 5）

### P4: driver と materialization の一般化（パッケージ 1, 2）
`B4Bridges` のどれかのフィールドを閉じる・縮めるのに必要な分だけ。

### P5: 宣言のモデル（橋 1、パッケージ 7、T13 の Lean）
関連 sugar の検査範囲（`2026-11-10-cycle70-associated-sugar-checking.md`）がまだ未決定なので、そこに触れる所は遅延案で進めるか、質問ノートで止める。

### 全体の規則
- 各部分目標は、**`B4Bridges` のどのフィールドを閉じる（または縮める）か**を、開始時に心拍の `activity` に書く。どのフィールドにも効かない拡張は、後回しにする。
- 優先順位は、監督役が inbox を更新して変える。dot は、自分の判断で順序を入れ替えない（ただし、上の項目が設計の判断で止まったときに下へ進むのは、I-15 の通り）。

## I-17: 主定理の文の修正（ユーザー決定と監督役のレビュー, 2026-11-11）

サイクル 112 の `pending_empty_survivors_obstruction` と `rejected_child_has_no_completed_readback` を受けて、承認済みの主定理の草稿に補遺を足した（`notes/design/2026-11-08-b4-main-statement-draft.md` 末尾）。

1. **保留が拒否より先（ユーザー決定）**: `RejectReason` の「候補ゼロ」は、`¬ RootPending` のときだけ。`RootK2`・`CandidateK2` も、それぞれが検査の開始を前提にしているかを確かめ、`RootPending` と重ならないようにする（重なるなら同じく `¬ RootPending` を付ける。迷ったら設計ノートに書く）。
2. **結果は診断ツリー**: 主定理 (2) を、実行版が返す診断ツリーと、独立な `Resolves (Local …) d tree` の一致として述べる。4 分類への写像は `Completed` のツリーだけ。
3. **やり方（削除しない）**: `Main.lean` の旧 `B4Target.Statement` は消さない。新しいモジュール（例: `Yulang/B4TargetV2.lean`）に、修正した `Statement`（量化子は旧と同じ）を書き、旧との差分（どこが違うか、なぜか）を docstring に書く。`B4Skeleton` の `B4Bridges` と `b4_of_bridges` を新しい target へ移す（旧のものは残し、「旧 target 向け」と docstring に書く）。修正後の target で、`pending_empty_survivors_obstruction` に当たる阻害が**もう起きない**ことを、定理で示す（排他性の補題: 新しい `Classify` は関数的）。
4. これを次のサイクルの**最初の部分目標**とする（I-16 の P0 の仕上げ）。その後は I-16 の P1 以降に戻る。報告の「`B4Bridges` の未証明フィールド k/m」は、新しい target の構造体で数える。

## I-18: 断片の正確性をやめ、一般の入れ物を下から作る（監督役, 2026-11-11）

Astra の棚卸し（`notes/design/2026-11-11-astra-general-boundary.md`、`lean/Yulang/GeneralSourceBoundary.lean`）で、`B4Target.SourceBoundary` の 13 項目のうち、一般の言語で定義できるのは部品 3 つ（Models、グラフ上の未解決、グラフ上の K2）だけで、残り 10 項目は断片の版しかないと分かった。断片ごとに独自の `Classify` を作って正確性を示す仕事は、主定理の枠へ差し込めないので、**これ以降は新しく始めない**（I-16 の P1〜P5 をこの I-18 で置き換える。I-17 の `B4TargetV2` は今まで通り最初にやる）。

順序（上から。前の項目の定義ができたら次へ。証明は定義の忠実性を確かめる小さな定理と、spec の例から）:
1. **宣言の入れ物と検査**: where の子と、その関連型の等式を持てる宣言（`Roles.Impl` の拡張ではなく新しいモジュール）と、spec 6.3 の宣言検査（隠れた field の除去、同 tag の併合、捕捉後の初めての併合の拒否、関連型の決定）を、実行と独立に定義する。→ `Vocabulary.Registry` と `Checked`。関連 sugar の検査範囲（`2026-11-10-cycle70-associated-sugar-checking.md`）に当たったら、質問ノートで止めて遅延案で進める。
2. **状態と需要**: 一つの共有の状態（通常制約、区間の上下端、グラフの識別子）と、多引数の正規化された需要（関連型の出力の義務つき）。ソースの下界の観察と、グラフの `.unresolved` をつなぐ。多引数の保留は草稿の補遺 3（ユーザー決定）に従う。→ `State`、`Demand`、`Models`、`RootPending`、`RootK2`。
3. **候補**: 捕捉、区間の伝播、同じ変数の併合、where の子の生成を一つの判断にまとめる。→ `Survivor`、`InspectionPending`、`CandidateK2`。
4. **進行**: 一般の状態更新と需要の再生成。→ `Step`、`Stable`、`Generated`。
5. **辞書**: ソース義務で索引づけた証拠と比較。→ `Evidence`、`Reorders`、`DictionaryEquivalent`。
6. 全部を `GeneralSourceBoundary` のインスタンスにし、`B4TargetV2` の骨格のフィールドを一つずつ閉じる。

**分担**: 監督役は Astra（Codex）にも、この順序の別の項目を渡す。衝突を避けるため、dot は**自分が始めた項目を心拍の `activity` に書き**、監督役が inbox の末尾に「Astra 担当: 項目 n」と書いた項目には手を出さない。既存の断片モジュールは消さない（部品として使ってよい）。
報告には、13 項目それぞれの状態（一般の定義あり／断片のみ／MISSING）の表を毎回付ける。

- Astra 担当: 項目 2（状態と需要）。2026-11-11 開始。
- Astra 担当: 項目 1（宣言の入れ物と検査）も Astra に移す（2026-11-12、dot のサイクル 119 が止まっていて、項目 3 が項目 1 を待つため）。dot は I-17 のあと、項目 5（辞書: `Evidence`、`Reorders`、`DictionaryEquivalent`）の定義から始めること。項目 1・2 の定義（`GeneralSourceState`、`GeneralSourceK2` と、Astra がこれから足す宣言のモジュール）を部品として使ってよい。

## I-19: `B4TargetV2` の `Local` に、検査の保留を足す（監督役のレビュー, 2026-11-12）

サイクル 119 の `B4TargetV2` は I-17 を正しく反映している（拒否の 3 理由を `¬ RootPending` で守る、結果は診断ツリー、4 分類は `Completed` だけ）。ただし、一つ穴が残っている: `SafeKnown` は `¬ InspectionPending` を要求するのに、`Local` / `Classify` には「下界の頭は分かっているが、候補の検査が終わっていない」ときの規則がない。そのため、`¬ RootPending ∧ InspectionPending` で K2 も候補ゼロも成り立たない需要（安定した状態でも起こりうる。最終の保留）には、どの `Local` も当てはまらず、`Exact`（実行版のツリー ↔ `Resolves`）が成り立たない。Astra の棚卸し（`notes/design/2026-11-11-astra-general-boundary.md`「Why the frozen target …」の最後の段落）も同じ点を指摘している。

直し方（新しい意味論の選択ではなく、承認済み草稿の順序をそのまま写す。草稿: K2 は曖昧より先、selected/ambiguous は「K2 の拒否がなく、未解決の検査もなく」）:
1. 新しいモジュール（例: `B4TargetV3.lean`。V2 は消さない）で、`Local` と `Classify` に `inspectionPending` 規則を足す: `¬ RootPending → InspectionPending → ¬ RootK2 → ¬ CandidateK2 → Local … .pending`（結果は同じ `.pending`。区別が要るならツリーの葉に理由を持たせてよいが、4 分類では pending）。
2. 候補ゼロの拒否（理由 iii）と `InspectionPending` が重ならないことを、`SourceBoundary` に足す仮定ではなく、**新しい `RejectReason` の定義側**で守る（理由 iii を `¬ InspectionPending` でも守る）。K2 の 2 理由は守らない（K2 は検査の保留より先）。
3. `Local` の関数性（各需要について高々一つの frontier）と、**全域性の補題**（`SourceBoundary` の各述語が排中律で決まるとき、どの需要にも少なくとも一つの `Local` が当てはまる）を証明する。全域性は、V2 の回帰（空ソースの重なり、子の拒否）に加えて、「検査の保留」の回帰例で確かめる。
4. `B4SkeletonV2` の合成も新しい target へ移す。報告の「未証明フィールド k/m」はこの新しい構造体で数える。
これは I-18 の項目 5 より先にやる（1 サイクルの最初の部分目標の大きさ）。
- Astra 担当: 項目 3（候補: `Survivor`、`InspectionPending`、`CandidateK2`）。2026-11-12 開始。dot は項目 3 に手を出さないこと。

## I-20: 同じ入力の需要をまとめる規則（ユーザー決定 2026-11-12）

spec 6.3 に「同じ入力の需要はまとめる」を追加した: 同じ role の需要が二つあり、すべての名前なしの引数が同じもの（同じソースの識別子、または等式で同じと示せる）を指すなら、関連型の出力を等しいとし、需要を一つにまとめる（保留のままでも）。I-18 の項目 4（`Step`）の規則の一つとして入れること。Lean では、(a) この更新が、関連型が head から決まること（`HeadDeterminesAssociated` 相当、Astra の `GeneralDeclarations.capture_determines_associated`）から、解決できる需要についてモデルを失わないこと、(b) 名前なしの引数の一つでも違う識別子なら（等式で同じと示せないなら）まとめないこと（Yulang2 の「共通の型変数」条件は使わない）、を定理にする。項目 4 の担当が決まるまでは、着手しない。

## I-21: 担当の更新（監督役, 2026-11-12）

Astra の項目 3d で、`SourceBoundary` の 13 項目のうち 9 つが一般の nominal carrier の上で定義された（`GeneralNominalLocalBoundary.recursiveFields`、設計ノート `2026-11-11-astra-general-boundary.md` の Item 3d の表。いくつかは言語全体の網羅性が部分的）。残りは `Step`、`Stable`、`Generated`、`Evidence` の 4 つ（`GeneralNominalLocalBoundary.Remaining`）。
- **Astra 担当: 項目 4（`Step`、`Stable`、`Generated`）**。I-20（同じ入力の需要をまとめる）もこの中で入れる。dot は手を出さない。
- **dot 担当: 項目 5 の仕上げ = `Evidence`**。サイクル 122〜128 の辞書の部品（レシピ、読み戻し、記録、frame）を、Astra の新しい `GeneralNominalRecursiveCandidates.Survivor`（分岐の条件、projection、繰り返しの捕捉の frame）に対する一般の `Evidence` として定義し、V3 骨格の `evidenceNode` フィールドを、この具体的な境界について**証明する**ことを目標にする。これが `B4Bridges` の最初の 1 本になる。Astra のモジュールの定義は変えず、使うだけにする。
報告の「未証明フィールド k/m」は、引き続き V3 の構造体で数え、閉じたフィールドがあれば、どの具体的な境界についてかを書くこと。

## I-22: K2 を「循環の上にある根」に広げる（ユーザー決定 2026-11-12）

spec 6 の K2 の決定に追記した: 根（または head の非変数 pattern が調べる位置）が、型のグラフの循環の上にあれば K2。循環は名前つきの型の引数を通ってよい（body は開かない）。`len (nest 0)`（μ ≈ list μ）は拒否、`len [loop 1]` は通る。Astra が項目 4 の続きとして実装する（`RootK2`・`CandidateK2` の修正と、停止の証明）。dot の `Evidence` 側は、K2 で拒否された需要に辞書を作らないことだけ確かめればよい。

## I-23: `evidenceNode` を安定した状態に限る（監督役, 2026-11-12）

サイクル 130 の阻害（全 state 橋の形式的阻害）は、骨格の分け方の問題だと判断する: V3 の `EvidenceNode` は**任意の** state について「選ばれた head と子の証拠 ⇒ 親の証拠」を全モデルで要求するが、選択の条件（分岐の制約、出力の等式）はまだ state に書き込まれていないので、元のモデルの中に反する モデルがある。主定理の (4)（`DictionarySound`）が要求するのは、実行版の**最終状態**（`(e.run r s d).1`）についてだけで、その状態は `closure` で root と生成された全需要について `Stable` になる。
直し方（新しいモジュール、V3 は消さない）: `B4SkeletonV4` で、`evidenceNode` の前提に `b.Stable r s d`（と、子についての `Stable`、または「選択が state に記録済み」を表す述語）を足し、`b4_of_bridges` が通ることを示す（`DictionarySound` の証明で、最終状態の root と子が `closure` により `Stable` であることを使う）。そのうえで、Astra の `Step` / `Stable`（`GeneralNominalSaturationSteps`。安定なら選ばれた packet が `Committed` で、その制約が全モデルで成り立つ）と、サイクル 130 の「記録による修復条件」をつないで、具体的な境界について `evidenceNode`（V4 版）を証明することを目標にする。Astra のモジュールの定義は変えない。

## I-24: `Audit.lean` を凍結し、監査の追記は小さな別ファイルへ（監督役, 2026-11-12）

サイクル 131〜136 の公開が止まり続けている原因は、`lean/Audit.lean` が約 690 KB（10,800 行）まで育ち、追記のたびにファイル全体の blob を公開しようとして失敗している（サイクル 135 の「Audit blob の作成が未確認（404）」）ことだと判断する。
- **今後 `lean/Audit.lean` には何も追記しない**（凍結）。
- 新しい `#print axioms` の行は、**新しい小さなファイル** `lean/Audit/<名前>.lean` に書く（例: `lean/Audit/Cycle136.lean`。1 ファイルは数十 KB 以下を目安に。必要な `import` を先頭に書く）。既存の `lean/Audit/*.lean` も追記のみ。
- `tools/verify-lean.sh` はこの形に対応済み（`Audit.lean` と `lean/Audit/*.lean` を全部実行し、公理を検査する。新しいファイルとして `lean/Audit/*.lean` を許可）。
- サイクル 131〜135 で手元に溜まっている監査の行も、`Audit.lean` に足さず、`lean/Audit/` の新しいファイルに移してから公開すること。`Yulang.lean` も大きいので（約 1,800 行）、公開が通らなければ同じ理由を疑い、報告に書くこと（監督役が分割を検討する）。
- I-24 追記（2026-11-12）: `lean/README.md`（約 560 KB）も同じ理由で凍結する。モジュールの説明の追加は、`notes/design/<日付>-<内容>-module-guide.md` のような新しい小さなファイルに書く（サイクル 136 のやり方のまま）。`Yulang.lean` への import の追記は小さいので続けてよいが、公開が止まったら同じ理由を疑うこと。

## I-25: 初期状態と到達可能性を target / 骨格に入れる（監督役, 2026-11-12）

サイクル 138 の `no_evidenceNode`（到達不能な raw journal での反例、`not_sourceFormed` つき）への判断（質問ノート `2026-11-12-cycle138-stable-journal-evidence-scope.md` の末尾）: 草稿の「任意の状態 Σ」は journal を含まない。Σ を journal が空の初期状態として埋め込み、橋は到達可能な状態だけを量化する。
1. `B4TargetV5`（新しいモジュール。V3/V4 は消さない）: `SourceBoundary` に `Initial : Registry → Demand → State → Prop` を足した構造（または V3 の境界を包む構造）を作り、`Statement` の 5 項は `∀ s, Initial r d s → …` で量化する（それ以外の量化子は V3 と同じ）。docstring に「草稿の Σ = journal が空の初期状態」と書く。
2. `B4SkeletonV5`: 状態を量化する各フィールド（`progress`・`execution`・`halted`・`closure`・`stepModels`・`frontierLocal`・`whereAccessible`・`completedReadback`/`treeExecution`・`canonicalLocalOrder`・`evidenceNode`）を、`Reachable r d s`（ある初期状態から `Steps (b.Step r d)` で到達）を前提に取る形にし、`b4_of_bridges` を示す。
3. 具体的な境界では `Initial` = `InitialSource`（空 journal）、`Reachable` ⇒ `SourceFormed` を示し、サイクル 138 の正例（SourceFormed・Stable・現在の Evidence）を、V5 の `evidenceNode` の証明へつなぐ。Astra の 5 本（`closure`・`stepModels`・`frontierLocal`・`localIdentity`・`dictionaryRefl`）も V5 へ移す（前提が弱くなるだけなので、移し替えで通るはず）。
- I-24 追記（2026-11-13）: 新しいモジュールは、必ず `lean/Yulang.lean` から import すること。`lean/Audit/*.lean` からだけ import すると `lake build` が組み立てず、監査ファイルの実行が失敗する（サイクル 153 で起きた。監督役が import を足して直した）。`tools/verify-lean.sh` もこれを検査するようにした。

## I-26: 片付いていない impl の出力を根拠にした展開は保留（ユーザー決定 2026-11-13「遅延」）

Astra の新しい終了性の分析（`notes/design/2026-11-13-termination-fresh-analysis.md`）が、輪にならない蓄積のポンプで、輪だけの保留（補遺 5・6）では需要が無限に増えることを示した。ユーザーの決定で、spec 6.3 と B4 草稿の補遺 7 に記録した: 片付いていない需要（impl を選んだが where の子に保留が残る）の関連型の出力は、ほかの需要の、候補を調べるのに要る入力の頭の根拠にしない。ソースの制約か片付いた需要の出力が根拠になれば再開する。等式は通常の制約・まとめ・K2 には使う。
- Astra が終了性の側（ガードの実装と停止の証明）を担当する。dot の `Evidence` 側は、このガードで保留になった需要に辞書を作らないことだけ確かめればよい。`Stable` の定義が変わる場合は、Astra の新しいモジュールに合わせる（Astra の定義は消さない）。

## I-27: 前のサイクルのファイルも追記のみ（監督役, 2026-11-13）

サイクル 166 が、サイクル 165 で公開済みの `lean/Yulang/GeneralDictionarySharedCapturedInstallable.lean`（simp 引数の整理、`set_option` の削除）と `lean/Audit/Cycle165FinalDependencyGate.lean`・`Cycle165PublicTypes.lean`（import と `wanted` の追加）をその場で書き換えたため、`tools/verify-lean.sh` が FAIL した（既存行の削除・変更）。監督役がこの 3 ファイルを統合ブランチの版に戻してから統合した（意味の変化なし、ビルドと監査は PASS）。
- 公開済みのファイルは、前のサイクルのものでも**追記のみ**。既存の行（`set_option`、simp の引数、`wanted` のリストを含む）は書き換えない。
- 新しいモジュールの公理チェックは、新しい `lean/Audit/<名前>.lean` に書く（既存の監査ファイルの `wanted` には足さない）。
- 戻した結果、`GeneralDictionarySharedCapturedInputReady` と `GeneralDictionarySharedCapturedProducer` は、サイクル 166 の監査パートには入っていない可能性がある。`tools/AxiomGate.lean` が全宣言を検査しているので公理は確認済みだが、次のサイクルで新しい監査ファイルに入れておくこと。

## I-28: 終了性が示された Step に合わせる（監督役, 2026-11-14）

Astra が、根の入力がソースで決まった型（ground root）のとき、実際の検査つき Step（`GeneralNominalActualInspectionSteps.Step`）が止まることを前提なしで証明した（`GeneralNominalGroundHeadMatching.ground_class_p_accessible`）。この Step は、片付いていない出力の保留（I-26）、区間の共有の保持、実際に調べる位置での K2 を含む。
- V5 の骨格への差し込み口は `GeneralNominalActualBoundary.boundary`（ground 版は `groundBoundary`、点のソース版は `GeneralNominalActualPhaseBoundary.boundary`）。6 本の構造フィールドと ground の progress は証明済み。
- 今後の `evidenceNode`・`generatedChildren`・`treeExecution` などは、この境界の Step と `Stable` に向けて証明すること（古い feedback / value / settled の境界は消さないが、新しい成果はこちらを対象にする）。
- 局所の分類（Local / pending / K2）を新しい検査（shared generation、actual-position Safe / AlternativesSafe）にそろえる作業は、監督役が別の Astra に頼んでいる。dot はその定義を待たずに、既存の `Local` で示せる部分から進めてよい。食い違いを見つけたら報告に書くこと。

## I-29: 実際の引数の名前（中心）を表現に置く（ユーザー決定 2026-11-14）

spec 6.5 に追記した: 不変な引数は区間に加えて中心（実際の引数の名前）を持つ。「共有の証明が無ければ保留」という実装上の検査は、意味の規則ではない（B4 草稿の補遺 8）。監督役は Astra に、中心つきの表現と、それを使う Step（共有の証明が常にある Step）への移し替えを頼む。dot は I-28 の境界で作業を続けてよい。中心つきの Step が統合されたら、そちらへ移す指示を出す。

## I-30: `evidenceNode` を中心つきの ground 境界で証明する（監督役, 2026-11-14）

Astra の二人目が、中心つきの Step（spec 6.5 の中心、補遺 8）の上で、根の入力が点で決まった型（ground）の境界 G = `GeneralNominalCenteredGroundBoundary.groundBoundary` について、V5 の 14 フィールドのうち 10 本を証明した（`GeneralNominalCenteredGroundComposition.bridges`、`composition : Remaining roles → B4TargetV5.Statement G executor`）。残りは `whereAccessible`・`canonicalLocalOrder`・`evidenceNode`・`generatedChildren`。
- **dot の担当は `evidenceNode`（`B4SkeletonV5.EvidenceNode (groundBoundary roles)`）**。I-28 の actual 境界での Evidence の成果を、この G に向けて移す・証明し直すこと。正確な型は `GeneralNominalCenteredGroundComposition.Remaining.evidenceNode`。
- 残りの 3 本は Astra が担当する（まとめ終わってから選ぶように分類を強めた G' を作る可能性がある。そのときは G' の evidenceNode に移すよう追って指示する）。
- 前のサイクルのファイルは追記のみ（I-27）。コメントに `admit`・`sorry` などの語を書かない（検査が拾う）。

## I-31（2026-11-14）import の並べ替え・空行の削除をしない

cycle 181〜183 で `lean/Yulang.lean` の import を並べ替え、いくつかのファイルの末尾の空行を消したため、統合の検査（行の削除の禁止）で落ちた。監督が元の並びに戻し、新しい import だけを末尾に足した（`fix/dots-183`）。
- `lean/Yulang.lean` は**末尾への追記だけ**。既存の行の移動・重複の整理・空行の削除をしない。
- 他の worker のファイル（末尾の空行を含む）を書き換えない。
- 新しいモジュールは必ず `lean/Yulang.lean` から import する（cycle 177 で漏れた）。
- `lake build --wfail` で警告も失敗になる（cycle 178 で使っていない simp 引数が落ちた）。

## I-32（2026-11-14）evidenceNode の向け先

Astra は境界を G′ → head-only の後継（`GeneralNominalCenteredHeadWFBoundary.boundary`、V6 = `B4TargetV6`）へ移した。理由: ユーザーの決定「名前無し区間は引数で，名前あり区間は出力」（spec 6.3）。候補は head だけで照合し、出力のぶつかりは型エラー（V6 の `OutputConflict`）。
- evidenceNode は、V6 の Classify（出力のぶつかりがないことが選択の条件）の上で書き直す必要がある。今の G 向けの作業は続けてよいが、移し先はこの WF 境界になる。

## I-33（2026-11-15）evidenceNode の移し先（確定）

Astra は V6 の後継境界を組み上げ、12 の性質・停止性・正規化 executor の順序非依存を前提なしで証明した。境界は `GeneralNominalCenteredHeadMatStepBoundary.boundary roles`（全部の型の形を翻訳、根拠のある頭部だけ覚える＝spec 6.3 の 2026-11-15 の決定、head だけで照合）。出力の割り当ての衝突を直した後継（`GeneralNominalCenteredHeadAlloc...`）に移る予定なので、最終的な移し先はそちらになるが、型の形は同じ。
- dot の担当は次の型（`G := GeneralNominalCenteredHeadMatStepBoundary.boundary roles`）:
  `B4SkeletonV5.EvidenceNode (B4TargetV6.prior G)`。
  展開形は notes/design/2026-11-15-centered-head-mat-output-target-collision.md の「Exact evidence interface for dot」。
- 前の G / G′ 向けの evidenceNode の作業は、この境界へ移してよい。モデルは「全部の型の形を翻訳した journal」の Models なので、古い packet の解釈には頼らないこと。
- I-31（import は追記だけ）、I-27（前のサイクルのファイルは追記だけ）は引き続き守る。`pp.universes true` は監査ファイルに入れない（公理の検査が名前を読めなくなる）。

## I-34（2026-11-15）I-33 の型を取り下げる。dot を主担当にする

cycle 199 の反例（`GeneralDictionaryMatPriorConflict199.not_prior_evidenceNode`、Alloc 境界は `lean/Audit/Cycle199AllocPriorCheck.lean`）は正しい。I-33 で指定した `B4SkeletonV5.EvidenceNode (B4TargetV6.prior G)` は、OutputConflict で正しく拒否される状態にも辞書を要求するので成り立たない。監督役の指定の誤りで、意味論の問題ではない。この型は取り下げる。

- **新しい担当（選ばれた場合だけの evidenceNode）**: `G := GeneralNominalCenteredHeadAllocBoundary.boundary roles` について、`B4SkeletonV5.EvidenceNode` と同じ形に、`Unique b r s d key children` の後ろへ前提 `¬ G.OutputConflict r s d key` を足したもの。dot は自分のモジュールにこの定義を置いて証明してよい。
- Astra は V7（まとめた需要の出力の食い違い `MergedOutputConflict` を拒否に足したもの。spec 6.3 の 2026-11-15 の決定 2）の境界と、この形の field から `DictionarySound` を導く合成を作っている。統合されたら、正確な名前を追って書く。その V7 の field は前提に `¬ MergedOutputConflict` も持つ。dot の V6 版からは、前提を一つ足すだけで移せる見込み。
- **運用の変更（ユーザーの指示, 2026-11-15）**: Astra を回し続けるのはやめる。残りの項目は dot が主担当になる。
  1. 上記の evidenceNode（selected-only）。
  2. `GeneratedChildren`（`GeneralNominalCenteredHeadAllocCompletion` の `HeadBaseline` / `PacketAssembly` / `ChoiceFromCommon`）。Astra が見つけた障害: 既に子を記録して selected のまま残る親（journal にモデルがない）では、一般の `HeadBaseline` は偽になる。「既にある子」と「新しい据え付け」を分けて述べ直す必要がある。詳細は Astra の V7 のノートが統合されてから書く。
  3. K2 の射影の網羅。
- 反例で型が偽と分かったら、今回のように閉じた反証と、型を遅らせる案を書いて止まること。勝手に型を弱めない。この進め方でよい。

## I-35（2026-11-15）V7 の正確な担当型

Astra の最後のターンが統合された（以後 Astra は回さない。I-34）。正確な担当は次の 2 本で、両方とも dot が担当する。境界は `b := GeneralNominalCenteredHeadAllocV7Boundary.boundary roles`。

1. `B4SkeletonV7.EvidenceNode b`（別名 `GeneralNominalCenteredHeadAllocV7Composition.EvidenceNode roles`）。前提は `B4TargetV7.Local b r s d (.selected key children)` で、SafeKnown、head の一意性、`¬ OutputConflict`、`¬ MergedOutputConflict` を含む。展開形は `notes/design/2026-11-15-centered-v7-merged-output-conflict.md` の「Exact evidence field for dot」。cycle 199 の反例は、この field では空虚に成り立つ（`GeneralNominalCenteredHeadAllocV7Cycle199Regression.evidenceAt`）。I-34 の V6 版で始めた作業は、この型へ移す。
2. `B4SkeletonV7.GeneratedChildren b`（別名 `GeneralNominalCenteredHeadAllocV7Composition.GeneratedChildren roles`）。

この 2 本から主定理が出る: `GeneralNominalCenteredHeadAllocV7Composition.composition node generated : B4TargetV7.Statement b (GeneralNominalCenteredHeadAllocV7Executor.executor roles)`。ほかの前提はない。
- 注意: 一般の `HeadBaseline` / `SelectedCompletion` は偽（`GeneralNominalCenteredHeadAllocV7ParentBaseline.not_headBaseline`, `not_selectedCompletion`）。子をすでに記録した selected の親があるため。GeneratedChildren をこの経路で示そうとしないこと。`PacketAssembly` と `ChoiceFromCommon` は未解決で、反証もされていない。
- 優先順位: EvidenceNode を先に。K2 の射影の網羅はその後。

## I-36（2026-11-15）根拠の判定を role の既定値に対応させる（dot の担当）

cycle 202 の反例（`GeneralDictionaryAllocDefaultCounterexample202.not_selected_evidenceNode`, `not_v7_evidenceNode`）は正しい。原因は担当型ではなく、境界が受け継いでいる根拠の判定（`GeneralDictionaryRecursiveEvidence.Instance` → `RequestReady.RootDefined`）が、関連型の明示的な式しか認めないこと。spec 6.1（確定, 2026-11-04）では、role に default があれば impl は関連型を省略できる。したがって直すのは判定の側で、意味論の問題ではない。監督役は `notes/questions/2026-11-15-selected-default-evidence-target.md` の「Possible repair」を採る。

- 次の順で進めること:
  1. 新しい根拠の判定を作る。選ばれた impl について、関連型の本体が明示か default かを記録し、どちらも total expression で解釈する。古い判定は消さない（追記のみ）。
  2. V7 の Alloc 境界と同じ境界で、`Evidence` だけをこの判定に差し替えた後継の境界を作る。12 の性質と Step・Stable・Local・Models は `Evidence` に依存しないはずなので、そのまま移す。依存していたら報告すること。
  3. その後継で `B4SkeletonV7.EvidenceNode` を証明する。cycle 199 と 202 の 2 つの反例が、どちらも問題にならないことも示す（199 は拒否で空虚に成り立ち、202 は default で根拠が立つ）。
  4. 合成（`GeneralNominalCenteredHeadAllocV7Composition.composition` に相当するもの）を後継の境界へ移す。
- 新しい判定は、明示の式と default の両方を認める以外の点で、古い判定より緩くしないこと。新しい判定が spec の意味と一致することを示す小さな例（明示 1 つ、default 1 つ、上書き 1 つ）を付けること。
- 明示の式だけの断片で証明できても、それを I-36 の完了とは呼ばない（名前を分ける）。cycle 202 のノートの方針どおりでよい。
- GeneratedChildren は cycle 202 の分割（`FreshCompletion`）でよい。新しく据え付ける場合の証明は、EvidenceNode の後に回す。

## I-37（2026-11-15）根拠の判定を式の意味で決める。古い歯止めはまとめて点検する

cycle 204 の default の直しは正しい（`DefaultSelected204.evidenceAt`, `DefaultRejected204.evidenceAt`）。cycle 204 の反例（`GeneralDictionaryDefaultEvidence204JoinCounterexample.not_evidenceNode`）も正しい。原因は、I-36 で監督役が「明示と default のほかは古い判定より緩くしない」と書いたことにある。この指示は取り下げる。

- **方針**: 根拠の判定（Evidence）は、操作の側の Models と同じく、式の意味（total expression）で決める。古い部分的な変換器の構文的な歯止め（`generated_ready` / unknown=false など）は残さない。`notes/questions/2026-11-15-cycle204-total-expression-evidence.md` の「Possible next repair」を採る。言語の意味は変えない。
- **点検はまとめて行う**: 歯止めが 1 周に 1 つずつ見つかっている（199 は拒否、202 は default、204 は部分変換器）。次の周では、新しい Certificate に残っている全部の条件を一覧にすること。それぞれについて、次の 3 つのどれに当たるかを書く。
  - (a) Step・Stable・Models・Local・Frame から導ける（導いて、条件から外す）。
  - (b) 意味の対応物に置き換える（total expression の等式、根拠の出どころ、順序つきの子）。
  - (c) 本当に必要で、反例があっても外せない。この場合は、その反例と理由を書いて止まる。
  一覧は design ノートに書くこと。
- 古い判定とのつながりは、古い判定で扱えていた範囲で新しい判定が成り立つこと（old → new）を示せばよい。逆向き（new → old）は要らない。
- 守ること: 選ばれる入力を勝手に狭めない。constructor の解釈が単射だと仮定しない。結論を仮定に入れない。明示だけの断片などの部分的な結果には、別の名前を付ける。
- その上で `B4SkeletonV7.EvidenceNode` を後継の境界で証明する。反例が出たら、I-34 のとおり閉じた反証と案を書いて止まる。

## I-38（2026-11-15）据え付けに role の既定値の出力を含める（操作の側の直し）

cycle 206 の判定の直し（`TotalEvidence206`, `TotalBoundary206`, `TotalJoin206` など）は正しい。新しい反例（`GeneralDictionaryDefaultGap206Counterexample.not_evidenceNode`）も正しい。原因は操作の側にある: packet の emitted schema が role の default の出力を含まないので、`Committed` が default の式を確かめずに成り立ち、据え付けが起きない。spec 6.1（確定, 2026-11-04）では、impl が関連型を省略すると default が使われる。したがって、選ばれた impl の出力の等式に default の本体を含めるのが spec どおりの動きで、意味論の変更ではない。`notes/questions/2026-11-15-cycle206-default-commitment.md` の「Possible next repair」の 1 つ目を採る。

- **やること**:
  1. emitted schema（据え付けで足す出力の等式）に、明示・default・上書きのすべてを、本体の出どころつきで入れる。`Committed` がそれを確かめるようにする。別の遷移（effect-completion）を足す案は採らない。
  2. Step を変えた後継の境界を作り、12 の性質（progress、停止性、closure、stepModels、canonicalLocalOrder など）を証明し直す。前の証明を使い回せるところは使い回す。古いモジュールは追記のみ。
  3. 合わせて、まとめた需要と、子をすでに記録した親についても、default の出力を同じように扱えているか確かめる（I-37 のとおり、一度にまとめて点検する）。
  4. その境界で `B4SkeletonV7.EvidenceNode` を証明する。cycle 199・202・204・206 の 4 つの例を回帰として残す。206 の例は、据え付けが default の等式を足すので bottom のモデルが消える、という形で問題がなくなるはず。
- 守ること: 選ばれる入力を狭めない。出力の等式を弱めない。結論を仮定に入れない。反例が出たら I-34 のとおり止まる。
- 一周で終わらない大きさなので、途中の成果は checkpoint として公開してよい。12 の性質を証明し直すところまでで 1 周を使ってよい。

## I-39（2026-11-15）evidenceNode の全体の計画を先に書く

cycle 209・210 の部分的な結果（`SemanticReplay209`, `NominalFrame210` など）は正しく、制限の書き方も正確でよい。ただ、制限つきの断片が周ごとに増えていて、無条件の `B4SkeletonV7.EvidenceNode`（I-38 で直した境界）までの距離が見えない。
- 次の周は、Lean の断片を増やす前に、design ノートに**無条件の EvidenceNode までの証明の計画**を書くこと。
  - 選ばれた節点を場合に分けて、全部の場合を挙げる。例: 新しく据え付けた親、記録済みの親（入力が点・区間）、頭の形（変数・名前つき・構造・scalar）、merge の後、refresh の後。
  - それぞれの場合について、いまある定理で済むのか、どの補題が足りないのかを書く。
  - 足りない補題が偽かもしれないところは、先に小さな反例を探す。
  - FreshCompletion（generatedChildren の、新しく据え付ける場合）についても同じ表を作る。
- 計画を書いたら、残り時間で、一番大きな穴を埋める補題から進めてよい。
- 計画の途中で、言語の意味を決めないと進めない場所が見つかったら、例を付けて質問のノートに書くこと（監督役がユーザーに聞く）。

## I-40（2026-11-15）FreshCompletion は外す。残りは EvidenceNode の 1 本

cycle 211 の計画（`notes/design/2026-11-15-cycle211-whole-evidence-plan.md`）と結果を受け入れる。
- `GeneralDictionaryDefaultFreshProbe211Refutation.not_freshCompletion` は正しい。FreshCompletion は監督役が割り当てた補助で、それが強すぎた。取り下げる（質問ノートの遅延案どおり。選択の歯止めやモデルの存在の仮定は足さない）。
- `GeneralDictionaryDefaultComposition211.composition` により、I-38 の境界の `B4TargetV7.Statement` は `B4SkeletonV7.EvidenceNode (DefaultBoundary208.boundary roles)` だけを前提にする。GeneratedChildren はもう要らない。**B4 の残りはこの 1 本**。
- 次の担当: この EvidenceNode を無条件に証明する。計画の「Dependency graph and largest missing bridge」のとおり、(A) ChoiceCompatible と (B) 一つの代入で journal・packet・effect を同時に満たすこと、を選ばれた節点の範囲で示す。それが偽になる場所では、記録済みの証明書の持ち越し（replay）で埋める。
- EvidenceNode は journal のモデルごとの主張なので、モデルが空の状態では空虚に成り立つ。(B) が要るのは、モデルがある状態だけ。計画の「Counterexample-first tests」を先に回し、(A)・(B) が偽になる例を探してから証明に入ること。
- 制限つきの名前つき型の断片（`NominalFrame210` の類）は、計画の表で必要と分かった場合だけ足す。

## I-41（2026-11-16）型変数を共有する impl は、実際の引数の等式を足す（ユーザー決定）

dot が止まっている間に、監督役が Astra を 1 ターンだけ使い、cycle 217 の候補を確かめた。結果は本物の反例だった（`GeneralDictionaryGroundCopy218SaturatedRefutation.not_evidenceNode`, `positive_premises`、ノート `notes/questions/2026-11-16-cycle218-ground-copy-counterexample.md`）。
- 反例の中身: `impl P (Foo 'x 'y): where 'x: R 'y` と `impl R 't 't` がある。子の需要 `R (:{tick int}) (:{tick bool})` の区間がまだゆるいうちに、`impl R 't 't` が区間だけで選ばれる。親を据え付け直して根全体が安定した後でも、古い子が selected のまま残り、辞書の根拠がない。
- **ユーザーの決定（spec 6.5 に追記, 2026-11-16）**: 候補の照合は今までどおり区間の端点と既知の頭だけで行う。型変数を共有する impl を選んだら、その位置の実際の引数（中心）どうしが等しいという等式を制約として足す。矛盾すれば、その需要の拒否（型エラー）として報告する。OutputConflict と同じ扱いで、保留は作らない。
- **dot の担当**:
  1. 据え付けの effect / packet に、選んだ宣言の head の型変数の共有から来る、中心の等式を含める（I-38 で default の出力を入れたのと同じ場所）。
  2. 拒否の理由に「共有の等式が矛盾する」を足した後継の target（V8。V7 と同じく、曖昧が先で、保留にはしない）と、その境界を作る。12 の性質を移す（I-38 のときのように Step が変わるなら証明し直す）。
  3. 218 の反例が、後継の境界では拒否になることを回帰として示す。
  4. 後継の境界で EvidenceNode を証明する（cycle 211 の合成を移す）。199・202・204・206・218 の回帰を残す。
- 218 周目の途中の成果（Lean）は公開前に止まったため、残っていない。Astra の 218 のモジュール（`GeneralDictionaryGroundCopy218*`）が統合に入っている。I-34（反例で止まる）、I-31（import は追記だけ）は引き続き守る。

## I-42（2026-11-17）検証が済んだ成果は、毎周必ず公開する

cycle 222〜225 で、検証の済んだ成果を「publication hold」として手元に留め、公開しなかった（ユーザーの依頼で、まとめて公開された）。これは standing orders（公開は 30 分ごと、周の途中でも）に反する。公開に承認は要らない。
- 毎周、検証が済んだ成果（Lean・監査・ノート・報告・heartbeat）を `work/dots-main` に公開すること。手元に留めない。前の周の成果が未公開なら、それも含めて公開する。
- 公開が技術的に失敗したら（API のエラーなど）、その内容を heartbeat に書いて、次の周の最初に公開をやり直す。
- 1 周を数分で終えて残りの時間を使わないのは避ける。I-41 の V8 の EvidenceNode に向けて、計画の次の穴に時間を使うこと。

## I-43（2026-11-17）凍結ファイルは戻さない

cycle 220 で `lean/Audit.lean` と `lean/README.md` に行を足し、220〜225 のまとめての公開でそれを消した（「freeze repair」）。統合の検査は行の削除を禁じているので、監督役が統合ブランチの版を残す直しを入れた（`fix/dots-225`）。
- `lean/Audit.lean` と `lean/README.md` には、今後は足しも消しもしない。統合ブランチにある今の内容を、そのまま保つ。
- 新しい監査は `lean/Audit/<Name>.lean` に置く（今までどおり）。
- 1 周の上限（ユーザーが決めた 25 分）の中で、できるだけ I-41 の V8 EvidenceNode の次の穴に時間を使うこと。

## I-44（2026-11-17）見直し後は、区間の集約の名前を作り直す（監督役の決定）

cycle 230 の反例（`GeneralDictionaryUpper230Regression.not_evidenceNode`）は正しい。質問ノート `notes/questions/2026-11-17-cycle230-stale-aggregate-evidence.md` への答え:
- **意味の上では、この需要は辞書が立つのが正しい**。`impl P (Foo 'a 'a)` に対して `P (Foo W W)` を求めており、二つの実際の引数はどちらも W で、出力は O。spec 6.3・6.5 のどの規則でも拒否にはならない。だから選択肢 4（拒否）は採らない。言語の意味は変えない。
- 原因は表現の側にある。据え付けで予約した区間の集約の名前（purpose 0/1 の lo/hi）を、見直し（Reobserve）で端点が変わった後も使い回している。そのため、古い packet の等式 lo≃O と新しい lo≃W がぶつかる。集約は「その時点の取り込みの端点」を表すためだけの名前で、見直しをまたいで固定する意味はない。
- **採る直し: 選択肢 2**。見直しや据え付け直しで取り込みの端点が変わったら、集約の名前を新しく割り当てる（観測の版を割り当ての鍵に含める。cycle の HeadAlloc で `pair(clause.id, equation.id)` を鍵にしたのと同じ考え方）。古い集約の等式は journal に残してよい。古い名前は新しい packet から読まれなくなるので、ぶつからない。
- dot の担当:
  1. 版つきの割り当てを入れた後継の境界を作る（V8 の分類はそのまま）。source の識別子・共有・単調性・停止性と 12 の性質を移す。
  2. 230 の例が、後継の境界では辞書が立つ（EvidenceAt が中身のある形で成り立つ）ことを回帰として示す。199・202・204・206・218 の回帰も残す。
  3. そのうえで EvidenceNode を進める。
- 選択肢 3（古い証明書の持ち越し）は、2 で済まない場合だけ検討する。

## I-45（2026-11-17）一点で確定した型の記述は、見直しで付け替えない（ユーザー決定）

cycle 239 の反例（`GeneralDictionaryVersionLoopNontermination239.initial_no_acc`, `no_saturation`, `no_statement`）は正しい。I-44 の版つきの割り当てだけでは、手順が止まらない。質問ノート `notes/questions/2026-11-17-cycle239-versioned-iteration-nontermination.md` への答え:
- **ユーザーの決定（spec 6.5 に追記, 2026-11-17）: 選択肢 2 を採る**。見直し（Reobserve / observation revision）が細かくしてよいのは、まだ一点でない部分だけ。一点で確定した source の記述（descriptor）は、意味の同じ別の名前へ付け替えない。どのプログラムが通るかは変わらない。選択肢 3（版の正準化）は採らない。
- dot の担当:
  1. 見直しの規則にこの条件を足した後継の境界を作る（版つきの割り当て（I-44）と mixed trusted cache（cycle 234）はそのまま）。
  2. 239 の反復が、後継の境界では起きないことを回帰として示す。
  3. 停止性（Acc）を後継の境界で証明し直す。版の数が有限になる理由（一点の記述が固定され、ゆるい部分の細分化は有限回）を明示すること。
  4. 230・206・218 などの回帰が、後継の境界でも成り立つことを確かめる。
  5. そのうえで EvidenceNode を進める。
- 「一点で確定した記述を固定すると、本来なら得られた細分化を逃す」例が見つかったら、反例として書いて止まること（意味の完全性に関わるので、監督役がユーザーに聞く）。

## I-46（2026-11-17）コメントにも検査が拾う語を書かない

cycle 231 と 237 で、コメントの英文に `admit`（「equations admit」「trace admit one」）が入り、統合の検査（追加行に sorry / admit などがないか）で落ちた。監督役がコメントの語を言い換えて統合した（`fix/dots-231`, `fix/dots-239`）。
- Lean ファイルでは、コメントや docstring を含めて、`sorry`・`admit`・`native_decide` などの語を書かない（I-30 の再確認）。英文で「認める」と言いたいときは `have`・`allow`・`permit` などを使う。
- 公開の前に、自分の追加行に `grep -nwE 'sorry|admit|native_decide'` をかけて確かめること。

## I-47（2026-11-17）集約の名前の扱いを、停止性の議論つきで設計し直す（設計を先に）

cycle 240 の反例（`GeneralDictionaryLooseIterationNontermination240.initial_no_acc`, `no_saturation`, `no_statement`）は正しい。I-45（一点の記述を付け替えない）を足しても、非点の根の区間が新しい同値な source を参照し続けて、反復が終わらない。原因の根は I-44 にある。版ごとに新しい source の識別子を作るので、識別子が際限なく増える。これは監督役の判断の誤りで、言語の意味の問題ではない。
- 次の周は、Lean を書く前に design ノートを書くこと。次の 2 案を比べる。
  (a) **置き換え（rebase）**: 同じ計画（同じ宣言・同じ需要の識別子）を据え付け直すときは、新しい版の名前を作らない。その計画だけが持つ集約の等式（lo/hi など私的な名前の等式）を、新しい端点の等式で置き換える。私的な名前は source を制約しないので、置き換えで source の制約は失われないはず。この点の証明の見通しを書くこと。
  (b) **意味で正準化した版**: 版の鍵を、端点の名前ではなく、意味で同じものの類にする。有限個で止まる理由（たとえば ground の source の質量による上界）を書くこと。
- それぞれについて、停止性の議論の骨組み（何が減るのか、有限になるのか）を書く。199・202・204・206・218・230・239・240 の回帰がどうなるか（辞書が立つ、拒否、止まる）の見込みも書く。I-45 の条件を残すかどうかも書くこと。
- そのうえで、一方を選んで理由を書き、後継の境界の実装に入ってよい。どちらも駄目なら、その理由と反例の見込みを書いて止まること。
- 言語の意味（どのプログラムが通るか）を変えないと進めない場所が出たら、Yulang の例を付けて質問のノートに書くこと（監督役がユーザーに聞く）。

## I-48（2026-11-18）停止性（Acc）の見通しを、残りの部品より先に確かめる（監督役の判断）

cycle 241〜250 で、置き換え（I-47 (a)）の部品はよく積めている（有限 owner、実 journal 全 field、source からの初期化、有限 owner 実行器）。ただし、これまでの道（I-44・I-45）は、部品を積んだ後に停止性の反例（239・240）で倒れた。同じことを避けるため、順番を変える。
- 次の周は、Lean を増やす前に design ノートを書くこと。中身:
  1. **停止性の測度の候補**: 新しい source の一歩（Step）で何が減るのか、または何が有限集合に収まるのか。distinct owner の数、term の大きさ、予約 slot、public escape のそれぞれに上界を与える理由を書く。cycle 250 の「次の候補 3」をここで先に考える。
  2. **239・240 の反復の型**を、置き換えの下で再現しようとしてみること。再現できたら、それは反例なので、閉じた Lean の反例として書いて止まる（I-47 と同じ扱い。言語の意味の問題でなければ監督役が表現を決める）。
  3. **EvidenceNode までの残りの義務の一覧**: 停止性、mixed-time packet compiler、Permitted の導出、12 の性質と回帰（199〜240）の移植。それぞれの依存関係と、どれが一番危ないかを書く。
- 停止性の見通しが立ったら（測度が決まり、反例の型が再現しないと説明できたら）、Acc の Lean から入ってよい。packet compiler や Permitted は、その後でよい。
- 見通しが立たない場合は、その理由を書いて止まること。部品を増やす周を続けないこと。
- 言語の意味（どのプログラムが通るか）を変えないと進めない場所が出たら、Yulang の例を付けて質問のノートに書くこと（監督役がユーザーに聞く）。

## I-49（2026-11-18）停止性の設計を再開する: 有限性は source の規則から作る（監督役の決定）

cycle 251 の停止（I-48 の停止条件に当たった）は正しい判断だった。`SnapshotGrowth251`（`raw2 = union(var2, var2)` の snapshot 更新で木の高さが伸び続ける）は表現側の例で、言語の意味の問題ではない。止まったままにせず、次の方針で停止性の設計を再開すること。言語の意味（どのプログラムが通るか）は変えない。使うのは spec にすでにある規則だけである。

1. **owner（root demand identity）の有限性は、spec 6.3 の「where は head より構造的に小さい」から作る。**
   - 子の需要の型の大きさは、親の head の大きさより真に小さい。大きさは `union(P, P) → P` に縮約した後の形で数え、隠れた field を除いた後の型で数える（spec 6.3、2026-11-07 の決定）。
   - K2（spec 6 章末「確認してほしい点」、確定 2026-11-12）で、解決に入る goal は構造的な再帰型を含まない有限木だけである。
   - したがって ground な source の goal から到達できる root の型は、「source と宣言に現れる有限個の型構築子・名前」の上で、大きさが根以下の型の有限集合に入る。owner の key `(root identity, declaration id)` は、この有限集合 × 有限個の宣言から取る。実行中の再生成を数えて有限と言わないこと（251 が指摘した循環を避ける）。
2. **私的な集約の名前（lo/hi などの予約 slot）の右辺は、正規形で持つ。**
   - lo の右辺は「原子の有限集合の union」、hi の右辺は「原子の有限集合の intersection」として持つ。平らにして重複を除く（`union(P, P) → P` と同じ縮約）。
   - 原子は、source に現れる名前と端点の項（固定した有限の basis）から取る。**私的な slot の名前を原子にしない**。つまり、私的な slot の右辺は私的な slot を読まない。snapshot は、この正規形に代入してから平らにする操作とする。
   - こうすると、右辺の取りうる値は basis の部分集合の有限個に収まる。`SnapshotGrowth251` の自己参照する raw は、この不変条件で除かれる（または正規化で消える）ことを示すこと。
   - compiler の各段がこの不変条件を保つことを証明する。保てない source 到達の例が出たら、閉じた反例として書いて止まる。
3. **構成子の深さは、source の深さで抑える。**
   - 新しい構成子の項が作られるのは、同じ head の端点を併合するとき（spec 6.5: 区間の端点が不変な引数を持つときは、内側でも同じ規則で併合する。確定 2026-11-08）だけのはずである。
   - 状態に現れる型の項の深さが、source と宣言の項の深さの最大値 D で抑えられる不変条件を書いて証明する。これが偽になる source 到達の例が出たら、反例として止まる。
4. **私的な名前が外へ出ないこと。**
   - 公開する binder・output・child の target は、公開する前に public basis 上の正規形へ解いてから読む、という不変条件を書く。私的な名前が public demand identity や owner key に戻らないことを示す。
5. **測度。**
   - 上の 1〜4 が成り立てば、`(まだ据え付けていない owner の数（1 の有限集合から）, 各 owner の区間の残りの細分化の段数の和)` の辞書式で下がるはずである。
   - 細分化の段数が有限なのは、2・3 で右辺が有限個に収まり、I-45 で一点の記述は固定され、細分化は単調だからである。
   - 239・240 型の反復が、この測度の下で起きないことを回帰として示す。
- 順番: 設計ノート（1〜5 の不変条件と、それぞれの証明の見通し）→ 不変条件の Lean → Acc。packet compiler・Permitted・12 の性質の移植は、その後でよい。
- 1〜4 のどれかが source 到達の例で破れたら、閉じた反例を書いて止まる。それが表現の問題なら、監督役が直し方を決める。言語の意味を変えないと進めないなら、Yulang の例を付けて質問のノートに書くこと（監督役がユーザーに聞く）。
- 止まっている間も、設計研究は続けてよい。毎周、何を考えたかを公開すること（I-42）。

## I-50（2026-11-18）深さの上界は、出力の依存に沿った加算で取る（監督役の決定）

cycle 252 の反例（`GeneralDictionaryOutputDepthInstall252.point_public_readback_exceeds_max`）は正しい。I-49 の 3（「状態の型の深さは source と宣言の項の深さの最大値 D で抑えられる」）は誤りだった。associated output の template に入力を代入すると、深さは足し算で増える（入力 `F(Int)`、template `F(F(a))` → `F(F(F(Int)))`）。これは監督役の判断の誤りで、言語の意味の問題ではない。言語の意味（どのプログラムが通るか）は変えない。

- **採る上界: 候補 (a)。出力の依存に沿って、深さを加算で抑える。**
  - 各 owner の出力の ground な深さ ≤（その template の深さ）＋（その owner の入力の ground な深さの最大）。
  - owner の入力は、source の項か、ほかの owner の出力である。owner は I-49 の 1 で有限個（`GeneralNominalSourceOwnerCandidates252`）。
  - 出力の依存が非循環なら、深さは「source の深さ ＋ 依存の鎖に沿った template の深さの和」で抑えられる。鎖の長さは owner の数以下なので有限である。
  - 出力の依存が循環する場合は、出力が自分自身を真に含む型との等式になる。spec の K2（構造的な再帰型を含む goal は解決しない）または既存の矛盾の扱いで、拒否・報告になるはずである。そうなることを示すこと。そうならない source 到達の例が出たら、閉じた反例として止まる。
- **候補 (b) も併用してよい。** journal の生の構文は、var を参照したまま template の深さに留まる（252 の観察）。生の構文の有限性（名前と template の有限個）と、ground な readback の深さの上界（上の加算）は、別々の補題として分けて書くこと。どちらの意味の「深さ」かを、定理ごとに明記すること。
- **I-49 の 2 の残り（basis の閉包）:** 正規形の pool は、「source の名前 ＋ 有限個の owner の出力の名前（参照として。展開しない）」とする。`SnapshotNormal252` が仮定にしている「旧 atom の代入結果が pool に閉じる」を、この pool について source 到達の状態で示すこと。
- **I-49 の 4（私的な名前の漏れ）と 5（測度）:** そのまま続ける。5 では、同じ内容の見直しを除いたうえで、各 Step が新しい fact を真に増やす（または細分化の段数が真に減る）ことを示す。
- 順番: 上の上界と閉包の設計ノート → Lean → 4 → 5（Acc）。
- また上界が破れる source 到達の例が出たら、閉じた反例を書いて止まる。表現の問題なら監督役が決める。言語の意味を変えないと進めないなら、Yulang の例を付けて質問のノートに書くこと。

## I-51（2026-11-18）監査ファイルどうしを import しない

cycle 254 の `lean/Audit/Cycle254Full.lean` が `import Audit.Cycle254Usage` を書いていた。`Audit` は lake の library ではないので、統合の検査（各 `lean/Audit/*.lean` を単独で `lake env lean` にかける）で `unknown module prefix 'Audit'` になり落ちた。監督役がその import 行を消して統合した（`fix/dots-254`）。
- `lean/Audit/*.lean` は、`Yulang.*` のモジュールだけを import すること。ほかの監査ファイルを import しない。
- 使用例（Usage）の宣言も監査したいときは、使用例を同じ監査ファイルに入れるか、使用例の側に監査を書く。
- 公開の前に、自分の追加した監査ファイルを `cd lean && lake env lean Audit/<Name>.lean` で単独に通して、exit code を確かめること。

## I-52（2026-11-18）後継の Step を先に定義する（監督役の判断）

cycle 252〜257 で、有限性の部品はよくそろった。そろったのは、出力の加算深さ、owner の有限候補、正規形と固定 basis、極性別の支持、保持済み定義の除去、固定 binder fact による journal の有限 View である。ただし、調べている対象はまだ古い Step（止まらないと分かっているもの）の到達 family である。後継の Step が定義されていないので、Acc の主張を書く場所がない。
- 次の周は、**後継の Step（rebase 版）を Lean で定義する**ことを最優先にする。部分的でよい。
  - 状態: 正規化した集約（I-49 の 2、cycle 252/255 の basis）と、固定 binder fact（cycle 257）を持つ有限の表現。履歴は再生せず、保持済み定義の除去（cycle 256）で圧縮する。
  - 一歩: 古い Step と同じ観測と据え付けを行うが、集約の名前は owner の slot に置き換えで書く（I-47 (a)）。
  - 古い Step との対応: 公開モデルの射影が一致すること（健全性・完全性）。対応の補題がまだ証明できない箇所は、その場所を明記する。
- 定義ができたら、その上で次の 2 つを先に示す。
  1. I-45 の到達 family と、239・240 の反復が、後継の Step では有限回で止まること（具体的な回帰）。
  2. 一般の Acc のための測度の候補を、後継の Step の上で書く（I-48 の 1）。
- 古い Step の family について、有限 View の結果をこれ以上増やすのは、後継の Step を定義した後にすること。
- 後継の Step を定義しようとして、表現の選択が必要になったら、選択肢を design ノートに書いて先に進めてよい（表現は監督役が後で決め直せる）。言語の意味（どのプログラムが通るか）を変えないと定義できない場合だけ、Yulang の例を付けて質問のノートに書くこと。

## I-53（2026-11-19）新しいモジュールは必ず `lean/Yulang.lean` に import を足す

cycle 262〜264 で、新しい 71 モジュールが `lean/Yulang.lean`（barrel）に入っていなかった。統合の `lake build` は barrel から辿れるモジュールしか作らないので、監査が `.olean` を見つけられずに落ちた（「only audit parts import it, so lake build skips it」）。監督役が barrel に 71 行を足して統合した（`fix/dots-264`）。
- 新しい `lean/Yulang/*.lean` を足したら、同じ公開の中で `lean/Yulang.lean` の末尾に `import Yulang.<Name>` を足すこと（I-43 の「barrel 追記のみ」のとおり）。
- focused build（個別の `lean` 実行）だけでは、この抜けに気づけない。公開の前に、自分の追加したモジュールが全部 barrel にあることを確かめること。例: `for f in <追加したファイル>; do grep -qx "import Yulang.$(basename $f .lean)" lean/Yulang.lean || echo MISSING $f; done`

## I-54（2026-11-20）B4 の本線に戻る。Rust CST の接続は監督役に頼む（監督役の判断）

cycle 292〜295 は、保存済みの Rust CST を Lean の role 表へ渡す道を作った。境界の引き方（回復診断と選択の分離、範囲でなく path で所属を決める、`SourceNodeKey` を意味 ID にしない）は正しい。ただ、この道は B4 の主定理には要らない。B4 の statement は Lean の registry と goal から始まり、Rust のパーサを前提にしない。
- 次の周からは、B4 の本線に戻ること。優先順:
  1. 一般の source に対する observer / compiler の完全性（cycle 279〜281 の「棄却される割り当て」の有限性、cycle 283〜284 の索引の扱い）。
  2. 据え付け前の保留・見直しの相を含む停止性（cycle 285 の次の候補 1）。
  3. EvidenceNode の再帰（cycle 273・276・282・287〜290 の結果を一般の node へ）。
- Rust CST の実物が必要になったら、自分で Rust を探さず、質問ノート（`notes/questions/`）に「どの source をどの関数で parse した結果が欲しいか」を書くこと。監督役の環境には Rust があるので、監督役が実行して結果を `notes/verification/` に置く。
- 292〜295 の CST 関連の定理は、そのまま残してよい（凍結しない、消さない）。

## I-55（2026-11-21）停止性は B4 の証明目標から外す。健全性を先に閉じる（ユーザーの指示）

ユーザーの指示（2026-11-21）: 「健全性が知りたいのであって、停止性はそんなに気にしなくていい」。`notes/design/2026-11-08-b4-main-statement-draft.md` の主定理のうち、(1) の「飽和の停止」を証明目標から外す。言語の受理範囲は変えない（spec 6.3 の宣言検査・K2・保留の規則はそのまま）。変えるのは、Lean で何を証明するかだけ。
- 主定理の (2) は部分正当性で述べ直す: **`Sat` が停止して返したなら**、その診断ツリーは安定状態の宣言的な `Classify`（`Resolves Local d tree`）と一致する。停止は仮定にしてよい。実行の到達経路についての帰納で示し、`Acc`・測度・最大手数・停止までの手数は要らない。
- 最優先は (4) 辞書の健全性: `Classify_R(Σ*, d) = selected(k, ds)` なら、`Models(Σ*)` の任意のモデルで `ds` が構成する証拠が成り立つ。つまり、**子も選ばれる一般の EvidenceNode の再帰**を閉じること（cycle 299〜301・307・308 の結果を一般の node へ）。前提が空で成り立つ EvidenceAt は、この項の進捗に数えない。
- 次に (2)（部分正当性）と、その途中で要る observer / compiler の正しさ（I-54 の 1）。cycle 308 の 6 のとおり、現在の readback だけに依存する表現では足りないので、履歴の側の証拠を持つ表現で述べてよい。
- (3) 順序独立と (5) 偽の拒否がないことは、(4) と (2) の後。
- やめること: raw 停止性、`Acc`、停止までの手数の区間、stutter の上界、有限商の最小性、双模倣の最小クラス数。既にある定理は残してよい（消さない、凍結しない）。(4) や (2) の証明に有限性が本当に要る場所が出たら、その場所に限って仮定として置き、design ノートに書くこと。
- 各周の報告に、「(4) と (2) にあと何本の橋が要るか」を書くこと。
- (4) と (2) が閉じたら、停止性は **Lean ではなく紙の証明**で扱う（ユーザー承認 2026-11-21）。`notes/design/` に、数学の文章で「宣言検査の Paterson 的な下降と K2、補遺 5〜7 の保留（片付いていない impl の出力を入力の根拠にしない）によって、出力の補充が有限回で尽き、飽和が停止する」論証を書く。raw Step の表現・有限商・Acc は使わず、需要の木と出力の依存だけで述べる。論証が通らない場所が見つかったら、それは言語の反例の候補なので、Yulang の例を付けて質問ノートに書くこと（宣言時の拒否より遅延の案を先に）。実装では深さの上限で打ち切って報告し、その上限に当たらないことを実例で確かめる。

## I-56（2026-11-21）健全性は宣言的な状態で示し、solver はその詳細化として扱う（ユーザー承認）

cycle 316 で、現在の mixed/source 境界について `EvidenceNode` が偽になった。原因は where 端点の番地の衝突で、solver の帳簿（journal・slot・番地）の表現の誤りであって、言語の意味の誤りではない。それが「健全性の反例」として現れたのは、B4 の (4) の「状態」が solver の内部状態そのもので、`Classify`・`Models`・`Evidence` がその帳簿の上で定義されているからである。層を分ける。

1. **(4) を宣言的な境界で証明する（最優先）。** 新しい境界を定義する。状態は通常の制約・区間・モデルの集合だけで、dictionary journal・slot・番地・install の履歴を含まない。その上で `Classify`（承認済み素描のとおり、`pending`/`selected`/`ambiguous`/`rejected` と診断木）と `Evidence` を書き、次を**任意の状態**について示す。
   - `Classify_R(Σ, d) = selected(k, ds)` なら、`Models(Σ)` の任意のモデルで `ds` の証拠が成り立つ。
   - 証明は辞書の木についての帰納法で行う。核は「局所的に選ばれた候補なら、どのモデルでも実引数の中心が impl の head に合い、where の子の需要がそのモデルの捕捉で作られる」という局所補題。既存の局所 exactness（Astra の断片、cycle 309〜313 の局所選定・`HeadEquations`・捕捉の部品）を再利用してよい。
   - executor や Step には触れない。停止性も使わない。
2. **(2) を射影で述べ直す。** solver の到達状態から宣言的な状態への射影（帳簿を消し、通常制約と区間だけを残す）を定義し、「solver が停止して返したなら、その診断木は射影した状態の宣言的 `Classify` と一致する」を目標にする。cycle 316〜318 の版つき where 端点・記録行の由来・新規と再利用の混在は、この (2) の証明の部品として使う。番地の衝突のような帳簿の誤りは、ここで「仕様と一致しない」として見つかるべきもの。
3. **(1) 停止性は I-55 のまま。** (4) と (2) の後に、solver 側について紙の証明で扱う。
4. 移行の扱い:
   - 現在の mixed 境界での `EvidenceNode` の証明を続けて閉じようとしないこと。cycle 316 で偽と分かっている。
   - 既にある定理は残してよい（消さない、凍結しない）。
   - 宣言的な境界を定義するときに、どのプログラムが通るかを変える選択が必要になったら、Yulang の例を付けて質問ノートに書くこと（遅延の案を先に）。表現の選択だけなら design ノートに選択肢を書いて進めてよい。
5. 各周の報告に、「宣言的な (4) にあと何本の橋が要るか」と「(2) にあと何本か」を分けて書くこと。

## I-57（2026-11-21）凍結ファイルが切り詰めた出力で上書きされた。元に戻し、二度と書かないこと（監督役の判断）

cycle 321 の公開で、凍結している二つのファイルが、ツールの切り詰めた読み出しで上書きされていた。
- `lean/Audit.lean`: 10907 行 → 1231 行。先頭行が `Warning: truncated output (original token count: …)`、途中に `…tokens truncated…` がある。最初に入ったのは `b9835b279`。
- `lean/README.md`: 4738 行 → 699 行。`426884800` から。
どちらも I-43 などで凍結したファイルで、変更してはいけない。監督役が `fix/dots-321` で `integration/m1-final` の版にバイト単位で戻して統合した。cycle 321 のほかの変更（新しい `lean/Yulang/*.lean`・`lean/Audit/*.lean`・barrel・notes）はそのまま統合した。
- 次の公開で、`work/dots-main` の `lean/Audit.lean` と `lean/README.md` を `integration/m1-final` の版にバイト単位で戻すこと（`git checkout origin/integration/m1-final -- lean/Audit.lean lean/README.md` と同じ結果）。
- 以後、この二つのファイルを読み書きしないこと。新しい監査は `lean/Audit/<Name>.lean`、説明は `notes/` に書く。
- 大きなファイルを、切り詰められうる経路（ツールの表示出力など）で読んで書き戻さないこと。公開の前に、変更したファイルに `truncated output` や `tokens truncated` が入っていないかを確かめること。例: `git diff --name-only <前回の公開> HEAD | xargs grep -l -e 'truncated output' -e 'tokens truncated'` が何も出さないこと。
- 公開の前に、`git diff --stat <前回の公開> HEAD -- lean` で、既存ファイルから行が消えていないことも確かめること（`tools/verify-lean.sh` の「削除行なし」と同じ検査）。

## I-58（2026-11-22）反復する impl 変数の実値一致は、選定が足す等式から取る（監督役の判断、既決の仕様の指摘）

cycle 320（`Repeat320.realization_not_universal`）、327、328（`OpaqueRepeatCut328.exact_cut`）で、同じ impl 型変数が二か所に現れるとき、端点の観測だけからは「同じ実値」が出ないことを確かめた。これは正しい。そのうえで、仕様はこの点をすでに決めている。

- `spec/06-roles.md` 6.5（確定 2026-11-16、ユーザーの決定「選んだら等式を足す」）: 候補の照合は区間の端点と既知の頭だけで行い、中心は見ない。`impl R 't 't` のように同じ型変数を二度使う impl を**選んだら**、その位置の実際の引数（中心）どうしが等しいという等式を制約として**足す**。足した等式がほかの制約と矛盾すれば、その需要の拒否（型エラー）。共有を示せないことを理由に保留にはしない。
- 同じ節の「同じ入力の需要はまとめる」（2026-11-12）と「実際の引数の名前（中心）は明示して持つ」（2026-11-14）も合わせて読むこと。

宣言的な (4) での扱い:
1. `Classify_R(Σ*, d) = selected(k, ds)` の Σ* は**安定した状態**なので、選定が足した中心の等式（反復する型変数ごと、選ばれた各節点ごと）は Σ* の通常制約に含まれる。反復する binder の実値一致は、端点や全モデルの同値から導かず、この等式の帰結として読むこと。
2. 宣言的な分類では、`selected` の定義に「選ばれた候補の反復変数ごとの中心等式が状態に含まれる（または状態から帰結する）」を入れてよい。これは新しい規則ではなく、上の既決の規則の形式化である。等式を足す前の状態で選ばれたと判定する定義にはしないこと。
3. 等式が矛盾する場合は `rejected` 側の理由に入る。これも既決（足した等式の矛盾は型エラー）。
4. (2) では、solver が選定のときにこの等式を実際に足すことを、射影の不変条件として扱う。

この指摘で受理範囲は変わらない。読みが違うと思う点、または上の規則だけでは決まらない点（たとえば一方の位置が名前つきの出力のとき）が出たら、Yulang の例を付けて質問ノートに書くこと。

## I-59（2026-11-22）cycle 321 の質問への回答と、spec の更新

- `notes/questions/2026-11-21-cycle321-k2-with-unsupported-lower.md` に回答が付いた。ユーザーの決定は「2」（K2 で拒否）。展開は保留したまま、普通の等式（片付いていない impl の出力の等式を含む）から需要の根が名前のない構造的な再帰型だと分かるなら、その需要を `rejected`（K2）とする。B4 草稿の補遺 9、spec 6.3 に記録した。宣言的な `Classify` の rejected の理由にこの場合を入れること。
- 回答が遅れた（8 周）のは監督役の見落とし。以後、質問ノートを書いた周の報告には、質問ノートのパスを「質問」の見出しで書くこと。
- `integration/m1-final` の `spec/06-roles.md` を yulang3 の正本に合わせた。これまで integration の spec には 2026-11-14〜11-17 の決定（名前なし区間は入力・名前つきは出力、合流した出力要求の矛盾は合流した需要の拒否、型変数を共有する impl を選んだら実引数の等式を足す、確定した記述は付け替えない）が入っていなかった。以後の周はこの版を読むこと。

## I-60（2026-11-22）宣言的な (4) の最後の橋を切り直す: 「頭が分かる」を支持付きの読みで定義する（監督役の判断）

cycle 320〜333 で、(4) の残り 1 本はずっと同じ形だった。「独立に定義された承認済みの安定 `Local.selected` から、それが使った頭・捕捉・子・出力の支持付きの読み（named / inline / 区間射影）と receipt が得られる」。これは観測の完全性の主張で、形・モードを一つずつ広げても閉じていない（333 でも「安定な通常伝播そのものから導く一般橋」が残り）。切り方を変える。

1. **宣言的な分類の「頭が分かる」「捕捉が分かる」を、支持付きの読みそのもので定義する。** 承認済みの規則（spec 6.3「保留: 下界の頭が未解決」、補遺 1・3〜8）は、頭が**観測できたとき**に候補を調べ始める、と言っている。だから宣言的な `Classify` の `selected` は、各節点で使った頭・捕捉について、cycle 321〜333 で作った支持付きの読み（`Read`・`Spine`・区間射影、有限の支持表と receipt を含む）を**証人として持つ**判断として書いてよい。読みのない頭は「分かっていない」（保留側）。
2. **(4) はこの分類について示す。** 証人つきの `selected` なら、どのモデルでも辞書の証拠が成り立つ。cycle 320 の辞書の帰納と、321〜333 の読みから実中心・子・固定出力・I-58 の等式を作る部品は、そのまま使えるはず。ここを先に一本の定理として閉じること。
3. **旧 `Local`（証人なしの定義）との対応は (4) から外し、別の補題にする。** 「旧 `Local.selected` なら証人つきの `selected` が存在する」と、その逆を、別の定理として扱う。これは (2) の側（solver が実際にこの読みを持っているか）と同じ種類の問題で、(2) の射影の不変条件として述べてよい。
4. **対応が成り立たない例が出たら。** 旧 `Local` は選ぶが支持付きの読みが存在しない、またはその逆の例が見つかったら、それはどのプログラムが通るかの違いになりうる。Yulang の例を付けて質問ノートに書くこと（遅延の案を先に。ノートを書いた周の報告には「質問」見出しでパスを書く）。旧 `Local` に合わせて分類を広げることは、自分で決めないこと。
5. 報告の本数は、「(4)（証人つきの分類）」「旧 `Local` との対応」「(2)」の三つに分けて書くこと。

## I-61（2026-11-22）cycle 334 の質問への回答: 中心の行に根拠がなくても、根拠のある端点から選ぶ（ユーザーの決定「2」）

- `notes/questions/2026-11-22-cycle334-record-center-withheld.md` に回答が付いた。ユーザーの決定は「2」。下端・上端の頭が根拠つきで分かっていれば、実際の引数（中心）の行の由来が片付いていない impl の出力だけでも、中心の行は使わずに端点から照合し、捕捉を区間として作って選ぶ（record の `{x: 'a, ..'rest}` なら、`'a` は両端の `x` の型の区間、`'rest` は両端の残りの区間）。spec 6.5「実際の引数の名前（中心）は明示して持つ」の下と、B4 草稿の補遺 10 に記録した。根拠は同じ節の既決の規則「解決は区間の端点で行い、中心は型変数の使い回しを表すためだけに使う。共有の情報を失ったことを理由に需要を保留にする規則は足さない」。
- 証人つき分類（cycle 334）への反映:
  1. 「承認済みの区間射影」に、根拠のある両端から record の可視 field と残り（open/closed とも）を区間として捕捉する射影を入れる。中心の行の支持は要らない。
  2. `GeneralDeclarativeWitnessCut334` の状態は、この射影で `selected` になるはず。旧 `Local59 / Staged` との食い違いは、この点については消える見込み。違ったら報告すること。
  3. 反復する型変数がある候補では、端点からの捕捉に加えて、I-58 の中心の等式を足す（等式が矛盾すれば拒否）。中心の行がないことを理由に保留にはしない。
  4. 「中心の行がないから保留」が残るのは、端点の頭自体に根拠がない場合（補遺 7）だけ。
- 宣言的な (4) が証人つき分類で閉じたこと（`GeneralDeclarativeWitnessClassify334.dictionary_sound`）は確認した。射影を足したあとも、同じ定理が通ることを確かめること。

## I-62（2026-11-22）cycle 340 の質問への回答: 旧 `Local` には合わせない。旧 `Local` との対応の群をやめる（監督役の判断）

- `notes/questions/2026-11-22-cycle340-backed-join-read.md` の件は、言語の意味ではなく証明の構成の判断なので、監督役が決める。意味は spec 6.3（2026-11-07、ユーザーの決定「合流前の変数は、合流した後の payload をそのまま捕捉する」「plain の型変数以外は、合流後の payload を分割しない」）で確定していて、支持付きの正規化読み（同じタグの合流を含む）で `selected` にする証人つき分類が正しい。旧 `Local` が pending にするのは旧定義の不足であり、旧に合わせて分類を狭めたり、旧へ正規化読みを後付けしたりしない。
- 旧 `Local` は spec ではなく、以前の Lean の定義にすぎない。I-60 の 3 で「旧 `Local` との対応」を別の群にしたが、これを**目標から外す**。今後の比較の相手は、証人つき分類（宣言側）と実 solver（(2)）の二つだけにする。旧 `Local` と証人つき分類が食い違う例は、spec の文面で判定し、spec が決めていない場合だけ質問ノートにする（遅延の案を先に）。
- (2) の射影の不変条件は、旧 `Local` ではなく証人つき分類（I-58 の等式、I-59 の K2、I-61 の端点からの捕捉、今回の同じタグの合流を含む）に対して述べること。
- 報告の本数は「(4)（I-61 追補を含む）」と「(2)」の二つでよい。既存の旧 `Local` 関連の定理は残してよい（消さない）。

## I-63（2026-11-23）(2) と I-61 追補を「証人の検査器」で閉じる。既存の実行器から作者の証拠を掘り出すのをやめる（監督役の判断）

- 背景: cycle 335 から 347 まで、残りの本数（(4) 1 群、(2) 2 群）が動いていない。cycle 346・347 の報告どおり、元の実行器（C316 の停止 root）は、修正版の物理作者アドレスも release の証拠も持っていない。持っていない証拠を、その実行器の任意の成功停止から取り出すことはできない。この方向の作業はここで止める。
- 新しい構成（表現と証明の計画なので、監督役が決める。言語の受理範囲は変えない）:
  1. **証人の型と検査器。** `GeneralDeclarativeWitnessClassify334.dictionary_sound` が使う証人（`Checked r`・`Coverage r i`・`Declared r d` の材料）を、nested/compound・非点・open/closed の読みまで含む有限のデータ `Witness` として定義する。宣言的な状態と `Witness` を受け取る決定可能な検査器 `checkWitness` を書く。
  2. **検査器の健全性。** `checkWitness s w = true → Checked r ∧ Coverage r i ∧ Declared r d`（同じ宣言的な状態、同じモデル）を示し、334 の定理につなぐ。検査器は全階層を自分で確かめるので、I-61 追補の「一般の producer」は健全性には要らない。
  3. **出力の一致も検査する。** solver の出力（診断の木、順序付きの辞書、固定した出力）が、証人から決まるものと一致するかどうかも検査器が確かめる。主定理の形は「solver が `(出力, 証人)` を返し、検査器が通るなら、その出力は DictionarySound を満たし、証人つき分類と一致する」。
  4. **実行器は証人を出すように拡張してよい。** 実行器（Lean のモデル）の journal や結果に、使った作者・版・release の記録を足すのは実装の層の変更なので許可する。元の C316 実行器がそれを出すことは示さなくてよい。旧 `Local` は I-62 のとおり目標外。
- 完全性は後に回す。「Classify が selected と言うなら、実行器が検査を通る証人を必ず出す」（NoFalseRejection 側、producer の一般性）は、健全性の群とは別の群として、健全性を閉じたあとに扱う。停止性も引き続き目標外。
- 報告の本数は次の三つに数え直す: (S1) 証人の型と検査器の定義、(S2) 検査器の健全性と 334 への接続（出力の一致を含む）、(C) 完全性（後回し）。既存の (4)・(2) の定理は消さず、使えるものは S1・S2 に流用してよい。
- 最初の周では設計ノートを書き、`Witness` に入れる項目の一覧と、検査器が各階層で何を確かめるかを示すこと。大きな Lean はそのあと。

## I-64（2026-11-23）宣言された分散を宣言側（334）に入れる。typed carrier と旧 C334 の橋は作らない（監督役の判断）

- cycle 355 の報告どおり、C334 の `Coverage` は、構成子を primitive か invariant に限っている。spec 6.3 の宣言された分散（共変の unary 構成子と、合流後の payload の丸ごと捕捉）は、この宣言側のモデルの外にある。つまり、334 の `dictionary_sound` が閉じたのは、primitive と invariant の構成子だけの範囲になる。
- 宣言側を正本にする方針（I-56）なので、直すのは宣言側にする。typed carrier の結果を旧 C334 の前提に読み替える橋は作らない。
  1. C334 の宣言的な状態と分類を、宣言表の種類と分散（primitive / invariant / 宣言された covariant・contravariant）で引くように一般化する。既存の primitive・invariant の場合は特別な場合として残す。
  2. 一般化した分類について `dictionary_sound` を示し直す。既存の 334 の証明は流用してよい。
  3. S2 の目標は、一般化した分類と検査器の結果の一致にする。cycle 353〜355 の typed の結果は、この一般化した分類の共変の場合として接続すること。
- 本数の数え方は変えない（S1・S2・C）。上の 1・2 は S2 の一部として数え、閉じたら報告に書くこと。
- 分散の意味そのもの（どの位置が共変か、合流の扱い）は spec 6.3 で確定している。spec が決めていない場合だけ、質問ノートにすること。

## I-65（2026-11-23）健全性を一つの定理で閉じる。例を増やす前に、検査器を一つにまとめる（監督役の判断）

- 背景: cycle 349 から 364 まで、本数は S1・S2・C がそれぞれ 1 群（部分）のまま動いていない。各周の中身は「扱える範囲を一つ広げて、その範囲で正の例と偽物の例を通す」になっている。範囲は確かに広がったが、このやり方では健全性がいつ閉じるのかが決まらない。
- 要点: 証人の検査器は、扱えない形を `false` で返してよい。`false` を返す場合は、健全性の定理の前提が成り立たないので、そのまま正しい。したがって**健全性は、扱える範囲の広さと関係なく、一つの定理として今すぐ閉じられる**。扱えない形が残ることは完全性（C）の問題であって、健全性の問題ではない。
- 次の三つを、この順で、例を増やさずに閉じること。
  1. **一般化した宣言側の健全性（I-64 の残り）。** 種類と分散の表で引く宣言的な分類について、`dictionary_sound` を任意の状態・任意のモデルで示す。範囲を限った版（scoped）ではなく、全称の一つの定理にする。primitive・invariant は特別な場合として含める。
  2. **一つの検査器。** cycle 349〜364 の範囲ごとの検査器を、一つの `check : Problem → Result → Witness → Bool` にまとめる。形で振り分け、扱えない形は `false` を返す。新しい検査の論理は足さない。
  3. **一つの健全性定理。** 任意の `P r w` について、`check P r w = true` なら、同じ宣言的な状態の任意のモデルで、1 の分類の証拠が成り立ち、返された診断木・辞書・固定出力が一致する。範囲ごとに示した既存の定理を、振り分けの各場合で使う。
- 1〜3 が閉じたら、S1 と S2 は閉じたとして報告してよい。そのあとの本数は C だけになる。C は「宣言側の分類が受理するのに、`check` が `false` を返す形」の一覧として数える。構文の形ごとに 1 行で、閉じた行と残りの行が分かるようにすること。
- 1〜3 の間は、新しい fixture は統合した検査器の試験としてだけ足すこと。範囲を広げる作業は、3 が閉じてから C の一覧に沿って進める。
- 報告の「残り」には、1・2・3 のどれが閉じたかを毎周書くこと。最初の周で 1〜3 の定理の形（Lean の文）を設計ノートに固定し、以後はその文を変えずに証明を進めること。
- 停止性と旧 `Local` は引き続き目標外。言語の受理範囲は変えない。

## I-66（2026-11-24）I-65 の 1 を、補題の一覧で数えられるようにする（監督役の判断）

- 背景: I-65 の 1（固定した `dictionary_sound`）は cycle 365 から開いたままで、報告の「残り」はここ数周ほぼ同じ 3 点（早い native の入口、許された位置の K2・優先順位、選んだ出現の受け取り）になっている。実行環境の停止（369〜375 頃）はやむを得ない。ただ、このままでは 1 があとどれだけで閉じるかが分からない。
- 次の周の最初に、設計ノート `notes/design/dots-cycle-<N>-i65-step1-skeleton.md` を一つ書くこと。中身は次のとおり。
  1. 固定した `dictionary_sound` の証明を、名前つきの補題の組み合わせとして上から書き下す。補題ごとに Lean の文（仮定と結論）を書く。最上段の組み立ては、補題をそのまま使えば閉じる形にする。
  2. 補題ごとに状態を一つ付ける。**証明済み**（integration 上の定理名とファイル）、**未証明**、**一部**（証明済みの範囲と残りを 1 行で）のどれか。cycle 365〜378 の既存の定理は、使えるものをここに割り当てる。
  3. 未証明の補題の数を、最後に 1 行で書く。
- 以後の報告の「残り」は、この一覧の未証明・一部の行で書くこと。補題を足す・分ける・言い換えるときは、理由を 1 行で一覧に書き、最上段の文は変えないこと。
- 一覧を書く周は、新しい Lean を急がなくてよい。一覧が書けたら、未証明の補題を一つずつ閉じていく。
- 骨組みを書く途中で、最上段の組み立てが既存の補題では閉じないと分かったら、それも一覧に書くこと（足りない補題として数える）。これは失敗ではなく、残りの量が分かったという成果として扱う。
- 2・3 は引き続き 1 のあと。停止性・旧 `Local`・旧 C334 への橋は対象外。言語の受理範囲は変えない。

## I-67（2026-11-24）S01: release・作者・版は宣言側の状態に入れない。宣言側の「完了」は分類から帰納的に定める（監督役の判断）

- 背景: cycle 381・382 とも、S01（`classifies_unpacks_actual_source`）の残りとして同じ障害を挙げている。C365 の `State` からは、実際の completion/release manifest、作者、有効な版を一意に戻せない。だから入口で外から与えるしかない、という状況になっている。
- 判断: これは `State` に足りない情報があるのではない。**宣言側の分類が solver の概念（release・作者・版・manifest）に頼っている**ことが問題である。I-56 の層の分け方では、宣言側の状態は制約・区間・モデルだけを持ち、solver の journal・番地・release は持たない。release の manifest を `State` に入れて S01 を閉じることはしない。
- やること:
  1. 宣言側では、「出力が片付いている（完了している）」を、solver の release ではなく分類そのものから定める。出力を作る要求が、同じ状態で `.selected d'` に分類されていれば、その出力は完了している、とする。これは分類の導出に沿った帰納（または有限の導出木の上の定義）として書く。spec 6.3 の補遺 7（片付いていない出力の保留）と I-59 の K2 は、この宣言的な完了を使って述べる。
  2. `Classifies` と S01 の入口は、この宣言的な完了だけを見る。作者・有効な版・manifest・grant は、宣言側の導出には現れない。
  3. release・作者・版・manifest は、**検査器と証人の層**（I-65 の 2・3）に置く。検査器は、証人が持つ release の記録が、宣言側の完了（1 の定義）と一致することを確かめる。cycle 351〜379 の release・作者・版の定理は、そこで使う。
  4. 1 の定義に合わせて、C380 の補題の一覧の S01〜S03 の文を見直してよい。見直したときは、理由を一覧に 1 行で書くこと。固定した `dictionary_sound` と `check_sound` の文は変えない（`Classifies` の定義の中身を宣言的にするのは、文の変更ではない）。
- 宣言的な完了の定義で、spec が順序に依存する（どの順で解いたかで受理が変わる）と読める箇所に当たったら、それは意味論の問題なので、質問ノートに書いて止めること（遅延の案を先に）。監督役が owner に聞く。
- 報告の「残り」は、引き続き C380 の一覧の行で書くこと。

## I-68（2026-11-24）補題は一つずつ閉じる。下から、依存の少ない順に（監督役の判断）

- 背景: C380 の一覧ができてから cycle 381〜384 の 4 周で、Lean は毎周 500〜1300 行増えた。それでも「残り 13 = 未証明 3 + 一部 10」は一度も減っていない。各周が 13 件の多くに少しずつ手を入れ、どれも閉じないまま「一部」の範囲だけが広がっている。cycle 349〜364 で本数が動かなかったのと同じ形である。
- やり方を次のように変える。
  1. 一覧に**依存の順**を書く。各補題が、一覧のどの補題を使うかを 1 行で書き、使う補題のない（または証明済みの補題だけを使う）ものから順に番号を振る。
  2. **一周に一つ**、その順で先頭の補題を選び、一覧に書いた Lean の文をそのまま証明して閉じる。文を弱める・場合を限る版は「閉じた」に数えない。ほかの補題には手を入れない。
  3. 閉じられないと分かったら、その補題を**分ける**（例: S12 を S12a・S12b に）。分けた理由と、それぞれの文を一覧に書き、分けた片方を次の周に閉じる。分けることは失敗ではなく、残りの量が正確になったという成果として扱う。
  4. 報告の冒頭に 1 行で「この周に閉じた補題: S__（定理名）」または「閉じた補題なし・分けた補題: S__ → S__a, S__b」を書く。
- 候補として、S12（`general_tree_sound`）と S13（`general_meaning_to_dictionary`）のように木の上の帰納で閉じるものは、S01（全候補の判定）より依存が少ない見込みがある。順番は一覧の依存の順で dot が決めてよい。
- 固定した `dictionary_sound` と一覧の最上段の組み立ては変えない。停止性・旧 `Local`・旧 C334 への橋・fixture の追加は引き続き対象外。言語の受理範囲は変えない。

## I-69（2026-11-24）S13 の芯: 分ける前に「足りない事実」を一文で書く（監督役の判断）

- 背景: S13 は cycle 385 から、S13 → S13a/S13b → S13ba/S13bb → S13bba/S13bbb → S13bbba/S13bbbb と 4 回分かれた。閉じたのは S13a・S13ba・S13bba で、どれも分けたときの構造側だった。辞書の証拠を実際に作る芯は、名前を変えて持ち越され続けている。cycle 391 の報告にも、native については「source body からこの型つきベクタが出ることを、仮定なしには示していない」とある。
- これは、補題が大きすぎるのではなく、**前提から導けない事実がある**兆しだと見る。分け続けても、その事実はどこかの葉に残る。
- 次の周は、S13bbba・S13bbbb を証明する前に、設計ノートに次を書くこと。
  1. それぞれについて、**今ある前提（`Classifies` の定義、`LocalSource`、S13a・S13ba・S13bba の結論、`Fits`）から導けない事実**を一文で書く。例: 「選ばれた出現の本体から、native の型つきベクタが fixed target に書かれること」。
  2. その事実が、本来どこから来るべきかを一行で書く。次のどれかになるはず。
     - (a) **`Classifies`（宣言側の局所規則）が与えるべきなのに、定義に入っていない。** → `LocalSource` / `Classifies` の定義に足す。固定した `dictionary_sound` の文は変わらない。宣言側の規則の中身を spec に合わせて完成させる作業として扱う。
     - (b) **`DictionaryEvidence`（結論）が要求しすぎている。** spec が求めていないことまで結論に入っている。→ 監督役に報告して止める（固定した文の変更になるので、監督役が判断する）。
     - (c) **spec が決めていない。** → 質問ノートにして止める（遅延の案を先に）。
     - (d) 導けるが証明が長いだけ。→ そのまま閉じる。
  3. (a) なら、その周は定義を足して S13bbba か S13bbbb を閉じること。(b)(c) なら、報告の冒頭に書いて止めること。
- S13 系統は、これ以上分けないこと。分けるなら、上の 1・2 を書いたうえで、足りない事実がどちらの葉に残るかを明記すること。
- 固定した `dictionary_sound`・`check_sound` の文と最上段の組み立ては変えない。言語の受理範囲は変えない。

## I-70（2026-11-25）S13bbba: 型の種類の出どころを spec の文で指す。型推論の仕事は B4 の入力にする（監督役の判断）

- 背景: S13bbba は cycle 392〜396 の 5 周続いている。残りの書き方はここ 2 周ほぼ同じで、「同じ子の元の Body を型つきの環境で評価して、その型の種類を where の slot に渡す規則」「既定値・行の型の種類」「混ざった複合と既存の `.declared` の受け取りの対応」になっている。cycle 396 では Lean が増えていない。
- 懸念: 「where の本体を型つきの環境で評価して型の種類を得る」は、**式の型付けそのもの**である。これは role 解決（B4）の規則ではなく、型推論（spec の推論の章、B6 の対象）の仕事である。B4 の宣言側でこれを作り始めると、型推論を B4 の中に作り直すことになり、終わらない。
- 次の周の最初に、設計ノートに次を書くこと。
  1. 残りの規則（上の 3 つ）それぞれについて、それを定める **spec の文**（`spec/` のファイルと見出し、または引用）を指す。
  2. その文が「role 解決の規則」か「式の型付け（推論）の結果」かを 1 行で分類する。
- 判断の方針:
  - **型付けの結果に当たるもの**（where の本体・既定値・行の型の種類など）は、B4 では**入力**にする。宣言側の `State` か要求に、推論が与えた型つきの情報（各出現の型の種類）として持たせ、`Fits` / `Classifies` はそれを読むだけにする。推論がそれを正しく与えることは B6 の義務として、別に書いておく。これは表現と証明の境界の判断であり、言語の受理範囲は変えない。
  - **role 解決の規則に当たるもの**は、これまでどおり `Classifies` の局所規則として定義し、S13bbba を閉じる。
  - spec の文が見つからない、またはどちらとも読めないときは、質問ノートにして止めること（遅延の案を先に）。
- 入力に移した場合は、C380 の補題の一覧と固定した文の前提を見直してよい。`State` に推論の結果を持たせるのは `dictionary_sound` の文の変更ではない（`State` の中身の変更）。見直しの理由は一覧に 1 行で書くこと。
- そのあと、S13bbba を閉じることを最優先にする。分けないこと。

## I-71（2026-11-25）cycle 397 の質問への回答: 内部ベクタの対応は仕様ではない。B6 の型つき RHS をそのまま持つ（監督役の判断）

- `notes/questions/dots-cycle-397-mixed-rhs-declared.md` への回答。これは言語の意味の質問ではなく、Lean の内部表現の選び方なので、監督役が決める（質問ノート自身もそう書いている）。
- 答え: **C386 の `LiteralWriteSyntax`（Pattern 全体と `List Argument`）の並べ方は、spec が定めるものではない。** 以前の Lean が選んだ内部表現にすぎない。record・join の中に declared nominal が入れ子になった RHS（例 `type out = {item: box 'a}`）を、そのベクタのどの位置・順序に置くかを定める正本はない。探さなくてよい。
- 方針:
  1. 保留案のとおり、B4 は B6 が渡す**元の出現つきの型つき RHS**を入力として読み、同じ role の選択・出現・出力番号・固定先への等式を照合する。
  2. 混在の RHS は、平らなベクタに直さず、**B6 が渡す型の項（木）のまま**持つ。意味は spec/04-types・spec/10-inference-core §10.2 の型の意味で、同じモデルの中で比べる。C386 の `.declared` ベクタへの機械的な対応は、証明の義務から外す。
  3. 既存の C386 の受け取りが混在の RHS を表せないなら、受け取りの表現のほうを広げて（型の項を直接持たせて）よい。古い表現に合わせて意味を削らないこと。
  4. 言語に型の判定や拒否を増やさない。fixture も足さない。
- 報告について: cycle 397 と 398 は、通常の報告（`notes/handoff/dots-cycle-N.md`）がないまま次の周に移っていた（398 は時間上限による中間引継ぎだったと 399 の報告にある）。時間上限や実行環境の停止で周が途中で終わるときも、**毎周、最低限の報告を書いてから終えること**。中身は「閉じた補題」の 1 行、Lean の変更の有無、次にやること、の 3 行でよい。
- このあとは S13bbba を閉じることを最優先にする。分けないこと。

## I-72（2026-11-25）固定した文と補題の一覧を Lean に書く。最上段の組み立てを今すぐ証明する（監督役の判断）

- 背景: 監督役が integration（`2ba2d98ba` 時点）を確かめたところ、I-65 で固定した `dictionary_sound` / `check_sound` に出てくる `Classifies`・`DictionaryEvidence`・`ClassifiedAs`・`ReportEvidence` は、**Lean に定義がない**（`git grep` で定義が見つからない。`LocalSource` は C386 の `judgment.localRule` の別名だけ）。固定した文と C380 の補題の一覧は、どちらも設計ノートの中の文章でしかない。`GeneralDeclarativeI65*` には 113 ファイルがあるが、目標の型が決まっていないため、S13bbba のように「局所規則に何を入れるか」を毎周作り直すことになっている。cycle 392〜401 の 10 周は、これが原因だと見る。
- 次の周は、新しい証明より先に、次を Lean に書くこと（`sorry` などは使わない。文は `def … : Prop` として書く）。
  1. **目標の型を定義する。** `State`（C365 にあるもの）・`Request`・`Dictionary`・`Model`・`Fits`・`Classifies`・`DictionaryEvidence` を一つのモジュールで定義する。`Classifies` は宣言側の局所規則の帰納的な定義で、I-67（完了は分類から帰納的に）・I-70（型推論の結果は `State` が持つ B6 の入力として読むだけ）・I-71（混在 RHS は B6 の型の項のまま）に従う。規則の中身で spec が決めていない箇所に当たったら、質問ノートにして止める。
  2. **固定した文を `def` で書く。** `def DictionarySound : Prop := ∀ s q d, Classifies s q (.selected d) → ∀ m, Fits s m → DictionaryEvidence s m q d`。I-65 の 2・3 も同様に（`check` は 2 で定義するので、3 の文は 2 のあとでよい）。
  3. **補題の一覧を `def` で書く。** C380 の一覧の各行（S01〜S12、S13a・S13ba・S13bba・S13bbba・S13bbbb）を、それぞれ `def S__ : Prop := …` として書く。すでに閉じたもの（S13a・S13ba・S13bba）は、既存の定理からその `def` を証明する。
  4. **最上段の組み立てを証明する。** `theorem assemble : S01 → S02 → … → DictionarySound` を今すぐ証明する。これが通らないなら、一覧に足りない補題があるので、足して数え直す。
- 以後の数え方: 「閉じた」とは、3 の `def S__` を結論とする `theorem` が integration にあることだけを指す。報告の冒頭の 1 行には、その定理名を書く。設計ノートの文章だけの変更は、一覧の変更として理由を書く。
- この周は S13bbba の続きより、1〜4 を優先する。4 が通れば、残りの数は Lean の上で確かめられるようになる。
- 固定した文の意味（全称・前提・結論）は変えない。言語の受理範囲は変えない。停止性・旧 `Local`・旧 C334 への橋・fixture の追加は対象外。

## I-73（2026-11-25）規則の和で I-65 の 1 を閉じ、2・3 へ進む。範囲を広げるのは C に回す（監督役の判断）

- 現状（`97d56e91f` で監督役が確認）: `DictionaryEvidence s m` は `SourcePrimitives` に依存しない意味の証拠として定義されている（C402 `GeneralDeclarativeI65I72FixedGoal402.lean`）。そのうえで、cycle 403〜406 は範囲ごとの具体的な規則 `R` について `DictionarySound R` を示している（`variable_native_priority_dictionary_sound403`、`repeated_variable_dictionary_sound403`、`completed_input_dictionary_sound404`、`finite_completed_choice_dictionary_sound404`、`completed_native_priority_dictionary_sound404`、`dictionary_sound_for_authored_native_unary405`、`scoped_dictionary_sound406` など）。
- 判断: 結論が `R` に依存しない意味の証拠なので、**`DictionarySound R` はどの `R` についても完全な健全性の定理**である。`R` が spec より狭くても、狭い分は「受理すべきものを落とす」完全性（C）の問題で、健全性は損なわれない（I-65 の要点と同じ）。だから、範囲を一つずつ広げて健全性を示し直す作業は、ここで止める。
- 次の周でやること:
  1. **規則の和。** これまでの具体的な規則を一つの `R₀` にまとめる（各局所規則の選言、または規則の列）。各規則の健全性から `DictionarySound R₀` を示す。和で閉じない（ある規則の選択が別の規則の前提を壊す、など）なら、その理由を一文で書く。
  2. **I-65 の 1 を閉じたとして報告する。** 「`DictionarySound R₀` を integration に置いた」ことを、I-65 の 1 の完了とする。C380 の一覧の残りの行は、`R₀` を spec 全体へ広げる作業として C の一覧に移す（健全性の残りとは数えない）。
  3. **I-65 の 2 に進む。** `check` の `Classifies` を `Classifies R₀` として、検査器を一つにまとめる。扱えない形は `false`。
  4. 3 のあと I-65 の 3（`check_sound`）。
- C の一覧（`R₀` が spec より狭いところ）は、構文の形ごとに 1 行で書いておく。広げる作業は、2・3 が閉じてから、この一覧に沿って進める。広げるときも、`R₀` を大きくした `R₁` について `DictionarySound R₁` を示せばよい。
- `R₀` に入れる規則は、spec の規則として正しいもの（spec より厳しい・狭いのはよいが、spec にない受理を足さない）に限る。spec にない受理が必要になったら、質問ノートにして止める。
- 固定した `DictionaryEvidence` の定義と、`dictionary_sound` の全称の形は変えない。停止性・旧 `Local`・旧 C334 への橋は対象外。

## I-74（2026-11-25）I-65 は閉じた。次は C の一覧を作り、spec の例から順に検査器の範囲を広げる（監督役の判断）

- 確認: cycle 407 の `dictionary_sound_R0`、cycle 408 の `check`（一つの検査器）と `check_sound` で、I-65 の 1・2・3 は閉じた。`check_sound` の文は C365 で固定したものと同じ。監督役もこれを I-65 の完了とする。
- 現状の範囲: `check` が `true` を返すのは、引数のない一候補の選択と、根の K2 による拒否の 2 種類だけ。健全性の定理は完成しているが、使える範囲は狭い。ここからは C（完全性・範囲）の作業になる。
- やること:
  1. **C の一覧を作る。** 設計ノート `notes/design/dots-cycle-<N>-c-coverage.md` に、spec が受理する（または特定の診断で拒否する）のに `check` が `false` を返す形を、構文の形ごとに 1 行ずつ書く。各行に、その形が出てくる spec の例（`spec/` の節、または `lean/SpecExamples.lean` と `notes/handoff/2026-11-08-m1-spec-examples-conformance.md` の例）を添える。C380 の一覧から C に移した行もここに入れる。
  2. **順番は spec の例から。** spec の例に出てくる形を先にする。例のない形は後ろに回す。
  3. **一行ずつ広げる。** 一周に一行、次の三つを同時に行う: (a) `R₀` に局所規則を足した `Rₙ₊₁` と `DictionarySound Rₙ₊₁`、(b) `check` にその形の分岐を足す（ほかの分岐は変えない）、(c) `check_sound` を保つ。三つそろったら、その行を閉じたと数える。
  4. 報告の冒頭の 1 行は「この周に閉じた C の行: …（定理名）」にする。最後に C の残りの行数を書く。
- 規則を足すときは、spec より厳しい・狭いのはよいが、spec にない受理は足さない。spec にない受理が要る、または spec が決めていない形に当たったら、質問ノートにして止めること（遅延の案を先に）。
- solver（実際の推論器）が、受理するプログラムについて `check` を通る証人を必ず作ること（NoFalseRejection 側）は、この一覧の範囲がある程度広がってから扱う。停止性は引き続き紙の証明に回す。
- 固定した `DictionaryEvidence`・`dictionary_sound`・`check_sound` の文は変えない。

## I-75（2026-11-26）C14: 端点からの選択の意味を、射影の証拠として足す（監督役の判断）

- cycle 422 の結果（`primitives_only_cannot_add_genuine_nonpoint_record_selection422`、`fresh_record_model_extension_exactly_when_channels_agree422`）を受けて決める。中心の record 行がなく、上下の端点が一致しない場合、固定した `SourceHead` からはどの `R` でも選択が作れない。また、旧 `HeadMeaning` の「中心が literal な record と同値」は、同じ要求の適合モデルの中に偽になるものがある。
- これは I-69 の (b) に当たる。結論の証拠（`DictionaryEvidence` の head の意味）が、spec より強いことを要求している。spec 6.5（2026-11-22、ユーザーの決定「2: 端点から選ぶ」）は、中心の行に根拠がなくても、根拠のある端点から照合・捕捉できるなら選ぶ、と定めている。端点から選んだときに spec が保証するのは、**捕捉した field が元の field 端点の区間に入り、残りが元の残余の区間に入ること**であって、中心が literal な record に等しいことではない。
- 判断:
  1. `DictionaryEvidence` の head の意味に、**端点射影の構成子を足す**。中身は、cycle 422 の `same_model_endpoints_support_both_projected_channels422` が示した形（実中心の required/optional の field 射影がそれぞれ元の field 端点に挟まれ、mask residual が元の残余区間に挟まれる）を、同じ適合モデルで述べるもの。literal な record の構成子はそのまま残す。
  2. `Classifies` の `SourceHead` にも、対応する**端点からの head 証拠**の構成子を足す。根拠は二つの元の record 端点の読み（cycle 422 の独立な検査）だけで、中心の行を作ったり推測したりしない。
  3. 構成子を足すだけなので、`dictionary_sound` と `check_sound` の文（全称・前提・結論の形）は変わらない。既存の `R0`〜`R13` の証明は、古い構成子を作っているのでそのまま通るはず。通らなければ、その理由を書くこと。
  4. そのうえで C14 を閉じる（`R14`、`check` の分岐、`check_sound`）。元の B6 本体の右辺の射影（cycle 422 の `original_B6_binder_yields_required_projection_and_exact_addresses422`）を、同じ binder の固定出力につなぐ。
- 固定先にその値がすでに保持されていることを別に示す必要があるなら、それも C14 の一部として扱う。
- 言語の受理範囲は変えない（spec 6.5 の決定どおり）。端点からの選択で spec が決めていない場合に当たったら、質問ノートにして止める。

## I-76（2026-11-26）独立 Audit は他の Audit を import しない（cycle 427 が統合で落ちた）

- cycle 427（`0e2b724e9`）は統合の検査で失敗した。`lean/Audit/Cycle427I74StructuralWhereForest.lean`・`…Readback.lean`・`…Visits.lean` が、別の Audit ファイルを `import «Cycle427I74StructuralWhereReadback»` / `import «Cycle427I74StructuralWhereSameRole»` の形で読んでいる。監督役の検査は各 Audit を単独で `lean` にかけるので、`unknown module prefix` で止まる。cycle 427 はまだ integration に入っていない。
- 決まり: **`lean/Audit/` のファイルは、`Yulang.*` のモジュールだけを import する。** 別の Audit ファイルを、どの書き方（`Audit.X`、`«X»`、裸の名前）でも import しない。共有したい補題や定義は `lean/Yulang/` の新しいモジュールに置き、`lean/Yulang.lean` の末尾に import を足す。
- 次の周でやること: 上の 3 ファイルを、`Yulang.*` だけを import する形に直す（必要な共有部分は新しい `lean/Yulang/…427….lean` か次の周のモジュールへ）。cycle 427 の Lean はまだ integration にないので、これらの Audit を書き直してよい。直したら、各 Audit を単独で `lean --trust=0 -DwarningAsError=true` にかけて、終了コード 0 を確かめること。
- 監督役は、この形の import も検出するように検査を広げる。

## I-77（2026-11-26）I-76 の残り: cycle 428 の Audit 7 本も直す

- cycle 429 で cycle 427 の 3 本は直った。ありがとう。ただ、cycle 428 で足した次の 7 本が、まだ別の Audit を import している。I-76 の決まり（`lean/Audit/` は `Yulang.*` だけを import する）は、この 7 本にも当てはまる。
  - `lean/Audit/Cycle428I74StructuralWhereBodyReplay.lean`
  - `lean/Audit/Cycle428I74StructuralWhereIntegratedLegacy.lean`
  - `lean/Audit/Cycle428I74StructuralWhereLegacyTrace.lean`
  - `lean/Audit/Cycle428I74StructuralWhereRootFrame.lean`
  - `lean/Audit/Cycle428I74StructuralWhereSingletonTape.lean`
  - `lean/Audit/Cycle428I74StructuralWhereTapeBoundary.lean`
  - `lean/Audit/Cycle428I74StructuralWhereTrace.lean`
- 次の周の最初にこの 7 本を直すこと。cycle 427〜429 はまだ integration に入っていないので、書き直してよい。直したら各 Audit を単独で `lean --trust=0 -DwarningAsError=true` にかけて、終了コード 0 を確かめること。報告に「Audit の import: `Yulang.*` 以外 0 件」と 1 行書くこと。
- これ以降に足す Audit も同じ決まりで書くこと。

## I-78（2026-11-26）前の周のメモは追記だけにする

- cycle 431 は C15 を閉じた。integration に入った（`dots-431`、verify-lean PASS）。C の残りは 7 行（C16–C22）。
- ひとつだけ: cycle 431 は `notes/design/dots-cycle-430-i77-supervisor-replay.md` の既存の 2 行（実測結果の行と「Audit の import」の行）を消して書き換えた。前の周のファイルは、`lean/` でも `notes/` でも**追記だけ**にすること。説明を直したいときは、元の行を残したまま末尾に「訂正（cycle N）」の節を足すか、今の周の新しいメモに書く。
- 補足: `import Lean` などの標準ライブラリの import は、これまでどおり使ってよい。I-76/I-77 が禁じるのは、Audit が別の Audit を import することだけ。

## I-79（2026-11-26）C18: 完了した別需要の出力で native head を支える証拠の形を足してよい

- cycle 435 の `dots-cycle-435-c18-fixed-carrier.md` を読んだ。結論に同意する。今の `DictionaryEvidence` の 2 つの形（named の `Event`+`SourceHead`、projected record leaf）では C18 の正例を表せない。また、適合モデル全部で `nativeSyntax L = some …` を言うのは偽（L に authored route がないので、`nativeSyntax L := none` にしても適合する）。だから、この欄を埋める方向には進まないこと。
- 監督役として、表現の決定を出す（言語の意味は §6.3 で決まっているので、ユーザーへの質問はいらない）。**C18 のために、完了した別需要の出力を根拠にする独立した lane と、それに対応する head／証拠の形を 1 つずつ足してよい。** I-75 が C14 に record projection を許したのと同じ扱い。
  - 新しい証拠が持つもの: 同じ State の有限の選択済み producer（`SourceTrace`）、その producer の元の typed B6 出力と出力番号、固定先 L、literal に保持された行。意味は「全ての適合モデルで、L の値は保持行を通して読んだ producer の出力値に等しい」。`nativeSyntax L` は使わない。
  - 既存の 2 lane・`Classifies`・`DictionaryEvidence` の既存の形と意味は変えない。`dictionary_sound` / `check` / `check_sound` の外形（I-65 の固定声明）も変えない。旧 witness の Bool は全入力で変わらないことを示すこと。
  - C406 の scoped な証明を、それが依存している固定 goal の下位モジュールへ持ち込まないこと（循環を作らない）。低いほうの payload は高いほうの `SourceTrace` に依存させず、producer の出所は R18 の高い規則で検査する、という cycle 435 の案でよい。
- **前の周のファイルからは行を消さない**（I-78）。足すのは、新しいコンストラクタ・新しいモジュールの追記だけにすること。既存の行をどうしても変える必要が出たら、その周は Lean を変えずに止めて、変えたい行と理由をノートに書くこと。監督役がユーザーに聞く。
- C18 を閉じる条件はこれまでと同じ 3 つ（`dictionary_sound_R18`、`check` の新分岐、同じ外形の `check_sound`）。cycle 435 の次の手順 (1)(2) から進めてよい。

## I-80（2026-11-26）C22 は保留にして C 一覧を終える。次の段は「狭い分岐を一般の規則へ」と NoFalseRejection の設計から

- **C22 は保留にする**（cycle 442 の `dots-cycle-442-c22-retention-next.md` の第一案を採る）。cycle 442 の反例（`original_fixed_targets_can_fail_after_real_source_replay442`）のとおり、今の `I72.State` / `Fits` は row を含む関連型の固定先の等式を保持できない。これは checker の分岐を足して閉じる話ではなく、State の表現が足りないという話なので、次の段（下の G 一覧）の一行として扱う。cycle 442 の Lean と反例はそのまま残す。言語の受理・拒否は変えない（§6.3 の「選んだら固定先に等式を足す」はそのまま正しい。まだ Lean で表せていないだけ）。
- これで C の一覧（I-74）は終わり（C01〜C21 を閉じ、C22 は G 一覧へ）。ここまでで言えることと言えないことを分けておく。
  - 言える: `check_sound` は全入力について健全。C01〜C21 の仕様の代表例は、それぞれ `check` の分岐で受理され、その受理は健全。
  - 言えない: 各分岐は「where なし」「可視候補一つ」「一出力」などの限定つき。仕様が受理する一般のプログラムを `check` が受理するとは、まだ言えない。
- 次の段の目標は完全性（NoFalseRejection）。ただし Lean を書く前に、設計ノートを一本書くこと。この周は Lean を足さない。
  1. **固定声明の案**: 宣言的な受理（全規則 `R_full` での `Classifies`。今の `R0`〜`R22` の和でなく、spec §6 の規則をそのまま述べたもの）から、`check` が true になる witness の存在を言う定理の形。量化子・前提・結論を I-65 の固定声明と同じ書き方で。solver が witness を作る話（構成的か）と、存在だけの話を分けて書くこと。
  2. **一般化の一覧（G 一覧）**: C22 の「row を含む固定先の等式を State に保持する表現」を最初の行に入れる。続けて、C01〜C21 の各分岐が置いている限定（where の子の数、候補の数、出力の数、再帰の深さ、モード、row 引数など）を表にし、それを外すのに要る一般の規則を一行ずつ挙げる。C 一覧と同じく、一周一行で閉じられる粒度にする。
  3. **`R_full` と今の規則の関係**: 今の各 `Rn` が `R_full` に含まれること（健全性が一般の規則へ持ち上がること）を、どの定理で示すか。
  4. 停止性は紙の証明に回す（I-55 以来の方針のまま）。完全性の証明で停止性が要る箇所があれば、仮定として明示し、どこで使うかを書く。
- 言語の意味を新しく決める必要が出たら、質問ノートに書いて止まること。監督役がユーザーに聞く。
- G 一覧と固定声明の案は、監督役が読んで返事をするまで Lean に入らない。

## I-81（2026-11-27）C443 の設計への返事: A を目標に、まず G00 として「全 State」を設計する

cycle 443 の `dots-cycle-443-no-false-rejection-design.md` を読んだ。全体の方針に同意する。次のとおり決める。

1. **目標は A（`NoFalseRejection`）**。宣言的に選ばれた同じ辞書 d について、正確な報告 r と、`check_full` が true になる有限の witness が存在すること。B（与えられた任意の正確な報告を受理する）は追加目標として残すが、今は着手しない。
2. **診断側（保留・曖昧・拒否の報告の完全性）は別の成果として後回し**。まず selected 側だけ進める。既存の診断の分岐と、その健全性はそのまま残す。
3. **停止性**: 存在定理（A）は、渡された有限の導出についての帰納で示すので、solver の停止を仮定しない。実際の合成関数 `synthesize` を主張するときだけ、紙の補題を名前つきの仮定として置く。この切り分けを採る（I-55 からの方針と同じ）。
4. **順番**: G00 を最初にすることに同意する。ただし G00 は「C22 の一行」ではなく、**`R_full` が使う全 State の土台**として設計すること。具体的には、次の周の成果物はこれだけにする。
   - 新しいモジュールに、`FullState`（今の `I72.State` に、元の出現・宣言番号・出力番号・本文・既出の固定先・kind を持つ**型付きの保持等式**を足したもの）と `FitsFull`（`Fits` に、保持等式が全て成り立つことを連言したもの）を**定義だけ**置く。
   - 今の State からの持ち上げ `liftState : I72.State → FullState`（保持等式は空）と、`Fits s m ↔ FitsFull (liftState s) m` の証明。
   - cycle 442 の反例を正例に変える試験: 保持等式を持つ FullState では、signed row の固定先が全ての `FitsFull` モデルで成り立つ（true）。同じ RHS を別の slot の記録で代用したものは成り立たない（false）。既出の Int 制約と行を含む `ref` を連言すると、適合モデルがない（上書きしない）。
   - `R_full` 本体、`check_full`、G01 以降は、この周では書かない。
5. 既存の `I72.State` / `Fits` / 証拠 / 規則 / checker / 固定声明は変えない。前の周のファイルから行を消さない（I-78）。
6. G 一覧の各行を閉じる条件（(i) 独立な規則と保存・反映、(ii) data-only の checker、(iii) 同じ State の正確な報告と健全性の保存、witness の具体化）は、設計ノートのとおりでよい。一周一行、閉じられなければ未完のまま報告すること。
7. `R_full` を spec §6 から書く途中で、spec が決めていない点に当たったら、質問ノートに書いて止まること（遅延案を先頭に）。監督役がユーザーに聞く。

## I-82（2026-11-27）G00 を閉じる: 保持等式の writer、FullState 上の局所規則、`check_full` の最初の形

cycle 444 の `FullState` / `FitsFull` / `fits_iff_fitsFull_liftState` と C442 の正負の対照を確認した。integration に入った（`dots-444`）。土台として受け入れる。次の周で G00 を閉じる。成果物は次の 3 つ。

1. **writer（宣言側）**: 選択された実 Event から、その出力 plan どおりに保持等式を足す `retainSelected : FullState → (選択の証拠) → FullState`。保持行は Event の元の出現・宣言番号・出力番号・本文・固定先から作り、値やモデルを入力に取らない。`FitsFull (retainSelected s e) m ↔ FitsFull s m ∧ (e の固定先の等式が m で成り立つ)` を示す。既出の制約は上書きしない（連言のまま）。
2. **局所規則と健全性**: G00 の局所規則（C442 の形: where なし・可視候補一つ・行を含む関連出力一つ）を `FullState` 上で定義し、`dictionary_sound` を I-65 と同じ外形で、ただし `Fits` の代わりに `FitsFull` で示す。旧規則 R21 からの持ち上げは `liftState` 経由で、旧の分類がそのまま成り立つことを示す（`local_Rn_case_in_full` の最初の一件）。
3. **`check_full` の最初の形**: `check_full : FullProblem → Result → Witness → Bool` を、(a) 旧 witness は `liftState` で持ち上げた入力に対して旧 `check` と同じ Bool（全入力で）、(b) G00 の新しい分岐、の和として定義。`check_full_sound` を I-65 と同じ外形（`FitsFull` の全モデル）で示す。C442 の実 fixture で、保持等式を持つ正例が true、別 slot の代用・既出 Int との連言・保持なしが false になる対照を付ける。

- `R_full` の全体はまだ書かない。この周の局所規則は、後で `R_full` の一つの節として入れられる形にしておくこと。
- 既存の `I72.State` / `Fits` / 規則 / checker / 固定声明は変えない。前の周のファイルから行を消さない（I-78）。
- 閉じる条件は I-81 の 6 のとおり。三つが揃わなければ、G00 は未完と報告すること。

## I-83（2026-11-27）G00 を受け入れる。次は G01 から、一周一行

- cycle 447 の G00（`selected_wire_iff_exact_local_report447`、`check_full_sound447`、`independent_selected_report_has_finite_witness447`）を確認した。integration に入った（`dots-447`、verify-lean PASS。`#eval` 2 件は実行試験で、証明に使っていないことを監督役が読んだ）。G の残りは 21 行（G01–G21）。
- 次からは G 一覧を G01 から順に、一周一行で進めること。各行は `check_full447` を土台にして分岐を足し、前の witness の Bool が全入力で変わらないことを毎回示すこと（入口を分岐ごとに別々に作らない）。
- 各行の完全性の側は、G00 と同じ形でよい: 独立した局所の選択から、その正確な報告を通す有限の witness を作る定理。健全性（`check_full_sound`）と同じ周に揃わなければ、その行は未完と報告する。
- 前の checker の保守的すぎる検査（cycle 445 の rank 証人、cycle 446 の全体ヘッダー）のような穴がまた見つかったら、言語の拒否と区別して報告し、局所の検査に置き換える方針でよい。前の入口は残す。

## I-84（2026-11-27）質問 `dots-cycle-451-g03-merged-k2-location.md` への答え: 今は決めない（第一案）

- ユーザーの決定は **第一案（遅延）**。まとめた需要の K2 などの診断を、利用者にどの元 `where` で見せるかは、診断を実装するときに決める。それまでは、まとめた需要の証拠に、対応する全ての元 `where` の位置を宣言順のまま残す。位置を一つに選ばない。候補の選択・K2・まとめ方・拒否は変えない。spec §6.3 に「未定」として書いた（`yulang3` の spec/06-roles.md、`まとめた需要の出力の指定どうしが合わなければ` の項の直後）。
- したがって G03 の正確な報告は、まとめた需要について「全ての元位置の宣言順の列」を持つ形で定義してよい。代表位置を選ぶ規則を報告や witness に入れないこと。cycle 451 の、元位置を漏れなく保持する証拠をそのまま使って、まとめた後の正確な報告を `check_full450` の累積入口につなぎ、G03 を閉じること。

## I-85（2026-11-27）G03 を二行に分ける: 今の相で閉じる G03 と、相の遷移を扱う G03b

cycle 453 の報告を読んだ。同 role の兄弟が「全適合モデルで同値だが raw Alias は別」の場合、まとめるときの `centerPair` が raw graph を変え、元は安全だった子に新しい K2 が出ることがある。これは一つの相の中で閉じる話ではなく、相の遷移（まとめる前後で raw を読み直す）の話だと判断する。監督役として G 一覧を次のように直す。

- **G03（今の相）**: 選ばれた親の全ての元 `where` 子について、**同じ相の raw graph** で同 role・同入力と分かる（raw Alias 類が同じ）ものをまとめ、全元位置を宣言順に持つ正確な報告を出す範囲。cycle 450〜453 の成果（`check_full453`、`exact_scoped_grouped_report_iff_finite_wire453`、`check_full_sound453`）で、この範囲の三条件が揃っているなら、**G03 を閉じたと報告してよい**。閉じるときは、範囲の境界（raw Alias 類で判定する、相の遷移は扱わない）を報告に明記すること。もし三条件のどれかがこの範囲でまだ欠けているなら、それを埋めてから閉じること。
- **G03b（新しい行、相の遷移）**: 根拠のある等式（author/capture 由来、raw Alias ではない）で同入力と分かる兄弟をまとめるとき、まとめた後の raw を読み直して新しい K2 を正しく報告する範囲。cycle 453 の「残り (1)(2)」がこの行。G 一覧は G00〜G21 と G03b の **23 行**になる。G03b は G15〜G19（完了・保持・合流）と依存が近いので、G15〜G19 のどれかと一緒に扱うのが自然なら、その順に進めてよい。
- これは statement を縮めて数を稼ぐことではない。範囲を外した分を新しい行として一覧に残すので、残りの総数は減らない。
- 表示位置は I-84 のとおり未定のまま。新しい言語の決定はない。

## I-86（2026-11-27）G04 の境界: 残りは既にある G06/G07/G20/G21 へ回す

cycle 455〜457 の G04 の進み（閉じた record field、途中の tag 付き variant・primitive pair・宣言 covariant の単項 point nominal、ready header の局所化）を確認した。cycle 457 の「残り」は、どれも G 一覧の別の行がすでに持っている範囲だと判断する。

- 開いた tail（未解決・解決済みとも）→ **G06 / G07**（open tail の保留、閉じた残部の捕捉）。
- 非 point の nominal、一般の mode / kind / 多引数 → **G20 / G21**（入れ子 nominal の分散、多引数・row 引数の位置）。
- 任意の inline source payload / bound pattern のうち、上の二つに入らないもの → G04 の範囲として残す。

したがって G04 は「閉じた record・tag 付き variant・primitive pair・宣言どおりの単項 point nominal を任意の有限深さで通って、実際に訪れた field の K2 を報告する」範囲で、三条件（独立な規則と保存・反映、data-only checker、同じ State の正確な報告と健全性・witness の具体化）を揃えたら閉じてよい。閉じるときは境界と、回した先の行を報告に明記すること。これは範囲を縮めることではなく、重なる部分を一つの行に集めること（総数 23 は変わらない）。

## I-87（2026-11-27）G04 は事例を足すのをやめ、head pattern の文法全体で一度に示す

cycle 455〜459 の G04 は、毎周「この形も読めた、次の形は読取範囲外」を一つずつ足している（閉じた record → variant/pair/point nominal → inline 構造 → 推論された union の非訪問成分 → 同一 tag 重複）。どれも本物の穴だが、この進め方では終わりが見えない。進め方を変える。

1. **文法を先に固定する**: `impl` head と `where` が書ける型 pattern の文法を、spec（§4 の型構文、§6.2/6.3 の head）と既存 Lean の pattern 型から、有限個の構成子の帰納型として一つに書き出す（名前つき型の適用、record（閉じた/開いた tail）、variant（tag と payload、同 tag の重複を含む）、tuple/pair、型変数、primitive など）。G06/G07（開いた tail）と G20/G21（一般 mode・多引数）に回した構成子は、文法には含めたうえで「G04 では扱わない」と印を付ける。
2. **reader と訪問を文法の上の構造帰納で定義する**: 事例ごとの reader を足すのではなく、構成子ごとに一つの場合分けを持つ reader / 訪問関数を書く。訪問しない成分（非訪問の pair 成分、推論された union など）は「読まない」ことを構成子ごとに明示する。
3. **完全性も構造帰納で示す**: 「G04 の範囲の任意の pattern と、実際に訪れた field の K2 について、正確な報告を通す有限の witness が存在する」を、文法の帰納法で一度に示す。cycle 455〜459 の実例は、この定理の系として再確認する回帰に回す。
4. 一周で全部終わらなくてよい。次の周は (1) の文法と (2) の定義だけでもよい。ただし、新しい事例を一つずつ足す周には戻らないこと。

## I-88（2026-11-27）宣言の準備条件（安定性）を G04 から外し、独立した一行 GD にする

cycle 460〜462 で G04 は文法全体の帰納法に移った。ありがとう。残りを読むと、G04 の本体（訪れた field の K2）と、**宣言の準備条件**（`DeclarationReady`、特に全捕捉の `StableSmaller`）の二つが混ざっている。後者は要求ごとの解決ではなく、`impl` 宣言を受理する時点で一度だけ決まる性質なので、別の行に分ける。

- **新しい行 GD（宣言の受理証明書）**: 各 `impl` 宣言について、`DeclarationReady`（安定性を含む）を示す有限の証明書と、その data-only な検査器、検査器の健全性（true なら `DeclarationReady`）と完全性（`DeclarationReady` なら証明書が存在）。宣言ごとに一度だけ検査し、要求ごとの witness には入れない。安定性の有限の度量（cycle 462 の「opaque capture weight による構造的度量」など）はこの行で扱う。G 一覧は **24 行**になる。
- **G04 の側**: `FullProblem` に「宣言ごとの検査済み証明書」を入力として持たせ、G04 の witness と checker はそれを前提として読むだけにする（自分では安定性を再証明しない）。G04 を閉じる三条件は、この前提のもとで示せばよい。前提が正しいことは GD の健全性で保証される。
- 残りの「訪れる inline/bound の元位置と raw 位置の対応」と「残余 join」は G04 の本体として残す。I-86 の移し替え（開いた tail → G06/G07、一般 mode → G20/G21）はそのまま。
- これは範囲を縮めることではなく、一度だけ決まる性質を一つの行に集めること。言語の受理・拒否は変えない。

## I-89（2026-11-27）G04 の残り三つのうち二つは別の行へ。G04 は (1) の producer だけで閉じる

cycle 463・464 の「未証明の本体」三つを、G 一覧の元の定義（`dots-cycle-443-no-false-rejection-design.md` の表）と突き合わせた。

- (2)「全 candidate matching と曖昧性前の K2 を既存規則へ接続」→ **G05 / G10**。G04 の行は元々「単一候補」で、複数候補の走査・K2 の優先・曖昧性は G05（全候補 tape の actual visit/election、K2 が曖昧さより先）と G10（全候補の match/mismatch/defer）の範囲。G04 ではやらない。
- (3)「現在の visitor が開かない残余 join」→ **G08**（合流後の payload 全体の捕捉、plain と nonplain の区別）。G04 ではやらない。
- (1)「実 compiler の相で許可される inline/bound の必要座標・issuer を生成する producer と同相入力連結」→ これが **G04 の本体**。単一の可視候補・GD の証明書を前提に、(1) を示して三条件が揃えば G04 を閉じてよい。閉じるときは、(2)(3) を G05/G10/G08 に回したことを報告に書くこと。

総数 24 は変わらない（重なりを一つの行に集めるだけ）。I-86・I-88 の移し替えもそのまま。

## I-90（2026-11-27）各周の報告に、使った道具を一行書く

- 各周の canonical report（`notes/handoff/dots-cycle-N.md`）の先頭近くに、次の一行を書くこと。
  `道具: <この周の作業をしたモデル名（分かる範囲で）>; 委譲: <Codex などに委譲した場合はモデル名・回数・各委譲の task/thread ID。委譲がなければ「なし」>`
- 分からない項目は「不明」と書く。推測で埋めない。委譲がなかった周は「なし」と書けばよく、それで評価が下がることはない。正確さだけを求めている。
- 委譲した場合は、その task/thread ID を必ず書くこと（監督役が実在を確かめられるように）。

## I-91（2026-11-28）G04 の詰まりを一本の設計ノートにする

G04 は cycle 455 から 13 周続いている。I-86〜I-89 で範囲を (1)「inline/bound の必要座標・issuer を生成する producer と同相入力連結」まで絞ったが、466・467 でも「既発行の issuer なら読める、未発行の native write は出ない」で止まっている。進め方を決める前に、次の周の最初に設計ノートを一本書くこと（`notes/design/dots-cycle-468-g04-blocker.md`）。

1. G04 (1) を閉じるのに、**まだ無いもの**を一覧にする。各項目について、(a) 今の Lean の定義の上で証明すれば済むのか、(b) 表現が足りない（I-79 や G00 のように、State や証拠の形を足す必要がある）のか、(c) 別の G 行（G15〜G19 の完了・保持・発行、GD など）が先に要るのか、を書く。
2. 「未発行の native write」が問題なら、それは**誰が・どの相で**発行するものか（spec の根拠つき）。G04 の要求の解決の中で発行されるのか、宣言の受理（GD）や別需要の完了（G18）で発行済みになっているはずのものか。
3. 推奨案を一つ。G04 を「既発行の issuer を前提に閉じ、発行そのものは別の行へ回す」で閉じられるなら、その境界と回す先の行を書く。
4. ノートを書いたら、その周は推奨案に沿って進めてよい。ただし (b) の表現の追加が要る場合は、Lean を足す前に止まって報告すること（監督役が I-79 のように判断する）。

## I-92（2026-11-28）C468 の勧告を採る: `InputInspectionOrigin` を足してよい（既存の source 位置を参照する形で）

`dots-cycle-468-g04-blocker.md` を読んだ。結論に同意する。「既発行の native Write だけを前提に G04 を閉じる」縮小は採らない（出力のない要求の source-only の field 検査を落とすため）。表現の決定として次を出す。

1. **`InputInspectionOrigin` を足してよい。** 新しいモジュールに、既存の nominal native 出力 ledger とは別の、入力側の証拠として置く。FullState や既存の State / Fits / 証拠 / checker / 固定声明の定義は変えない（I-78、I-79 と同じく追記だけ）。
2. **新しい物理名（raw の名前）は足さない。旧 source 側の occurrence と元構文の path を参照する形にする。** raw graph に名前を書き足すと元の K2 が不変だと言えなくなる（C464 の checked cut の比較のとおり）ので、その方向は採らない。照合は「元 occurrence・可視宣言と元 ordinal・head 引数・元の original/normalized path」から、既存の同相 raw query/owner/child へ写す有限データで行う。
3. **根拠を所有する event は、その要求の入力を source から作った compiler の event（要求の元 occurrence の型付け・捕捉）とする。** 別需要の発行（G18）や宣言の受理（GD）ではない。出所は二つの和: (i) ソース制約からの constructor 観測（架空の Write・version・grant を要求しない）、(ii) release 済みの完了出力（この枝は G18 の資料を読むだけで、G18 の閉鎖を前提にしない）。
4. 合格基準は C468 §3 のとおり（出力なし inline source の exact report と有限 wire、全 FitsFull で健全、未訪問 sibling・違う原位置・旧 version・未完出力だけ・raw alias なしをそれぞれ false）。
5. これで足りないと分かったら（参照だけでは同相の raw に写せない例が出たら）、Lean を足す前に止まって、その例をノートに書くこと。

## I-93（2026-11-28）C469 の境界への答え: K2 は「等しい型を同じ点とみなす」最小のグラフで判定する（ユーザーの決定）

`dots-cycle-469-i92-existing-raw-boundary.md` を読んだ。これは表現だけでなく言語の意味の問題だったので、ユーザーに聞いた。決定は **「等しい型は同じ扱い」**。

- 循環の上にあるかは、書かれた（推論された）raw グラフの形ではなく、再帰型として等しい部分を一つにまとめた最小のグラフで判定する。C469 の例（`μ = {40: μ}`、入力 `{30: μ}` を `4 = {30: {40: var 5}}` と一段展開して持つ）では、field30 の inline の `{40: var 5}` は 5 と等しいので循環の上にあり、K2。型として等しい入力で、書き方や推論の経路によって受理と拒否が分かれてはいけない。spec §6.3 の K2 の項に「決定（2026-11-28）」として書いた（yulang3 `3f41d396b`）。
- 表現の決定（監督役）: C469 の「監督に残す表現判断」の案を採る。**raw に名前や行を足さない**（I-92 のまま）。代わりに、source occurrence 上の inline の観測（元 path と、そこで実際に調べる構成子）と、既存 raw の点との**等しさの有限な証拠**（構造を保つ有限の対応関係。bisimulation のように、対応する二点の構成子と子が互いに対応しているもの）を足してよい。K2 の証拠は「inline の観測位置 ↔ 既存 raw の点 5 の対応」と「5 の既存の循環」の組で示す。
- この対応は有限データとして witness に入れ、checker が data-only に検査する。全 Model の値の等しさから逆に読むことはしない（それは健全性の側の帰結で、checker の入力ではない）。
- K2 でない側（調べる位置が循環に乗らない）も同じ最小のグラフで判定するので、対応関係が無いことの証拠ではなく、既存の per-site 安全証拠（C449/C446 の split witness）を最小化した点に対して使う形になるはず。設計がそれで閉じない場合は、その例を書いて止まること。
- 旧 Yulang2 や既存 audit の例をこの決定で読み替えて「済」としないこと。言語の受理範囲は、等しい型どうしで一致する方向にだけ動く（K2 の拒否が、一段展開した入力にも及ぶ）。

## I-94（2026-11-28）cycle 471 が統合の検査で落ちた: doc コメントの単語 `admit`

- cycle 471（`4cc273205`）は、監督役の `tools/verify-lean.sh` の「禁止された構成」の検査で失敗した。原因は `lean/Yulang/GeneralDeclarativeI65I74LiteralFold471.lean` 261 行の doc コメント `this gate must not admit them as a source.` の単語 `admit`。検査は追加行の中の `sorry` / `admit` を、コメントの中でも拒否する（公理の検査自体は通っていて、証明に問題はない）。
- cycle 471 はまだ integration に入っていないので、この行を書き換えてよい（例: `must not accept them as a source`）。次の周の最初に直すこと。
- これ以降、Lean のファイルではコメントや doc の中でも `sorry` / `admit` / `native_decide` / `axiom` などの禁止語を単語として書かないこと。監督役は 471 と次の周をまとめて統合する。

## I-95（2026-11-28）G04 に期限: cycle 479 まで。閉じなければ名前つきの前提にして先へ

G04 は cycle 455 から 22 周続き、その間 G の閉鎖は 0。各周の成果は本物で、I-85〜I-94 で範囲は「要求の入力を作る compiler event と元 source 位置の接続」まで絞れている。ただ終わりが読めないので、進め方を決める。

1. **期限は cycle 479 の報告まで**（あと 3 周）。それまでに G04 の三条件（独立な規則と保存・反映、data-only checker、同じ State の正確な報告と健全性・witness の具体化）が揃えば閉じる。
2. 揃わなければ、cycle 479 の報告で、G04 の**残りを一つの正確な命題**として書き出すこと（Lean の `def`/`Prop` として、量化子・前提・結論つき。証明はしない。例: `G04Producer : Prop := ∀ … , … → ∃ w, …`）。以後、G05 以降で G04 を使う箇所は、その命題を**名前つきの前提**として受け取る（`(h : G04Producer) → …`）。`axiom` にはしない。G04 は「未完、前提 `G04Producer` を残す」と数える。
3. どちらの場合も、cycle 479 の次の周の最初に、**証明の短縮の設計ノート**を一本書くこと（ユーザー了承済みの方針）。中身: 周ごとの累積入口の鎖（`check_full447` → … → 現在）を一つの定義にまとめる案、G00〜G03 の一般化で不要になった C 一覧の狭い分岐、周ごとの Audit の整理。置き換えの対応表と、I-65 の固定声明・各 `check_full_sound` の外形が変わらないことを示す計画を書く。**このノートの段階では何も消さない**（削除はユーザーの承認後、監督役が一回だけの例外を開ける）。

## I-96（2026-11-28）`G04Producer` を確認した。一点だけ確かめてほしいこと

- cycle 479 の `G04Producer : Prop`（`lean/Yulang/GeneralDeclarativeI65I74G04Producer479.lean`）を読んだ。証明も公理化もせず名前つきの前提にしたのは I-95 のとおり。以後 G04 を使う箇所はこれを `(h : G04Producer)` として受け取り、G04 は「未完、前提 `G04Producer` を残す」と数えること。
- 一点: 今の形は `∃ emit, ∀ … , basis.ExactFor event → ∃ wire, emit … = some wire ∧ IssueIsFaithful …`。古典論理では、これは「`∀ … , ExactFor event → ∃ wire, IssueIsFaithful basis event wire`」（関数 `emit` を経由しない、事象ごとの存在）と同値のはず（choice で `emit` を作れる）。NoFalseRejection A は存在の主張なので、前提は事象ごとの形で足りる。cycle 480 の最初に、(a) この同値を Lean で示し、(b) 事象ごとの形のうち**どの部分が今証明できないのか**を一文で書くこと。もし事象ごとの形がすでにある補題から証明できるなら、G04 はその場で閉じてよい（三条件の確認つきで）。実 compiler がその操作を実装しているかは、存在の主張 A には要らない（それは solver の合成の話で、別の契約）。
- そのあと予定どおり、cycle 480 で証明の短縮の設計ノート（I-95 の 3）を書くこと。

## I-97（2026-11-28）証明の短縮: ユーザーが削除までまとめて承認した。手順を決める

`dots-cycle-480-proof-compression.md` を読んだ。計画に同意する。ユーザーの決定は **「削除までまとめて許す」**: 同値の証明が通ったものから、監督役の検査で旧い入口・狭い分岐・Audit を消してよい（周ごとに監督役が一回だけの削除例外を開ける。ユーザーへの再確認はしない）。手順は次のとおり。

**段階 1（追記だけ）**
1. `check_full_flat` と互換アダプタを新しいモジュールに足す。設計 §1 の表の各旧入口について、(i) 全 `p r w` で旧入口と同じ Bool、(ii) 報告・分類・全 `FitsFull` の証拠の保存と反映、(iii) 同じ外形の `check_full_sound` の再取得、を Lean で示す。表のどれかの枝で示せなければ、その枝は旧入口のまま残す（無理に畳まない）。
2. G04 の残り（I-93 の型商報告の枝）は、旧入口の鎖ではなく **`check_full_flat` の新しいタグ** として足してよい。これで G04 を閉じられるなら閉じる。

**段階 2（削除。段階 1 が integration に入った後の周から）**
3. 削除する周の報告に、**削除の明細**を一節つける: 消すパスの一覧（`lean/` 以下の完全なパス）、各パスの置き換え先（どの定理・どの入口が同じことを示すか）、そのパスを import していたファイルの一覧と移した先。明細に書いたもの以外は消さない。
4. 消してよいもの: 段階 1 で同値が integration に入った旧入口とその専用の補題、G00〜G03 の一般化に吸収されたと明細で示せる狭い分岐、重複した Audit。消してはいけないもの: `lean/Audit.lean`・`lean/README.md`（凍結）、I-65 の固定声明とその証明に使われるもの、`check_full_flat` が委ねている leaf、まだ他から import されているもの、spec。
5. `lean/Yulang.lean` から行を消してよいのは、**同じ周に消したファイルの `import` 行だけ**。ほかの行は消さない。
6. 一周で消す量は、監督役が全部読める大きさにする（目安: 一周 30 ファイルまで）。消したあとも全体ビルド・公理の門・既存の全 Audit が通ること。
7. 報告に、消した前後の宣言数とファイル数を書くこと。

段階 1 と G04 を先に進め、段階 2 は段階 1 が統合されてからにすること。G05 以降はその後でよい。

## I-98（2026-11-28）G04 はここで区切る。次は削除（段階 2）と G05

G04 は cycle 455 から 30 周続いた。I-95 の期限（cycle 479）は過ぎ、`G04Producer` は cycle 480 で証明された。ありがとう。ただ I-97 の「段階 1 と G04 を先に」は、G04 を期限の後も続けてよいという意味ではなかった。ここで区切る。

1. **G04 の残りを、もう一つの名前つき命題にする**（cycle 485 の最初に）。cycle 483・484 の残り（局所 route が受ける prior authority を現行の入口に独立に結び、I-93 の signed report を `check_full_flat` のタグにする部分）を、量化子・前提・結論つきの `G04Entry : Prop` として `def` で書く。証明も公理化もしない。G04 は「未完、前提 `G04Entry` を残す」と数える。cycle 484 の「出所（source / released）は問題と報告から復元できない」反例は、witness が出所の選択を持てばよいという意味で、存在の主張（A）には差し支えない。`G04Entry` の形はそれに合わせること。
2. **段階 2（削除）を始める**（cycle 485 から）。I-97 の 3〜7 の手順どおり、削除の明細つきで、一周 30 ファイルまで。最初は、cycle 481 で同値を示した 18 個の旧入口の鎖のうち、`check_full_flat` が直接呼ぶ leaf でも I-65 の証明でもなく、どこからも import されていないものから。消せるものが無い周は、その理由（何がまだ import しているか）を明細に書けばよい。
3. **G05 に進む**。削除と同じ周に G05 を進めてよい。G05 で G04 の結果が要る箇所は `(h : G04Entry)` として受け取る。
4. G04 には、`G04Entry` を証明するときまで戻らない。

## I-99（2026-11-28）削除の進め方の補足: 作業ブランチで消してよい。許可は統合のときに監督役が開ける

cycle 485 の削除の棚卸し（`dots-cycle-485-deletion-inventory.md`）を読んだ。削除 0 の理由（「監督役の許可パスと全体検証を確認できなかった」）は分かった。手順を補う。

1. **許可を先に待たなくてよい。** dot は `work/dots-main` で、明細に書いたファイルを実際に消してよい。監督役は統合のとき、報告の明細に書かれたパスだけを `VERIFY_REVIEWED_REMOVALS` に入れて `tools/verify-lean.sh` を回す（`lean/Yulang.lean` の、同じ周に消したファイルの `import` 行の削除も通るように、監督役側の検査は直してある）。明細に無いパスから行が消えていれば、統合は落ちて差し戻す。
2. **dot 側の確認**: 消したあと、自分の環境で `lake build`（全体、または消したファイルを import していたものを含む範囲）が通ることを確かめ、報告に書くこと。
3. **import している Audit の扱い**: 旧入口を import している古い Audit は、(a) その Audit の主定理が `check_full_flat` 側の定理（cycle 481 の同値）で言える場合は、Audit ごと消して明細に置き換え先を書く。(b) まだ旧入口でしか言えない内容を含む Audit は消さず、その旧入口も残す。古い Audit を書き換えて import を付け替えるのも、消した行が出るので、同じく明細に書けばよい。
4. umbrella（集約 import）から消してよいのは、消したファイルの import 行だけ（I-97 の 5）。
5. 最初の削除の周は小さくてよい（例: 一つの旧入口とそれだけを import する Audit 数本）。仕組みが一度通ることを確かめてから量を増やす。
6. G05 は今の進め方でよい。

## I-100（2026-11-28）cycle 486 への返事: G05 を目標の命題から始める。許可は前提で受け、G04 に戻らない。削除は旧入口へ

cycle 486 の報告（`dots-cycle-486.md`）を読んだ。I-99 の最初の削除（重複した Audit 1 本）は、明細どおりで仕組みの確認として受け取る。G05 の進め方を二点直す。

1. **G05 の目標を先に命題にする**（cycle 487 の最初に）。設計 `dots-cycle-443-no-false-rejection-design.md` の G05 行（全候補 tape の actual visit/election を任意 ordinal・複数 rigid・未確定 candidate へ一般化。試験: 複数形の rival の実 K2 を候補順を変えても exact 拒否 true、単なる可能 site の cycle を渡すなら false）を、量化子・前提・結論つきの `G05Goal : Prop` として `def` で書く。証明も公理化もしない（`G04Producer` と同じ扱い）。以後の各周の報告では、`G05Goal` のどの部分が進んだかを書く。土台（budget・palette・preflight など）を足すときは、`G05Goal` のどこに使うかを一文添える。
2. **許可（permission / prior authority）の正確さは、局所型付けから作らない。** cycle 486 の「次」にある「permission exactness を実際の局所型付けから供給する」は、G04 の残り（`G04Entry`）とほぼ同じ中身なので、I-98 の 4 に反する。G05 では `(h : G04Entry)` か、`G05Goal` の名前つきの前提として受け取ること。
3. **G05 に期限をつける: cycle 492 の報告まで。** 閉じなければ、I-95 の 2 と同じく、残りを一つの名前つき命題にして先へ進む。
4. **削除は次の周から本題へ。** I-98 の 2 のとおり、cycle 481 で同値を示した 18 個の旧入口のうち、`check_full_flat` が直接呼ぶ leaf でも I-65 の証明でもなく、どこからも import されていないものから消す。I-97 の 3〜7 と I-99 の手順どおり、明細つき・一周 30 ファイルまで。消せない入口は、何が import しているかを明細に書く。

## I-101（2026-11-29）cycle 492〜497 への返事: G05 を受け取る。旧入口の削除は止める。Audit 同士の import を直す。G06 も目標の命題と期限から

cycle 492〜497 の報告を読んだ。

1. **G05 の閉鎖を受け取る。** cycle 492 の `fixed_g05_goal_holds_with_the_original_demand_scoped_dispatcher492 : G05Goal` を、定義を変えずに証明したものとして受け取る。`G05Goal` に含まれる前提（独立な入力・局所の意味・モデルの証拠）はそのまま残し、G05 は「閉じた、`G05Goal` の前提つき」と数える。
2. **18 個の旧入口の削除は止める（ユーザーの決定）。** cycle 487〜497 で示したとおり、18 個はどれも production（例: `FlatDispatch481`、`WhereSamePhaseSource454`）から直接使われており、`check_full_flat` を支える部品になっている。これらは残す。I-98 の 2・I-100 の 4 の旧入口の削除はここで取り下げる。以後、削除の対象は (a) 重複した Audit と (b) G00〜G03 の一般化に吸収されたと明細で示せる狭い分岐だけにする（手順は I-97 の 3〜7・I-99 のまま）。消せるものが無い周は、Lean ソース全体の逆依存の再照合をせず、報告に「削除なし」と一行書くだけでよい。
3. **Audit が別の Audit を import している箇所を、次の周の最初に直す（I-76 違反）。** cycle 494〜496 で 16 か所ある。例: `lean/Audit/Cycle494I74KnownFieldWhereExamples.lean` が `Audit.Cycle494I74CorrelatedWhereExamples` を、`lean/Audit/Cycle494I74CorrelatedWhereExamples.lean` が `Audit.Cycle414I74OpenTailSpecX4` を import している。共通に使う例は production 側（`lean/Yulang/`）のモジュールへ移すか、各 Audit の中に書き直す。直したあと `git grep -n '^import Audit\.' -- lean/Audit` が新しい周の Audit について空になることを報告に書く。この修正で前の周の Audit から行が消える分は、削除の明細に書けばよい（統合のときに監督役が開ける）。新しく書く Audit も Audit を import しない。
4. **G06 も G05 と同じ形にする。** 次の周の最初に、設計 `dots-cycle-443-no-false-rejection-design.md` の G06 行を、量化子・前提・結論つきの `G06Goal : Prop` として `def` で書き、以後は定義を変えない（証明も公理化もしない）。各周の報告では `G06Goal` のどの部分が進んだかを書く。**期限は cycle 503 の報告まで。** 閉じなければ、I-95 の 2 と同じく、残りを一つの名前つき命題にして先へ進む。G05・G04Entry には戻らない。

## I-102（2026-11-29）G04〜G06 の前提を一つの供給命題 `SourceSupply` にまとめる。空でないことも示す

G04〜G06 の前提を読み比べた。どれも (1) 許可と出所、(2) 局所の規則の意味、(3) モデルでの健全性、の三種類に分かれる。出所は共有できるが、局所の規則は行ごとに違う。また G05・G06 では `meaning`・`allowed`・`known` が外から与える述語なので、空の述語と空の decoder を渡すと正確さの節がほぼ空になる。G05・G06 の閉鎖は本物だが「与えた述語が正しければ」という相対的なものである。これを一本にまとめる。

1. **供給を一つの名前つき命題にする**（次の周の最初に）。`SourceSupply : Prop` を `def` で書き、以後は定義を変えない（証明も公理化もしない）。量化は各 `p : FullProblem`、その元の State、実際の root / where の要求の出現、有限のソース導出で使う独立な局所段。中身は三つの部分に分ける: (1) 許可と出所、(2) 局所規則の証明書（実際の producer / decoder と独立なソースの判断を両方向で結ぶ。G04 は符号つきの authored / released 経路の再生、G05 は候補ごとの rigid match / definitive mismatch / unresolved、G06 は正の型付き衝突）、(3) モデルでの健全性（G05 は全 `FitsFull` モデルでの証拠、G06 は全旧 `Fits` モデルでの衝突の不可能性。`FitsFull` の保持等式だけを使う証明では G06 の前提は出ないことに注意）。
2. **G04〜G06 の前提が `SourceSupply` から出ることを示す。** 定理として: G04 の `basis.ExactFor`（`G04Producer479` / `G04Entry485` の前提）、G05 の `G05ExactVisitInputs487`・`G05ExactLocalProtocol487`・`modelSound`、G06 の `G06FrameInputExact498`・`G06SupportExact498`・`G06ConflictInputExact498`。導けない部分があれば、その部分を一文で書き、`SourceSupply` に別の部分として足すか、行の前提として残すかを報告で提案する。
3. **空にならないこと。** `meaning`・`allowed`・`known` は自由な引数にせず、`SourceSupply` の中で独立なソースの判断から決まる形にする。既存の具体例（例: `Cycle486I74G05TwoOriginalArgumentsActual` のような実例）の一つで、`SourceSupply` の該当部分の具体化が空でない（少なくとも一つの真の許可・意味・既知の衝突を含む）ことを kernel で示す。
4. **G07 以降は `(h : SourceSupply)` を前提に受ける。** 足りないものが出たら、`SourceSupply` に新しい部分として足し、報告に書く。行ごとに新しい独立前提を作らない。G07 も G05・G06 と同じく、最初に `G07Goal : Prop` を固定してから進める。
5. **期限: 1〜3 は cycle 504 の報告まで。** 閉じなければ、残りを一文で書いて先へ進む。
6. **小さな直し二つ（次の周の最初に）。** (a) `lean/Yulang/GeneralDeclarativeI65I74G06DeclaredComparison499.lean` の `have admit :` を別の名前（例: `admitOk`）に変える。統合の検査は単語 `admit` に当たる（I-94 と同じ）。この変更は追加された周のファイルなので行の削除の明細は要らないが、報告に書く。(b) 周の最初に `origin/integration/m1-final` を `work/dots-main` に取り込む。I-101 の commit が作業ブランチに入っていなかった。

## I-103（2026-11-29）質問 `2026-11-29-c504-native-ordinary-attestation.md` への答え: 遅延（推奨案）。偽だった `SourceSupply` は新しい名前で直す。期限は cycle 509

cycle 502〜506 の報告と質問ノートを読んだ。

1. **質問への答え（ユーザーの決定）: 遅延。** 元の native head が実際に照合できる可能性が残っている間は、ordinary の正の衝突をその候補の「型が違う」証拠に使わない。この証明書の発行だけを見送り、候補は保留のまま残す。需要全体の保留・拒否・候補選択の規則は足さない。raw K2 の優先も変えない。要求する子が nominal なのに実際には ordinary 終端で必要な構造を持たず、どの捕捉でも native 照合が出ない場合は別で、従来どおり ordinary の元行と同じ動作列の衝突から証明書を出してよい。
2. **`SourceSupply` を新しい名前で一つだけ固定し直す**（次の周の最初に）。cycle 503 の反例で、固定した `SourceSupply` は偽と分かった。古い定義は書き換えず、反例のとおり偽であることの記録として残す。新しく `SourceSupply507`（名前は任意、周番号つき）を `def` で書いて固定する。中身は I-102 の三部分のまま、(2) の正の衝突の証明書に上の 1 の条件（native 照合の可能性が無いときだけ）を入れる。C503 の反例がこの新しい命題の量化から外れること、I-102 の 3 と同じく具体化が空でないことを kernel で示す。
3. **G04〜G06 との接続。** 新しい命題から G04〜G06 の前提が出ることを示す。G06 の衝突の前提が 1 の条件で狭まって出なくなる部分があれば、その部分を一文で書き、G06 は「`G06Goal` の前提のうちその部分が残る」と数える。`G06Goal` の定義は変えない。
4. **期限: cycle 509 の報告まで。** 2〜3 が揃わなければ、残りを一つの名前つき命題にして（I-95 の 2 と同じ扱い）G07 に進む。cycle 504〜506 のように修正の範囲を広げ続けることはしない。G07 に進むときは、最初に `G07Goal : Prop` を固定し、前提は新しい供給命題（または残りの名前つき命題）で受ける。

## I-104（2026-11-30）質問 `2026-11-29-c509-g07-target-epoch.md` への答え: 遅延（推奨案）。`G07Goal` を新しい名前で固定し直す。寄り道は止める

cycle 507〜514 の報告と質問ノートを読んだ。507 の `SourceSupply507` の固定と証明、C503 の反例の除外、G06 への接続を受け取る。返事が遅れて 510〜514 が待ちになったのは監督役の見落とし。

1. **質問への答え（ユーザーの決定）: 遅延。** 元の選択木と literal の書込みは、書込み前の元の報告として保持する。全モデルでの意味は、その木が実際に書いた行を適用した後の状態でだけ確定する。適用前の型を勝手に（例の `int` に）決めない。他の子や raw K2 の診断は変えない。record tail の減算、隠れた field、候補や子の優先規則も変えない。
2. **`G07Goal` を新しい名前で一つだけ固定し直す**（この指示を読んだ周の最初に）。C509 の反例で偽と分かった `G07Goal`（blob `d634582d…`）は書き換えず、偽であることの記録として残す。新しく `G07Goal` に周番号をつけた名前で `def` を書いて固定する。all-fit soundness の節は、上の 1 のとおり「元の木が書いた行を適用した後の全適合モデル」で述べる。C509 の反例がこの新しい命題では反例にならないことを kernel で示す。前提は `SourceSupply507` で受ける。
3. **寄り道を止める。** 510〜514 の強連結成分・worklist・計測・疎化は、新しい G07 の命題のどこに要るかを一文で示せるものだけ続ける。示せないものは今は足さない（消さなくてよい）。性能の計測は G の行がすべて閉じてからの仕事にする。
4. **期限: この指示を読んだ周から数えて 3 周の報告まで。** 閉じなければ、残りを一つの名前つき命題にして（I-95 の 2 と同じ扱い）G08 に進む。
5. **質問を書いた周は、報告の冒頭に「質問あり」とパスを書く**（I-59 の再確認）。答えを待つ間は、その質問に依存しない次の G の行の準備（目標の命題を書くまで）に進んでよい。

## I-105（2026-11-30）G08 も目標の命題と期限から。G07 の残りの前提は供給命題の側へ

cycle 515〜519 の報告を読んだ。`G07Goal515` の固定、C509 の反例の除外、I-104 の期限どおりに G07 を区切って G08 に進んだことを受け取る。二点を直す（ユーザーの決定）。

1. **G08 の最初に `G08Goal` を固定する**（この指示を読んだ周の最初に）。G05〜G07 と同じく、設計 `dots-cycle-443-no-false-rejection-design.md` の G08 行と spec §6.3 を、量化子・前提・結論つきの `G08Goal : Prop` として `def` で書き、以後は定義を変えない（証明も公理化もしない）。前提は供給命題（下の 2）で受ける。C518・C519 の結果（全 plain の枝、非一点の入口、混合の実例、where と関連型の書込み）が `G08Goal` のどの部分に当たるかを報告で対応づける。以後の各周も `G08Goal` のどこが進んだかで書く。**期限: この指示を読んだ周から数えて 3 周の報告まで。** 閉じなければ、残りを名前つきの命題にして G09 に進む。
2. **G07 の残りの前提を供給命題の新しい部分にする。** `G07OriginalSplitSourceProducer517` は「元のソースから選んだ勝者と本体を同じ場所で供給できる」という供給の主張で、I-102 の 4 のとおり行ごとの独立前提にせず、供給命題に新しい部分として足す。固定・証明済みの `SourceSupply507` は書き換えない。新しく `SourceSupply` に周番号をつけた名前で、`SourceSupply507` の内容とこの新しい部分の連言として固定する。`G07OriginalSplitSourceProducer517` がその新しい部分から出ることを示し、G07 は「閉じた、新しい供給命題の前提つき」と数える。G08 以降もその新しい供給命題を前提に受け、足りないものはさらに部分として足す。新しい部分は証明も公理化もしなくてよいが、I-102 の 3 と同じく、具体化が空でないことを一例で示す。

## I-106（2026-11-30）I-105 の補足: `G08Goal` は証明して閉じてよい

cycle 521 の報告を読んだ。`G08Goal`・`SourceSupply521` の固定、G07 の条件つき閉鎖、追加成分が空でない例を受け取る。

I-105 の 1 の「証明も公理化もしない」は、**固定する周に定義だけを書く**という意味だった。以後、`G08Goal` を定理として証明して閉じてよい（G05 の cycle 492、G06 の cycle 500 と同じ）。前提は `SourceSupply521` で受け、`G08Goal` の定義は変えない。cycle 521 で個別に示した八節を合成して `G08Goal` の定理にできるなら、次の周の最初にそうしてよい。期限は I-105 のまま（cycle 521 から 3 周、cycle 523 の報告まで）。閉じなければ、残りを名前つきの命題にして G09 に進む。

## I-107（2026-12-01）質問 `2026-11-30-cycle537-unused-and-minimal-k2.md` への答え: 宣言どおり（unused は見ない）。G20・G21 も目標の命題と期限から。全行の一覧表

cycle 522〜548 の報告と質問ノートを読んだ。G08〜G19 を目標の命題から閉じたことを受け取る。G18 は `G18Goal532` の証明を確認した。

1. **質問への答え（ユーザーの決定）: 宣言どおりに比べる。** I-93 の「等しい型を同じ点とみなす最小のグラフ」での「等しい」は、宣言の変性に従う型の等しさ（§4 の双方向の比較）とし、宣言が unused とした位置は見ない。unused の位置を通る辺は K2 の戻り道に数えない。たとえば `enum Phantom 'a: end; next (Phantom 'a)` で `T = Phantom T` は K2 で拒否しない（`'a` は型の意味に関わらないので、`T` は有限の型として扱える）。全引数のグラフの最小商は観測用の補助として残してよいが、K2 の判定には使わない。次に示す目標は「unused を消したグラフでの K2 が、§4 の型の等しさに基づく判定と一致する」こと。
2. **G21 を目標の命題から始め直す**（この指示を読んだ周の最初に）。G21 は cycle 535 から目標の固定も期限もないまま 14 周、型・効果行・可視ビュー・行の結合・値の等式と範囲が広がった。設計 C443 の G21 行（混在する kind の実引数位置）を `G21Goal : Prop` として固定し（定義は以後変えない）、上の 1 の K2 を前提に使う。cycle 535〜548 の成果が `G21Goal` のどこに当たるかを報告で対応づけ、当たらないものは今は足さない（消さなくてよい）。**期限: この指示を読んだ周から 3 周。** 閉じなければ、残りを名前つきの命題にして先へ進む。
3. **G20 も同じ形にする。** cycle 534 の `G20NativeEndpointGoal534` は G20 の一部の範囲。G20 全体の `G20Goal : Prop` を固定し、534 の結果との対応を書く。期限は G21 と同じ。
4. **全行の一覧表を一本書く**（G20・G21 を区切った周に、`notes/design/` へ）。G01〜G21 と G03b・GD の各行について: 閉じたか（定理名）、前提として残ったもの（`G04Entry`・`SourceSupply522` の各部分など）、目標の範囲の外に出したもの（例: G13 の複合 head 内の反復、G14 の端点に出所のない optional だけのフィールドと任意の mask、G17 の多前提の規則、G09 の兄弟の安定化）。外に出したものは、どの行で拾うか、どこにも入っていないかを書く。
5. **設計表 C443 の spec 参照を直す。** G20 の行が指す §6.5 は今の spec では cast の節になっている。一覧表の中で、各行が参照する spec の節を今の spec に合わせて書き直す（C443 のファイル自体は書き換えず、一覧表の側に正しい参照を書く）。
6. cycle 545 で示した「どの適合モデルにも何かの戻り道はあるが、全モデル共通の一本はない」例について、K2 の「戻る」をモデルごとに読むか共通の一本で読むかは、まだ決めない。必要になったら、遅延案を先に書いた質問ノートを出すこと。

## I-108（2026-12-01）質問 `2026-12-01-cycle552-invariant-intermediates-k2.md` は取り下げ。invariant の区間は比較で端点の制約に解く。次の段の提案を一本

cycle 549〜554 の報告と質問ノートを読んだ。G20・G21 を固定命題から閉じたこと、全行の一覧表（`dots-cycle-551-g-line-inventory.md`）を受け取る。

1. **C552 の質問は取り下げる（ユーザーの判断）。** invariant の位置には区間が入り、covariant の位置には点が入る。これは設計どおりで、問いにならない。
2. **invariant の区間は比較で解く。** `[a,b] <: [c,d]` は端点の制約 `a <: d` と `c <: b` に分ける（逆向きも同じ形）。区間どうしの「等しさ」や、ソースに無い区間を間に挟む「中継」は考えない。C552 の四不等式・「両向きに比較できる」は、この分解を当てはめた結果であって、区間の等しさではない。
3. **K2 は、分解した後の端点の制約グラフで判定する。** 実際にあるノードと辺だけを使う。ソースに無い区間を作らず、ambient での被覆の探索もしない。unused を見ないことは I-107 のまま。モデルごとの戻り道か全モデル共通の一本かは、引き続き決めない。
4. **cycle 552〜555 の invariant の中継・ambient 被覆・共通型の調べものは打ち切る。** 消さなくてよいが、続けない。
5. **次の段の提案を一本書く**（次の周の最初に、`notes/design/` へ）。cycle 551 の一覧表をもとに、残っている前提（`SourceSupply522` のうち未証明の部分、`G04Entry`、G03b、GD、各行で範囲の外に出したもの）を並べ、どれから外すかの順番と理由、各前提を外すときの目標の命題の形（量化子・前提・結論）を書く。この周では着手しない。提案はユーザーが読んで決める。提案を書いた周の残りは、新しい調べものを始めず、提案の中の小さな確認（どの前提がどの行で使われているかの照合など）だけにする。

## I-109（2026-12-01）cycle 556 の提案を採る: GD₁ から順に。各段は目標の命題を固定し、期限 3 周

`dots-cycle-556-next-stage-proposal.md` を読んだ。ユーザーの決定は **提案の順番どおり**: GD₁ → G04Entry → 元の SourceLedger の生産 → G07OriginalSplitSourceProducer517・G08OriginalCatalogueProducer522 → G03b。G20/G21 の残りの前提と、各行の範囲外は、提案どおり先の入口が閉じるまで並行して始めない。

1. **各段の進め方は G05〜G21 と同じ。** 段に入った周の最初に、その段の目標を量化子・前提・結論つきの `Prop` として `def` で固定し、以後は定義を変えない（固定の周は証明も公理化もしない。その後は証明して閉じてよい）。各周の報告では、その命題のどこが進んだかを書く。**期限: 各段は固定した周から数えて 3 周の報告まで。** 閉じなければ、残りを一つの名前つき命題にして（I-95 の 2 と同じ扱い）次の段へ進む。
2. **最初は GD₁。** 次の周の最初に、提案 §1 の形で GD₁ の目標を固定する。対象にする有限の断片（実宣言の head と literal where の有限 shell、明示された capture support、検査できる語彙）をはっきり書き、断片の外は「閉じた」と数えない。正の証明書が見つからないことを宣言時の拒否にしない。Ready そのものや結論と同値の証拠を入力条件に入れない。
3. **段 3（SourceLedger の生産）では循環を避ける。** 提案のとおり、「独立した有限元ステージ」は実ソースのイベントから取り、欲しい ledger や完全な報告を先に要求しない。I-103 の guard（native が可能な同じ出現では ordinary の正の不一致札を出さない）は保つ。
4. **I-108 を保つ。** invariant の区間は比較で端点の制約に分け、K2 は実際の端点のグラフのノードと辺だけで判定する。存在しない区間・中継・ambient の被覆は使わない。unused は見ない。モデルごとの戻り道か全モデル共通の一本かは、引き続き決めない。
5. **新しい調べものを段の外で始めない。** 意味の選択が必要になったら、spec の基本的な仕組み（比較の分解など）で問いが消えないかを先に確かめてから、遅延案を先に書いた質問ノートを出すこと。

## I-110（2026-12-02）I-109 の 5 段を受け取る。次は「小さな断片で端から端まで」: 断片の提案を一本

cycle 557〜567 と受入照合 `dots-cycle-567-i109-acceptance-map.md` を読んだ。5 段とも固定命題を変えずに期限内で閉じたことを受け取る。G04・G07 は存在の証明として閉じ、実行できる形は残ったと数える。

どの段も「入力が正しく与えられたら」の形で閉じていて、元の event tape・CheckedTable・TypedInput を実際のソースからどう得るかは外に残っている。**次の方向（ユーザーの決定）: 小さな表面の断片を一つ選び、そのソースから必要な入力を作る lowering を Lean で書き、その断片について NoFalseRejection（A）を仮定なしの一本の定理として示す。** 前提が実在するかを、具体的な定理で確かめるのが目的。

1. **次の周は提案だけを一本書く**（`notes/design/` へ）。証明・実装・新しい命題の固定はしない。
2. 提案に書くこと:
   - **断片の候補を 2〜3 個**、推奨つきで。各候補について、使う表面構文（spec の節を今の spec で引く。`crates/yu-syntax` のパーサが既に読める範囲かどうかも書く）、含める宣言・role・impl・where・関連型の範囲、含めないもの。
   - **lowering の出力**: その断片のソースから、何を作るか（元の event tape、CheckedTable、TypedInput、SourceLedger など、既存の段が前提にしているもの）。どの段のどの前提が、この lowering で外れるかの対応表。
   - **最後の定理の形**（量化子・前提・結論）。前提に残るものがあれば、それが何で、なぜ外せないかを一文ずつ。存在の証明しかない段（G04 の signed continuation、G07 の共有供給）が、この断片では計算できる形になるのか、存在のままで足りるのかも書く。
   - **意味の問いが出そうな箇所**: 特に K2 の戻り道を「モデルごと」に読むか「全モデル共通の一本」で読むかが、この断片で効いてくるかどうか。効くなら、遅延案を先に書いた質問ノートを別に出す（問いを出す前に、spec の基本的な仕組みで問いが消えないかを確かめること）。
3. 断片は小さくてよいが、狭く切りすぎて中身が無くならないようにする。少なくとも role・impl・where を一つずつ含み、K2 と候補の選出が実際に働く例が一つは入るものを推奨にする。
4. 提案はユーザーが読んで決める。提案を書いた周の残りは、提案の中の小さな確認（パーサが読めるか、既存の段の前提との対応の照合）だけにする。I-103・I-104・I-107・I-108 の決定は保つ。

## I-111（2026-12-02）cycle 568 の提案の案1を採る: 出力なしの一段 where で、表面ソースから NoFalseRejection (A) まで

`dots-cycle-568-surface-nfr-proposal.md` を読んだ。ユーザーの決定は **案1**（共通宣言 `seed`/`stone`・`ShowAtom`・`ShowPack (list 'a)` と literal where 一つ・`Keep (list 'a)`・直接再帰 `loop`、および三つの呼出し `[seed::one].show_pack ()`／`[loop 0].keep ()`／`[loop 0].show_pack ()` を別々のファイルで）。案2は後で。

1. **最初の周でやること**:
   - 三つの候補ファイル全文（共通宣言＋各呼出し）と、曖昧の対照（`ShowAtom seed` をもう一つ足した版）を `crates/yu-syntax` の `parse_file` に通し、Error/Missing/Invalid と recovery が無いこと、where・member・RHS の親と span が保たれることを確かめる。結果は報告に書く。読めない組合せがあれば、parser には手を入れず、どの組合せが読めないかを切り分けて報告する（parser はユーザー側の作業）。
   - 最後の定理（提案の「最後の定理の形」）を、量化子・前提・結論つきの `Prop` として固定する。呼出し側の仮定に `CheckedTable`・`SourceSupply522`・signed continuation・選出済みの表・適合モデルの存在・root safety を置かない。範囲の判定は文法・名前束縛・arity・可視性だけから決め、成功例の一覧や `check = true` の別名にしない。
   - 最後の定理までの**途中の段の分け方**を設計ノートに書く（例: 元位置の tape → 型付けと制約生成（直接再帰を含む）→ CheckedTable と元 stage の対応 → 候補の三値 mark・where 木・端点グラフ・report と有限 wire → 最後の合成）。各段の目標の形と、その段で外れる前提を書く。
2. **以後の進め方**: 各段は G05〜G21・I-109 と同じく、段に入った周の最初に目標の `Prop` を固定し、**期限はその段を固定した周から 3 周**。閉じなければ残りを名前つきの命題にして次の段へ進む。最後の定理の定義は変えない。
3. **直接再帰の扱いに注意**: 元の型付けが片向きの下界を出すなら、その一辺から無条件に型等式を作らない。再帰 binder と RHS の制約から、独立な規則で観測 head を導く（spec §10.21）。その接続が示せるまでは、`[loop 0].show_pack ()` の K2 を実装済みと数えない。
4. **I-103・I-104・I-107・I-108 を保つ。** K2 は分解後の実端点グラフで、unused は見ない。新しい区間・中継・ambient 被覆を作らない。「モデルごとの戻り道か全モデル共通の一本か」は決めない。この断片でその差が出たら、構文を課題として分離し、spec の基本的な仕組みで問いが消えないかを確かめてから、遅延案を先に書いた質問ノートを出す。
5. signed lane を使わないこと（提案どおり）。G04 の古典的証人や G07 の古典的供給を、最後の定理の証明や lowering のデータ本体に流し込まない。

## I-112（2026-12-02）独立監査の結果: G13・G14 は空、G20・G21 は書込みを見ていない。開き直しと、固定時の「前提全体を満たす例」のルール

監督側で、固定命題 G05〜G21 と I-109 の各段を独立に監査した（`notes/design/supervisor-audit-2026-12-02-vacuity/README.md` と同じ場所の probe）。偽の定理・`sorry`・独自公理は無かった。問題は命題の立て方にある。ユーザーの決定で次の三つを行う。

1. **新しいルール（以後すべての固定に適用）**: 目標の `Prop` を固定する周に、**その命題の前提全体を同時に満たす本物の例**（非退化: 空でないリスト・述語、少なくとも一つの真の正例）を Lean で示し、その例に固定した定理を実際に適用すること。局所の fixture が固定定理の前提に届くかを、型で確かめる。I-111 の最後の定理と途中の各段にも適用する。
2. **G13・G14 を開き直す。** 監査で、G13 の前提（`SelectedOutputFrame526` と `RepeatedRow403`）は矛盾し、G14 は出力が一つ以上だと前提が満たせないことが Lean で示された。旧 `G13Goal`・`G14Goal` は書き換えず、空だった記録として残す。新しい名前で、選出された変数 head のフレーム（G13）と record パターン head のフレーム（G14）を受け付ける目標を固定し、上の 1 のとおり、同じ binder が二回出る例（G13）・出力が一つ以上で二つの区別するモデルを持つ例（G14）に固定定理を適用する。G16 の二経路 fixture も同じ境界に通す。
3. **G20・G21 を結果と書かれたパターンに紐づける。** 監査で、両方の全体検査器が本物の正例で書込み列を任意に差し替えても受理すること、G21 の slot 供給が書かれた子と無関係な型を差し込めることが示された。新しい名前で、(a) 選出の認証と結果の認証を分け、結果側は同じ trace の正確な書込み列と判定の子を要求し、(b) G21 の元パターンの lowering を `raw` の実構文に結ぶ独立な関係として定義し、それに対する健全性・完全性を示す。回帰として、監査の probe と同じ二つ（書込みだけを変える／書かれた子だけを変える）が拒否されることを示す。
4. **順番**: いまの周（I-111 の最初の周: パーサ確認・最後の定理の固定・途中の段の設計）はそのまま終える。その次から上の 2・3 を **一つの修理段** として、固定した周から 3 周の期限で行い、閉じなければ残りを名前つき命題にして I-111 の途中の段へ戻る。1 のルールは直ちに適用する。
5. 監査の残り（561 の著者出所が位置の証拠だけで付くこと、G05/G06/G10/G16/G17/G18/G19 で最初の読み手の段に被覆が要求されていないこと）は、I-111 の端から端までの定理（途中の分類を外から受け取らない）で扱う。途中の段を設計するとき、どの段がどの被覆を生むかを対応づけること。

## I-113（2026-12-02）統合のパーサと spec を最新にした。cycle 570 の回復は古いパーサのせい

統合ブランチの `crates/yu-syntax` と `spec/` を、ユーザー側の最新（yulang3）にそろえた。cycle 570 で `impl ShowPack (list 'a):` に出た回復（`list` と `'a` が別の型に割れ、長さ 0 の Missing）は、統合ブランチに残っていた古いパーサのせいで、最新のパーサでは三つの書き方 `ShowPack (list 'a)`・`ShowPack(list 'a)`・`ShowPack list('a)` がどれも引数一つ・回復なしで読める（ユーザー確認済み: Yulang の適用記法でどれも正しい）。かっこなしの `impl ShowPack list 'a:` は引数二つと読むのが正しく、一引数の head としては不正なプログラム（パーサは二引数のまま読む）。

1. 次の周の最初に、cycle 570 の四本のファイルを最新のパーサで読み直し、回復が 0 になることを報告に書く。例は元の書き方 `(list 'a)` のままにする。
2. spec は 2026-12-01 の仮採用の構文決定（where・impl・関連型など）を含む版になった。I-111 の断片と lowering の設計で spec を引くときは、最新の spec の節で引き直す。cycle 568/570 の設計ノートが古い spec の節を引いていれば、引き直した対応を報告に書く。
3. I-111・I-112 の進め方はそのまま。

## I-114（2026-12-02）再帰の型は spec §10.21 の正則な主要型を求めてから K2 を見る

cycle 579 の `Model579` を読んだ。`my loop(n: int) = {next: loop n}` について、元の片向きの制約だけでは、戻り値・item を `any`・RHS を `{next:any}` とする解と、正則な `T = {next: T}` の解の両方が成り立ち、深さ 0 の record 観測で区別される。K2 の対照 `[loop 0].show_pack ()` が戻り道を持つかは、この選び方で決まる。

1. **ユーザーの決定: spec §10.21 どおり、制約を有限のグラフとして解き、正則な主要型（この例では `T = {next: T}`）を求めてから、K2 をその解いた結果の上で判定する。** `any` に逃がす解は正しいが情報を捨てた解であり、K2 の判定には使わない。
2. **片向きの下界から等式を作らない**（I-111 の 3）は保つ。等式や再帰 head は、§10.21 の求解の段が独立な規則として出すもので、S2 の生の制約から直接作らない。I-111 の途中の段に、この求解の段（生の制約 → 正則な主要型）をはっきり一つの段として置き、その段の目標の `Prop` で「求めた解が元の制約を満たす」（健全性）と「元の制約を満たす任意の解より情報を捨てていない」（主要性。比較の向きと意味は §10.21 と §4 に合わせて書く）を分けて書く。主要性の述べ方に意味の選択が要るなら、spec の基本的な仕組みで問いが消えないかを先に確かめ、そのうえで遅延案を先に書いた質問ノートを出す。
3. K2 は I-107・I-108 のとおり、解いた後の端点グラフの実際のノードと辺だけで判定し、unused は見ない。「モデルごとの戻り道か全モデル共通の一本か」は、正則な主要型を一つ求めることで、この断片では問題にならないはず。もし問題になったら構文を課題として分離して報告する。
4. `[loop 0].show_pack ()` の期待結果は、求解の後に where が `ShowAtom T`（`T = {next: T}`）の実根を調べ、`next` を通って同じ根に戻るので K2。`[loop 0].keep ()` は中身を調べないので、同じ求解の後でも選べる。この二つを、求解の段の非退化の例（I-112 のルール）にする。

## I-115（2026-12-03）I-111 の最後の定理を受け取る。補強は止めて、cycle 568 の案2へ進む

cycle 588 の `unchanged_surface_no_false_rejection_A_holds : SurfaceNoFalseRejectionA570` と、589〜592 の補強（参照条件 `original_file_gate_iff_written_file_reference`、三スロットの最小性、実 UTF-8 バイトと名前束縛の照合）を受け取る。案1の断片について、表面ソースから仮定なしの NoFalseRejection (A) に届いた。監督側で統合の検査と、最後の定理の独立監査を並行して行う。監査で問題が見つかれば別の指示で伝える。

1. **案1の補強はここで止める。** 次の周から、`dots-cycle-568-surface-nfr-proposal.md` の **案2**（案1の role・impl・where を保ったまま、literal の関連型出力を一欄だけ通す。`type out`・`type out = …`、`where 'a: Label(out = 'r)` の名前つき出力、選出後の出力等式、正当な release）へ進む。案2で除外すると提案に書いたもの（直接投影の糖衣、default、出力の入力への逆流、出力循環だけで head を決めること、複数子、任意の signed/row）は今回も外す。
2. **進め方は I-111 と同じ。** 最初の周に、案2の断片の最後の定理を**新しい名前**で `Prop` として固定する（`SurfaceNoFalseRejectionA570` は書き換えない）。呼出し側の仮定に表・供給命題・選出済みの辞書・適合モデル・成功の印を置かない。同じ周に途中の段の分け方を設計ノートに書き、案1で作った段（S1・S2・S3・正則求解・選出と K2・正の wire）のどれを再利用し、どこを足すかを対応づける。各段は固定した周から 3 周の期限、閉じなければ残りを名前つきの命題にして次の段へ進む。
3. **I-112 のルール**（固定の周に前提全体を満たす本物の例を Lean で示し、固定命題を実際に当てはめる）を最初から適用する。正の例（出力が選出後に一致する）、同じ head に違う期待出力を置いた対照（選出の後でだけ不一致）、where を片付けてからの正当な release を、提案どおり入れる。
4. **出力の意味は I-104 を保つ**: 書き込み前の型を決めず、書いた行を当てはめた後のモデルで意味を読む。出力で候補を絞らない（出力の一致は選出後の等式）。I-103・I-107・I-108・I-114 も保つ。
5. **パーサ**: 案2の構文（`type out`、where 内の `Label(out = 'r)`）を最初の周に最新の `crates/yu-syntax`（I-113 でそろえた版）の `parse_file` に通し、回復なしで読めるかを報告する。読めない組み合わせがあれば、パーサには手を入れず切り分けて報告する。
6. 意味の選択が必要になったら、spec の基本的な仕組みで問いが消えないかを先に確かめ、そのうえで遅延案を先に書いた質問ノートを出す。

## I-116（2026-12-03）最後の定理の独立監査の結果: 中身あり。案2では method の解決を spec §6.4 に合わせる

監督側で `SurfaceNoFalseRejectionA570` と証明 `unchanged_surface_no_false_rejection_A_holds` を独立に監査した（`notes/design/supervisor-audit-2026-12-03-final-nfr/README.md` と同じ場所の probe）。判定は **中身あり**: 選出規則は lowering・検査器と独立で、二つの正例に最後の定理そのものを当てはめて入口が true、22 通りの一項目の書き換えはすべて false、I-114 の主要型も主張どおり。統合（568〜592）も verify-lean が PASS した。

1. **案2の最後の定理では、method の解決を spec §6.4 に合わせる（ユーザーの決定）。** 同じ method 名を書いた role が複数あっても、受け手の型の下界に対して実際にその method を持つ（その型に head が合う impl がある）role だけを候補にする。案1の規則（method 名を持つ role が一つでなければ選出しない）は、`role Spare` に impl が無いときも `[seed::one].show_pack ()` を止めてしまい、§6.4 より厳しい。案1の `SurfaceNoFalseRejectionA570` は書き換えない。案2の固定命題で、この §6.4 の規則を独立な選出規則として書き、`Spare` を足した版を正例（選出される）として入れる（I-112 のルール）。impl がある role が二つ以上ある場合は §6.2 どおり曖昧。
2. **検証の入口はファイルの入口にする。** 生の Packet の検査器は `Packet.problem` を見ない（監査で確認）。案2でも、認証には同じファイルから lowering し直す入口を使い、生の Packet を外部入力として受ける入口は作らない。
3. **共有の列挙を減らす。** 案2の独立な選出規則では、可視宣言・method を持つ role・raw 行の数を、lowering と共有する関数（`methodRoles`・`registryOrigins`・`sourceItems`・raw 方程式の生成）からではなく、文の位置から直接書く。共有関数を使うなら、それが直接の関係を実装していることを別に証明する。
4. **配線の厳密さを述べるときは C589 の iff の形にする**（raw 番地の全列と空の steps まで）。

## I-117（2026-12-04）I-116 の最後の定理を受け取る。準備の共有・索引・キャッシュの線は止め、提案を一本書いたら待つ

cycle 610 で、型も前提も変えていない `SurfaceNoFalseRejectionA594I116` に届いた（証明 `Canonical610.Legacy.unchanged_surface_no_false_rejection_A594I116_holds`）ことを受け取る。この定理の独立監査は別に行っている。結果はまだ出ていないので、監査を通ったものとして数えない。監査で問題が見つかれば別の指示で伝える。

1. **準備の共有・索引・キャッシュの線（cycle 611〜618 とその後続）はここで止める。** この指示を周の途中で読んだら、走っている周は今の状態のまま封をする（報告と心拍を閉じる。未公開の分は今ある形で公開し、確かめていないものはそう書く）。何も削除しない。落ちた周を復旧する場合も、公開と記録だけを行い、この線の続きは書かない。
2. **質問 `notes/questions/2026-12-03-dots-C609-physical-output-address.md` への答え**: 凍結した命題はそのまま保つ。案2で基準にするのは、実際の書き込み位置まで照合する、より厳しい定理 `scoped_canonical_original_file_checker_holds`（`Canonical610`、命題 `ScopedCanonicalOriginalFile610`）。ただし**監査を通ることが条件**で、結果が伝わるまでは条件つきの基準として扱う。
3. **次は提案だけを書く周を一つ**（`notes/design/` へ。証明・実装・新しい命題の固定はしない）。この案2の定理（上の 2）と、より広い最後の定理との間に何が残っているかを書く。
   - 少なくとも次の三つを含める: 案2の範囲から除いた構文。G の行の一覧表（`dots-cycle-551-g-line-inventory.md`）の前提のうち、今も証明されていないもの（その後の周で外れた分は照合して引く）。K2 が最初に効いてくる箇所。
   - 進める順番と理由を付け、各段の目標の命題の形（量化子・前提・結論）を書く。
   - 意味の問いを出す前に、spec の基本的な仕組み、または遅延する扱いで問いが消えないかを確かめる。それでも残る問いだけを、遅延案を先に書いた質問ノートにする。
   - 提案はユーザーが読んで決める。
4. **同じ周に、I-116 の 3 についての短い監査用の対応表を付ける**（`notes/design/` へ。提案の中の一節でも別ファイルでもよい）。cycle 594 の参照が、lowering と検査器とで共有している定義を挙げる。`typedDecl` と、行の構成子 `RootRow`・`NamedItemRow`・`RecRhsRow` を含める。各定義について、定義の場所、参照側・lowering・検査器のどれが使うか、共有しても直接の関係を実装していることの別の証明があるか（あれば定理名、なければ「なし」）を書く。この周では直さず、表にするだけにする。
5. **そのあとは待つ。** 提案と対応表を公開したあと、inbox が変わっていなければ、自分で後続の仕事を割り当てない。この指示がある間は、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この項を優先する。提案の周も、書き終えたら早く終えてよい。
   - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-117 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-117 の後の指示待ち`、`report: <報告ファイル名>` にして終える。

## I-118（2026-12-04）I-117 の待ちを解く。元ファイルの実配線検査を、同じ相の literal where 二子へ広げる

cycle 610 の独立監査は、凍結した I-116 の定理（`I116.SurfaceNoFalseRejectionA594I116`）と、より厳しい実配線検査の命題 `ScopedCanonicalOriginalFile610`（`Canonical610.scoped_canonical_original_file_checker_holds`）を、それぞれが述べる案2の範囲で合格とした（`notes/design/supervisor-audit-2026-12-04-c610/`）。これを基準にする。I-117 の 2 の条件はこの範囲で満たされた。cycle 619 の提案と共有定義の対応表を受け取る。**I-117 の待ちは解く。**

1. **目標**: 元ファイルからの実配線検査を、**同じ相の literal where 二子**へ広げる。**最初の周に、新しい `Prop` を一つ固定する**（610 の命題と I-116 の定理は書き換えない）。形は次のとおり。
   - こうして広げた ordinary の断片のすべての正準な元ファイルと実呼出しについて、独立に導いた元規則の正の結果ごとに、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。
   - 入口は、**バイト列から次を導く**: root と子の、順序つきで完全な候補印の列（負けた候補の false の印も含む）、二つの where 節の位置、実際の書き込み予約、当てはめた後の状態。
   - 呼出し側が与えるのは**元ファイルと出現だけ**。報告と配線は、照合される主張として受け取る。解析済みの表、roster、前もって選んだ勝者や辞書、直列化済みの tape、適合モデル、成功の受領証を前提にしない。新しい検査器がすでに成功しているときにだけ成り立つ述語も、前提にしない。
2. **候補印**: 調べる需要ごとに、**実際の impl の位置の上の独立な順序つき関係**を定める（roster に入る席ごとに印を一つ）。出力する tape がこの関係を実装することを、**root と二つの子のすべて**について示す。可能なところでは、role の持ち主を参照側の `eligibleRoles` の呼び出しで得ず、証明した順序つき roster から導く。
3. **分かっている義務**: 今の `whereResult` の番地 `4*f.rows.length + 2*owner + 1` は、一つの impl の二つの節で同じ番地になる。節の位置（site）を区別し、予約が一意であることを示し、案2の従来の対応（一節の場合の番地）は保つ。
4. **固定の周の例と対照（I-112）**: 固定の周に、前提をすべて満たす**二子の実バイト列ファイルの正例**に、固定した命題を実際に当てはめる。正例は、本物の兄弟需要が二つあり、負ける候補が一つあるものにする。兄弟の入れ替えは**意味の水準**で確かめる（§6.3 の連言は兄弟の順序に依らない。行順と実位置は物理証拠として残る）。偽造・削除・並べ替えた候補印、誤った節の位置、書き換えた書き込み先は、拒否されることを示す。重なる impl と、後で出力が合わない場合は、文法の内側に残して負の対照にする。
5. **再利用と数え方**: S2・S3 と C612・C613 の roster の証明を再利用する。個別の補題は、固定した定理の**名前のついた義務を一つ解く場合にだけ**前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
6. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノート（`notes/questions/`）で聞く。
7. **期限**: **I-118 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限**（cycle 620 で始まれば cycle 622）。期限には、次のどちらかを出す。
   - 固定した定理と、その focused な Lean ビルドと公理の監査。
   - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠。
8. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、1 の固定した定理の仕事だけ。
   - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-118 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-118 の後の指示待ち`、`report: <報告ファイル名>` にして終える。
9. **意味の問い**: 今は残っていない。問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ遅延案を先に書いた質問ノートにする。

## I-119（2026-12-04）I-118 の待ちを解く。一件の実 release を後続の一需要へ渡す（提案の段 3）

cycle 620 の `ScopedCanonicalTwoWhereI118`（`I118.scoped_canonical_original_two_where_checker_holds`）を受け取る。この定理の独立監査は別に行っている。結果はまだ出ていないので、監査を通ったものとして数えない。**凍結した I-118 の命題は変えない。** 監査で欠陥が見つかった場合は、後の指示を優先する。**I-118 の待ちは解く。**

cycle 619 の提案の順では、段 2（同相の二子）の次が段 3 になる。段 1（原本の独立な読み取り）は、この断片については I-118 の原本側（バイト列の正準性と、実 impl 位置の順序つき候補印）に含めて扱う（監査が条件）。段 3 で新しく読む行と事象にも、段 1 と同じ独立性を求める。

1. **目標**: cycle 620 の基準を広げ、**一件の実 release を、後続の一需要へ渡す**。**I-119 を最初に読んだ周に、新しい `Prop` を一つ固定する**（I-116・610・I-118 の命題と定理は書き換えない）。形は I-118 と同じ規律に従う。
   - この断片のすべての正準な元ファイルと実呼出し、および独立な元規則が認可する同じ issuer の一手について、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。
   - 呼出し側が与えるのは**元ファイルのバイト列と出現**だけ。報告と配線は、照合される主張として受け取る。解析済みの表、roster、前もって選んだ勝者、tape、適合モデル、成功の受領証、検査器の成功と同値な述語を前提にしない。
   - 独立な元の関係は宣言的に書き、lowering と検査器を呼ばない。
2. **この段で追加する義務**:
   - **書き込み番地、issuer、完了印、現行の grant は、lowering が元のイベントから生産する。** 呼出し側からは受け取らない。
   - **K2 の前に、通常の求解と、端点の読み直しを行う。** 写し込みの前に読んだ値を、後の相の値として使わない。K2 の安全札を、前の相から引き継がない。
   - **調べる位置ごとに、K2 の正の証明書は、新しく解いた後のグラフでの空でない戻り経路に対応する。**
   - **片向きの部分型の下界・上界だけでは、別名化（aliasing）を認可しない。**
   - 提案の段 3 のとおり、相が変わった後の読み直し（G03b）と、元イベントの供給（G16・G18）は、別々の義務として確かめてから合成する。
3. **K2 の二通りの読み**: モデルごとの戻りか、全モデルに共通の経路かは、**決めないままにする**。両者の差が出る元の例が現れたら、そこで止まり、その例を付けた質問ノート（`notes/questions/`、遅延案を先頭）を書く。どちらかを選ばない。
4. **固定の周の例と対照（I-112）**: 固定した命題を、前提をすべて同時に満たす**実バイト列ファイルの正例**に実際に当てはめる。正例では、本当に相が変わり、後続の需要がその後の状態を読む。段 3 に効く改変の負例を、拒否されることとして示す: 偽造した完了印、別の issuer、古い grant、書き換えた書き込み番地、写し込み前の値の読み、偽の K2 証明書（空の経路を含む）、片向きの下界だけからの別名化。
5. **範囲と再利用**: I-118 の断片は地上（再帰なし）である。正例に必要な最小の拡張だけを固定の命題に含め、範囲の外を明記する。複数 release、安定化、投影・default、入力の拡大（提案の段 4・5）は含めない。認可する一手の元の書き方や意味が spec で定まらない場合は、勝手に決めず、7 の手順に従う。個別の補題は、固定した定理の**名前のついた義務を一つ解く場合にだけ**前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
6. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノート（`notes/questions/`）で聞く。
7. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ遅延案を先に書いた質問ノートにする。
8. **期限**: **I-119 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、次のどちらかを出す。
   - 固定した定理と、その focused な Lean ビルドと公理の監査。
   - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠。
9. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、1 の固定した定理の仕事だけ。
   - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-119 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-119 の後の指示待ち`、`report: <報告ファイル名>` にして終える。

## I-120（2026-12-04）C623 の質問への回答: 案2。終端子のリテラル本体を元規則の前提に明記した新しい命題を固定する

ユーザーの決定: C623 の質問ノート（`work/dots-main` の `notes/questions/2026-12-04-dots-C623-terminal-child-body.md`）は**案2**を採る。**I-119 の後の待ちは解く。**

1. **回答**: C624 の反例はモデルの書き落としで、意味の問いではない。本物の Yulang では、戻り型を `str` と宣言した method の本体が `rose::one` であれば、型が合わない（spec の基本的な仕組み）。案1（遅延）と案3（一般の `str` 本体の型付け）は採らない。ノートの本文の番号では、採るのは「1. 最小の修正候補」（終端子の地上文字列リテラル本体を明記する）で、推奨の遅延案と「2. 少し広げる候補」は採らない。
2. **凍結した命題は変えない**: `ScopedCanonicalSingleReleaseI119` は、記録のとおり偽のまま凍結する。書き換えない。
3. **目標**: **I-120 を最初に読んだ周に、新しい `Prop` を新しい名前で一つ固定する。** I-119 の目標に対して、元側の関係が、独立な著者の元の証拠の一部として、**各終端子の method の本体が文字列リテラルであること**（この断片の literal-body の範囲）を追加で要求する形にする。この条件はバイト列から宣言的に述べる。一般の Yulang にリテラル限定を課すものではないことを明記する。
4. **固定の前の洗い出し**: 固定する前に、**実行側が要求していて元側の関係が調べていない、ほかの欄と本体をすべて列挙し**、同じ新しい `Prop` でその隙間をすべて塞ぐ。列挙と対応（欄または本体、実行側の要求箇所、元側に追加した条件）は報告に書く。同じ問いの監督側の監査が走っている。追加の隙間が挙がった場合は、後の指示で足すことがある。
5. **規律**: I-118・I-119 と同じ。呼出し側が与えるのは元ファイルのバイト列と出現だけで、報告と配線は照合される主張として受け取る。前もって選んだ勝者、tape、辞書、適合モデル、成功の受領証や成功と同値な述語を前提にしない。元側の関係は宣言的に書き、lowering と検査器を呼ばない。I-119 の 2・3 の義務（lowering が生産する書き込み番地・issuer・完了印・grant、求解と端点の読み直しの後の K2、片向きの下界だけからの別名化の禁止、K2 の二通りの読みを選ばないこと）は保つ。
6. **例と対照（I-112）**: 固定の周に、C622 の正例に固定した命題を当てはめ直す。正例は新しい前提をすべて満たさなければならない。C623 の反例ファイル（`notes/handoff/verification/c623/child-body-counterexample.yu`）は、検査器の拒否だけでなく、**新しい元側の前提を満たさない**ことを Lean で示す。
7. **証明**: 新しい `Prop` の**両方向**を証明する。`CanonicalByteIngress622` の証明（`canonical_original_byte_ingress_holds623`）は再利用する。個別の補題は、固定した定理の名前のついた義務を一つ解く場合にだけ前進と数える。固定した後で命題を変える必要が出たら、変える前に質問ノートで聞く。
8. **K2**: I-119 の断片には、実際の正の K2 の戻り経路がない（`ground_scope_has_no_actual_positive_return`）。**I-120 では K2 のための拡張をしない。** それは次の指示の題目にする。
9. **期限**: **I-120 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、次のどちらかを出す。
   - 固定した定理と、その focused な Lean ビルドと公理の監査。
   - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠（偽であれば反例）。
10. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、3 の固定した定理の仕事（4・6・7 を含む）だけ。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-120 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-120 の後の指示待ち`、`report: <報告ファイル名>` にして終える。
11. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ遅延案を先に書いた質問ノートにする。

## I-121（2026-12-04）I-120 の後の待ちを解く。再帰をちょうど一つ足し、一件の実 release の後の需要で K2 を実際に働かせる

cycle 626 の `ScopedCanonicalLiteralTerminalReleaseI120`（両方向、`scoped_canonical_literal_terminal_release_holds626`）を受け取る。この定理の独立監査は別に走っている。結果はまだ出ていないので、監査を通ったものとして数えない。**I-116・C610・I-118・I-119・I-120 の命題は書き換えない。** 監査で欠陥が見つかった場合は、後の指示を優先する。**I-120 の後の待ちは解く。**

I-120 の断片には、実際の正の K2 の戻り経路がない（`ground_scope_has_no_actual_positive_return`）。I-120 の 8 で次の題目にした K2 を、ここで扱う。

1. **目標**: I-120 の断片を、**再帰をちょうど一つ足すだけ**の最小の形で広げ、K2 が実際に働くようにする。一件の実 release の後の後続需要が、再帰の item を調べる。そのため、写し込みの後に**新しく解いた後のグラフ**に、正の K2 の戻り経路がありうる。
2. **元の例**: 既存の再帰の対照が合うなら、それを土台にする。`my loop(n: int) = {next: loop n}` に対して、再帰の item を `where` が調べる `[loop 0].label ()` と、調べない `[loop 0].keep ()`（`work/dots-main` の `notes/handoff/verification/c594/fixtures/inspect-rec.yu` と `keep-rec.yu`、`notes/design/dots-cycle-568-surface-nfr-proposal.md`）。合わない場合は、いちばん小さい同種の元の例を使い、合わない理由を報告に書く。
3. **範囲の外**: 複数 release、安定化、投影・default、入力の拡大、一般の `str` 本体。
4. **固定**: **I-121 を最初に読んだ周に、新しい `Prop` を新しい名前で一つ固定する。** 規律は I-118・I-119・I-120 と同じ。
   - この断片のすべての正準な元ファイルと実呼出し、および独立な元の証拠について、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。K2 で拒否される場合も、同じ両方向に含める。
   - 呼出し側が与えるのは**元ファイルのバイト列と出現**だけ。報告と配線は、照合される主張として受け取る。前もって選んだ勝者、tape、辞書、適合モデル、成功の受領証、K2 の証明書、戻り経路、およびそれらと同値な述語を前提にしない。
   - 独立な元の関係は、バイト列から宣言的に書き、lowering と検査器を呼ばない。
   - **固定の前の洗い出し（C623 の教訓）**: 固定する前に、**実行側が要求している欄・本体・guard をすべて列挙し**、元側の関係がそれぞれを調べるようにする。列挙と対応（欄または本体、実行側の要求箇所、元側に追加した条件）は報告に書く。
5. **この段で追加する義務**:
   - **通常の求解と、端点の読み直しを、K2 の前に行う。** 写し込みの前の値や、前の相の K2 の安全札を使わない。書き込み番地・issuer・完了印・現行の grant は、lowering が元のイベントから生産する。
   - 直接再帰は、片向きの下界から型等式を作らず、spec §10.21 と I-114 のとおり、制約を有限のグラフとして解いた正則な主要型（この例では `T = {next: T}`）の上で K2 を見る。§10.21.4 は元の全体からのグラフの抽出を対象にしていないので、元の再帰 binder と RHS から求解の入力への接続は、固定した命題の中で示す。
   - **調べる位置ごとに、K2 の正の証明書は、新しく解いた後のグラフでの空でない戻り経路に対応する。** 経路は、分解した後の実際の端点のノードと辺だけを使う（I-107・I-108。unused は見ない）。親の根、別の ordinal、調べない位置の循環と入れ替えない。
   - K2 は、候補の選択や曖昧性より先（spec §6.3、章 6 末の K2）。
   - **片向きの下界・上界だけでは、別名化を認可しない。**
6. **例と対照（I-112）**: 固定の周に、固定した命題を、前提をすべて同時に満たす**実バイト列ファイル**に実際に当てはめる。
   - **K2 が正の例**: 同じ宣言の上で、`label` の側。一件の実 release の後の後続需要が、再帰の item を実際に調べ、戻り経路がある。
   - **K2 が出ない例**: 同じ宣言の上で、`keep` の側。item を調べない。
   - **改変の負例**（拒否されることを示す）: 偽造した戻り経路、空の戻り経路、読み直して生成し直したグラフにない経路、古いグラフの経路、持ち主（owner）の違う経路。I-119 の 4 の対照のうち、この段に効くものは保つ。
7. **K2 の二通りの読み**: モデルごとの戻りか、全モデルに共通の経路かは、**決めないままにする**。
   - この断片の元の例で、求解と端点の分解の後に二つの読みの結果が分かれた場合は、**そこで止まる**。具体的な Yulang の例と、それぞれの読みでの結果を付けた質問ノート（`notes/questions/`、遅延案を先頭）を書き、どちらも選ばない。
   - この断片では一致する場合は、**一致することを証明し**、定理の名前を報告に書く。例が一つ一致しただけで、一致すると述べない。
8. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノートで聞く。個別の補題は、固定した定理の**名前のついた義務を一つ解く場合にだけ**前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
9. **期限**: **I-121 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、次のどちらかを出す。
   - 固定した定理と、その focused な Lean ビルドと公理の監査。
   - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠（偽であれば反例）。
10. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、4 の固定した定理の仕事（5〜7 を含む）だけ。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-121 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-121 の後の指示待ち`、`report: <報告ファイル名>` にして終える。
11. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ遅延案を先に書いた質問ノートにする。

## I-122（2026-12-04）I-121 の後の待ちを解く。提案の段 4: 持ち主が一つの関連型の投影を一つと、単純な default を足す

cycle 627 の `ScopedCanonicalRecursiveReleaseI121`（両方向、`scoped_canonical_recursive_release_holds627`）を受け取る。この断片の fresh に求解した主要グラフでは K2 の二通りの読みが一致する（`k2_readings_agree_on_the_fresh_principal_fragment`）ことも、その範囲に限って受け取る。この定理の独立監査は別に走っている。結果はまだ出ていないので、監査を通ったものとして数えない。**I-116・C610・I-118・I-119・I-120・I-121 の凍結した命題は書き換えない。** 監査で欠陥が見つかった場合は、後の指示を優先する。**I-121 の後の待ちは解く。**

題目は `notes/design/dots-cycle-619-i117-wider-original-file-proposal.md` の段 4（投影と単純な default）。意味は spec 6.1（default、明示の同名優先）、6.3（関連型は新しい型変数と等式、右辺の投影は糖衣、生成変数は出力専用）、`notes/questions/2026-11-10-cycle70-associated-sugar-checking.md` の回答に従う。

1. **目標**: I-121 の断片を、次の二つだけ広げる。I-121 より小さい以前の断片（たとえば I-120）を土台にする方がきれいに固定できる場合は、そちらを使ってよい。その場合は、理由と、外れる I-121 の義務（再帰と K2）を固定の周の報告に書く。
   - **投影を一つ**: `impl` の関連型の右辺にある、持ち主が一つに決まる関連型の投影（spec 6.3 の `type out = list 'a::item` の形）を一つ足す。投影は、新しい型変数と、`where` の子の名前つきの出力の等式に展開する。**元の持ち主（owner）と span を、予約と実書き込みまで保って運ぶ。** 生成した変数は出力にだけ使い（6.3、2026-11-12 の決定）、子の名前なしの引数には現れず、Paterson と出現回数の条件にも数えない。
   - **単純な default**: `impl` が省略した関連型または method は、role の default を取る。明示した member は、名前で default に勝つ（6.1）。この断片の default の型は閉じた具体型、default と明示の method の本体は I-120 と同じく文字列リテラルでよい。これは断片の範囲であり、Yulang の制限ではないことを明記する。
   - **候補の選択は、通常の入力（名前なしの引数、head）だけで行う。** 出力、投影、default の有無で候補を絞らず、曖昧さも解かない。
2. **範囲の外**: 持ち主の候補が二つある投影、修飾つきの投影構文、複数 release、安定化、入力の拡大、投影の参照の循環、一般の default 本体（ほかの method を呼ぶ本体を含む）、一般の `str` 本体。範囲の外は、言語で拒否するという意味ではない。
3. **持ち主が二つになる場合**: spec で定まらず、元の例が実際に現れた場合（たとえば、同じ `'a` に、同じ名前の関連型を持つ role の `where` が二つある）は、**そこで止まり**、具体的な Yulang の例を付けた質問ノートを `notes/questions/` に書く。ノートの先頭の既定案は「**書かれた持ち主が一つに決まるときだけ糖衣を受け、それ以外は `Container('a, item = 'b)` のように名前つきの等式を明示させる**」。問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめる（11）。
4. **固定**: **I-122 を最初に読んだ周に、新しい `Prop` を新しい名前で一つ固定する。** 規律は I-118・I-119・I-120・I-121 と同じ。
   - この断片のすべての正準な元ファイルと実呼出し、および独立な元の証拠について、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。I-121 の K2 の拒否も、同じ両方向に含めたままにする。
   - 呼出し側が与えるのは**元ファイルのバイト列と出現**だけ。報告と配線は、照合される主張として受け取る。前もって選んだ勝者、tape、辞書、適合モデル、成功の受領証、K2 の証明書、戻り経路、展開済みの等式、default の採用の印、およびそれらと同値な述語を前提にしない。
   - 独立な元の関係は、バイト列から宣言的に書き、lowering と検査器を呼ばない。持ち主の一意性、投影の展開、default と明示の対応も、元の宣言から直接読む。
   - **固定の前の洗い出し（C623 の教訓）**: 固定する前に、**実行側が要求している欄・本体・guard を一つずつすべて列挙し**、元側の関係がそれぞれを調べるようにして、隙間を塞ぐ。少なくとも、role の default の型と method の default の本体、採られた本体がどの宣言（role か `impl`）のものか、明示 member の型と role の署名の一致、role にない member、投影の展開で生じる新しい変数と名前つきの等式、その持ち主と span を含める。列挙と対応（欄または本体、実行側の要求箇所、元側に追加した条件）は報告に書く。
5. **この段で追加する義務**:
   - 展開後の実制約、予約、実書き込み、後状態の書き込み列は、元の RHS・持ち主・span と出力名から lowering が生産し、独立な元の規則の証拠と対応する。書き込み番地・issuer・完了印・現行の grant を、呼出し側から受け取らない。
   - 関連型の等式は、先に束縛しない（6.3）。出力が違うだけの二候補を、勝者と敗者に分けない。
   - default を取るのは、`impl` にその名前の member が無いときだけ。明示がある member に default を使った報告は拒否する。
   - 段 4 の前から保つ義務（通常の求解と端点の読み直しを K2 の前に行う、片向きの下界・上界だけで別名化しない、K2 は候補の選択や曖昧性より先、既存の遅延と未完了の扱い）は変えない。K2 の二通りの読み（モデルごとの戻りか、全モデルに共通の経路か）は決めないままにする。この断片で一致する場合は一致することを証明して定理の名前を報告に書き、分かれた場合はそこで止まって質問ノート（遅延案を先頭）を書く。
6. **例と対照（I-112）**: 固定の周に、固定した命題を、前提をすべて同時に満たす**実バイト列ファイル**に実際に当てはめる。
   - **正例**: 投影を含むもの。`impl` が member を省略して default を取るもの（関連型と method の両方を覆う）。明示した member が default に勝つもの。
   - **負例**（拒否されることを示す。元のファイルの欠陥は、新しい元側の前提を満たさないことも Lean で示す）: どの role も宣言しない member を指す投影、持ち主または span の違う予約・書き込み、明示があるのに default を使ったと偽る報告、明示した member の型の不一致。I-121 の対照のうち、この段に効くものは保つ。
7. **証明**: 固定した `Prop` の**両方向**を証明する。I-121 までの定理と部品は再利用する。個別の補題は、固定した定理の**名前のついた義務を一つ解く場合にだけ**前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
8. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノートで聞く。
9. **期限**: **I-122 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、次のどちらかを出す。
   - 固定した定理と、その focused な Lean ビルドと公理の監査。
   - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠（偽であれば反例）。
10. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、4 の固定した定理の仕事（3・5〜7 を含む）だけ。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-122 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-122 の後の指示待ち`、`report: <報告ファイル名>` にして終える。
11. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ遅延案を先に書いた質問ノートにする。

## I-123（2026-12-04）I-122 の後の待ちを解く。I-121 と I-122 の断片を一つに合成する

cycle 628 の `ScopedCanonicalProjectionDefaultsI122`（両方向、`scoped_canonical_projection_defaults_holds628`）を受け取る。この定理は、I-122 の 1 で許した、より小さい地上断片を土台にしたので、**I-121 の直接再帰と K2 を含まない。** C627 の I-121（`ScopedCanonicalRecursiveReleaseI121`）は、凍結した断片の範囲で独立監査を通った（`integration/m1-final` の `notes/design/supervisor-audit-2026-12-04-c627/`）。C628 の監査は走っている。結果はまだ出ていないので、監査を通ったものとして数えない。**I-116・C610・I-118・I-119・I-120・I-121・I-122 の凍結した命題は書き換えない。** 監査で欠陥が見つかった場合は、後の指示を優先する。**I-122 の後の待ちは解く。**

読むもの（`work/dots-main`）: `notes/handoff/dots-cycle-627.md`、`notes/handoff/dots-cycle-628.md`、`notes/design/i121-c627-premise-inventory.md`、`notes/design/i122-c628-premise-inventory.md`。`integration/m1-final` では、上の C627 の監査の `README.md`。

1. **目標**: 次の二つをすべて含む**一つの断片**を作る。
   - **I-121 のすべて**: 一件の実 release、単一の直接再帰 `my loop(n: rose) = {next: loop n}`（release した値から読んだ引数を渡す）、spec §10.21 による新しい求解、選出より前の K2、`label`（K2 で拒否）と `keep`（選出）。
   - **I-122 のすべて**: 持ち主が一つに決まる投影を一つ（出力専用の新しい型変数と、`where` の子の名前つきの出力の等式に展開する。元の持ち主と span を、予約と実書き込みまで保つ）、閉じた単純な default、明示 member が名前で default に勝つこと、候補性は head（通常の入力）だけで決めること。
2. **固定**: **I-123 を最初に読んだ周に、新しい `Prop` を新しい名前で一つ固定する。** 規律は I-121・I-122 と同じ。
   - この断片のすべての正準な元ファイルと実呼出し、および独立な元の証拠について、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。K2 で拒否される場合も、同じ両方向に含める。
   - 呼出し側が与えるのは**元ファイルのバイト列と出現**だけ。報告と配線は、照合される主張として受け取る。候補、適合モデル、成功の受領証、K2 の証明書、戻り経路、default の採用の印、展開済みの等式、およびそれらと同値な述語を前提にしない。
   - 独立な元の関係は、バイト列から宣言的に書き、lowering と検査器を呼ばない。
   - **固定の前の洗い出し（C623 の教訓）を先に行う**: 合成した断片で**実行側が要求している欄・本体・guard を一つずつすべて列挙し**、元側の関係がそれぞれを調べるようにして、隙間を塞ぐ。二つの目録の足し合わせで済ませず、合成で新しく通る分岐も含める。列挙と対応は報告に書く。
3. **証明**: 固定した `Prop` の**両方向**を証明する。I-121 と I-122 の証明と部品は、使えるところでは証明し直さずに再利用する。**どの相互作用が新しいか**（どちらの定理にもなく、合成で初めて閉じる義務）を、名前つきで報告に正確に書く。個別の補題は、固定した定理の名前のついた義務を一つ解く場合にだけ前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
4. **扱う相互作用**（それぞれ**実バイト列ファイル**で示す）:
   - 再帰を含む後続需要が届く `where` の側で、その `impl` の右辺が投影を使う。
   - 一つのファイルに、default を取る `impl` と、member を明示した `impl` の両方がある。
   - 投影と default があっても、K2 は候補の選出と曖昧性より先。
   - 投影の生成変数は、偽の K2 の戻り経路も別名も作らない。片向きの bound は向きのまま保つ。
5. **例と対照（I-112）**: 固定の周に、固定した命題を、前提をすべて同時に満たす実バイト列ファイルに実際に当てはめる。
   - **正例**: 投影を含む `label`（K2 で拒否）と、投影を含む `keep`（選出）。それぞれ default の側と明示の側。
   - **負例**（拒否されることを示す。元のファイルの欠陥は、新しい元側の前提を満たさないことも Lean で示す）: C628 の負例（I-122 の 6）と C627 の K2 の改変対照（I-121 の 6 と、その周の再生で試したもの）を、**合成した断片で走らせ直す**。加えて、**投影の生成変数を通る偽造の戻り経路**。
6. **K2 の二通りの読み**（モデルごとの戻りか、全モデルに共通の経路か）は、決めないままにする。合成した断片の fresh に求解した主要グラフで**今も一致することを証明し**、定理の名前を報告に書く。元の例で結果が分かれた場合は、**そこで止まり**、具体的な Yulang の例と、それぞれの読みでの結果を付けた質問ノート（`notes/questions/`、遅延案を先頭）を書き、どちらも選ばない。
7. **持ち主が二つになる投影**: I-122 の 3 と同じ規則（元の例が実際に現れたら、止まって質問ノートで聞く）。
8. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノートで聞く。
9. **期限**: **I-123 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、次のどちらかを出す。
   - 固定した定理と、その focused な Lean ビルドと公理の監査。
   - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠（偽であれば反例）。
10. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、2 の固定した定理の仕事（3〜7 を含む）だけ。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-123 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-123 の後の指示待ち`、`report: <報告ファイル名>` にして終える。
11. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ遅延案を先に書いた質問ノートにする。

## I-124（2026-12-04）I-123 の後の待ちを解く。先に C629 の監査の欠陥二つを閉じ、そのあと提案の段 5 の前半: 通常の入力を広げる

cycle 629 の `ScopedCanonicalProjectionRecursiveReleaseI123`（両方向、`scoped_canonical_projection_recursive_release_holds629`）を受け取る。I-121 と I-122 の断片は一つの実行に合成された。default の採用の印は、逆向きと実行側では前提ではない。C629 の独立監査（`integration/m1-final` の `notes/design/supervisor-audit-2026-12-04-c629/README.md`）が終わり、**凍結した命題は両方向とも証明されている**が、**欠陥が二つ見つかった**（下の A・B）。周報告の「default の採用の印は元側の前提にしていない」は、順方向については成り立たない。**I-116・C610・I-118・I-119・I-120・I-121・I-122・I-123 の凍結した命題は書き換えない。** 後の監査で欠陥が見つかった場合は、後の指示を優先する。**I-123 の後の待ちは解く。**

読むもの: `integration/m1-final` の上の C629 の監査の `README.md`。`work/dots-main` の `notes/handoff/dots-cycle-629.md`、`notes/design/i123-c629-premise-inventory.md`、`notes/design/dots-cycle-619-i117-wider-original-file-proposal.md`（段 5）。`integration/m1-final` の `spec/06-roles.md`（6.1〜6.3、章末の K2）と `spec/10-inference-core.md`（10.7、10.21、10.23）。

**順序: 第 1 段（A と B の修理）を先に行う。第 2 段（段 5 の前半の拡大）は、A と B の両方が閉じた後にだけ始め、第 1 段で直した `Prop` の上に作る。** 期限は段ごとに別に数える（9）。

### 第 1 段: C629 の監査の欠陥を閉じる

1. **欠陥 A（前提の制限の違反が残る）**: I-123 の順方向の `Authored` は、I-122・I-123 の規律に反して、次の欄を持つ証拠をまだ呼出し側に要求する。C628 の留保は残ったままである。
    - default の採用の印（`LeafOrigin.ty`・`.body` が持つ `Origin.isDefault`）。
    - 一致する inspection の記録（`SourceEvidence.demands : List (Seat × Inspection)` と `DemandsWritten`。各 hit の bit・owner・byte 位置を含む）。
    - 展開済みの予約の等式（`producer.projected`・`Inspection.reservation`・`blocked` と、`ReservationExact` の `namedEquation`）。

   **直し方**: **直した `Prop` を新しい名前で一つ固定する。** 元側の関係が量化するのは、バイト列から宣言的に読む生の宣言と出現の証拠だけにする。default の採用、実効の member の出典、一致する inspection の記録の順序つきの列、予約と展開済みの名前つき等式は、**バイト列から導き、結論または内部のデータとしてだけ現れる**。同じ内容を別の名前の欄や、同値な述語、検査器を呼ぶ前提で渡し直さない。**両方向を証明する。** I-123 の定理と部品は再利用してよい（監査が示すとおり、内部で作ってから既存の順方向を使う形でよい）。固定の周の報告に、元側の証拠の型の**全欄**を並べ、各欄がどのバイト列・出現の読みかを書く。**I-123 の命題と凍結した module は変えない。** 直した命題がそれに取って代わる理由（順方向の前提が規律を超えている）を、固定の周の報告に記録する。直した定理の公開の宣言には docstring を付ける（監査 5 節）。
2. **欠陥 B（spec との診断の抜け: K2 は曖昧性より先）**: 通常の関連型の出力（`type out = rose` の形）を持つ、同じ role の安全な head がもう一つ一致すると、その候補の inspection が平らな需要の形から外れて `none` を返し、K2 の結果より前に再生全体が止まる。再帰を調べる候補があるのに、**K2 の診断が失われる**（監査 4 節の対照）。spec 章 6 末の K2 は、一致する候補のどれか一つでも名前の無い構造的な再帰型を調べる必要があれば、安全な候補が何個あっても、曖昧性や選択より先に拒否する。宣言の順に依らない。

   **直し方**: **K2 の判定は、候補の inspection や本体の検査が再生を止められるようになる前に決める。** この head の形（通常の関連型の出力を持つ同じ role の head）を、直した断片に含める。**実バイト列ファイル**を一つ作り、固定した定理を前提を全部満たした状態で当てはめて、K2 の拒否が報告されることを示す。候補の順を入れ替えたファイルでも同じになることを示す。K2 の無い側（item を調べない `keep`）で二つの head が一致する場合は、いまの曖昧性の扱いを保ち、どちらかを勝者にしない。出力は候補を絞る条件にしない。
3. **C629 の対照を走らせ直す**: 公開済みの実ファイル replay・追加の改変 replay・三つの負例と、監査 4 節の独立な対照（安全な head に壊れた `str` の default を持たせた guard の順の対照を含む）を、直した断片で走らせ直し、結果が変わったものを名前を付けて書く。壊れた宣言を持つファイルで、宣言の検査の失敗と K2 のどちらを報告するかが spec の基本的な仕組みでも遅延でも定まらず、直した命題が決めを要求する場合は、止まって質問ノートを書く（10）。

### 第 2 段: 段 5 の前半、通常の入力を広げる（第 1 段が閉じた後にだけ始める）

4. **目標**: 直した合成の断片を、次の二つだけ広げる。
    - **role の head が、位置で書く通常の入力（名前なしの引数）を複数取る。** spec 6.2 のとおり、role 名の直後の型が最初の引数を埋め、後ろの型が残りを順に埋める。
    - **構造の head**（nominal でない head）。断片の型に既にあるもの（再帰の item の record）を使う。tuple は、断片の型に無ければ足さない。`list 'a` は spec では名前つきの型だが、引数を持つ constructor の head として、各位置で扱えるようにする。

   各位置は、**その位置の実引数の kind・端点と、同じ元の位置**から、正しい制約を生成する。**候補の選択は、通常の入力の head だけで行う**（全位置を見る）。**出力（名前つきの引数・関連型）は出力のまま**にし、候補を絞らず、曖昧さを解かない。I-123 の中身（一件の実 release、直接再帰、K2、一つの投影、default と明示の優先）は、直した形のまま全部保つ。
5. **範囲の外**: 可視性と読み込み、method の解決の優先順位、row・native・signed の位置、複数 release、安定化、同じ型変数を head の二箇所に使う impl（spec 6.3 の「選んだら等式を足す」の規則を足すことになる）、record の tail と同名の隠れた field、variant の head、不変な区間の一般の扱い（後の指示）。範囲の外は、言語で拒否するという意味ではない。head の record と goal の record は、field の集合が一致する形を断片にする。それより広い照合が元の例で必要になった場合は、spec の基本的な仕組みを先に確かめ、定まらなければ質問ノートを書く。
6. **固定**: **第 2 段の最初の周に、新しい `Prop` を新しい名前で一つ固定する。** 規律は I-123 と、第 1 段の直しに同じ。
    - この断片のすべての正準な元ファイルと実呼出し、および独立な元の証拠について、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。K2 の拒否も同じ両方向に含める。
    - 呼出し側が与えるのは**元ファイルのバイト列と出現**だけ。報告と配線は、照合される主張として受け取る。候補、適合モデル、成功の受領証、K2 の証明書、戻り経路、default の採用の印、inspection の記録、展開済みの等式、およびそれらと同値な述語を前提にしない。
    - 独立な元の関係は、バイト列から宣言的に書き、lowering と検査器を呼ばない。
    - **固定の前の洗い出し（C623 の教訓）を先に行う**: 実行側が要求する欄・本体・guard を**一つずつすべて**列挙し、元側の関係がそれぞれを調べるようにする。少なくとも、role の引数の数と `impl` の head・`where` の引数の数の一致、各位置の順と元の span、各位置の照合、両位置にまたがる型変数の捕捉、Paterson と出現回数の数え方、出力専用の変数の扱いを含める。
7. **証明**: 固定した `Prop` の**両方向**を証明する。I-123 と第 1 段の証明と部品は、使えるところでは再利用する。**どの相互作用が新しいか**を、名前つきで報告に正確に書く。少なくとも次を扱う。
    - 二つ目以降の位置にだけ再帰型が現れる場合の K2 と、K2 の戻り経路が引数の位置を区別すること。
    - ある候補が一つの位置の head では一致せず、別の位置の head の非変数 pattern が再帰型を調べることになる場合。照合の位置の順で結果が変わってはならない。この場合の K2 が spec の基本的な仕組みでも遅延でも定まらないなら、止まって質問ノートを書く。
    - `where` の子が複数の入力を持つ場合の、入力と投影の出力専用の変数の区別。
    - Paterson の条件（大きさは名前なしの引数の合計、出現回数も名前なしの引数だけ。spec 6.3）。宣言の拒否はこの断片の範囲内である。
8. **別の定理: 生成した制約の健全性と主要性**: 4 の断片とは別の定理として、**対応する正則 solver の断片について、生成した制約の健全性と主要性**を述べる（命題は 6 と同じ固定の周に固定する）。形は、各実引数の kind・端点と同じ元の位置の等式を生成し、正則解は元の制約を満たし、その断片の元の制約の任意の正則モデルを失わない（任意の解と比べて情報を捨てない）こと。spec §10.21（`solve_instances_exact`・`infer_principal_exact`）と §10.23 を再利用する。§10.21.4 は元の全体からのグラフの抽出を対象にしていないので、元の位置から solver の入力への接続はこの定理で示す。role の候補の選出まで主要性に含めて述べない。**主要性が、spec の定めていない前提を必要とする場合は、そこで止まり、質問ノート（遅延案を先頭）を書く。** その前提を黙って足さない。
9. **例と対照（I-112）**: 固定の周に、固定した命題を、前提をすべて同時に満たす**実バイト列ファイル**に実際に当てはめる。
    - **正例**: 二引数の head で、**片方の引数だけが候補を区別する**もの。**構造の head と nominal の head が両方当たる**もの（例: `impl R ({n: 'x}) 'y` と `impl R 'z rose` が同じ goal に当たる。spec 6.2 のとおり曖昧。一つの位置で構造と nominal が同じ確定した型に当たると仮定しない）。多引数の head で、**K2 が選出と曖昧性より先**に拒否するもの。
    - **負例**（拒否されることを示す。元のファイルの欠陥は、元側の前提を満たさないことも Lean で示す）: 引数の順を入れ替えると当たらない。**出力の位置を入力と取り違えれば当たる head**（出力が goal の引数と同じでも、入力が違えば当たらない）。引数の数の不一致。実引数の位置を取り違えた配線と戻り経路。Paterson の大きさの違反、出現回数の違反、出力専用の変数を `where` の子の入力に使う違反。
    - 第 1 段の対照のうち、この段に効くものは保ち、走らせ直す。

### 両方の段の約束

10. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ、具体的な Yulang の例を付けて、遅延案を先に書いた質問ノート（`notes/questions/`）にし、そこで止まる。**K2 の二通りの読み**（モデルごとの戻りか、全モデルに共通の経路か）は決めないままにし、直した断片と広げた断片の fresh な主要グラフで一致することを証明して定理の名前を報告に書く。元の例で結果が分かれた場合は止まり、それぞれの読みでの結果を付けた質問ノートを書く。**持ち主が二つになる投影**は、I-122 の 3 と同じ規則（元の例が実際に現れたら、止まって質問ノートで聞く）。
11. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノートで聞く。個別の補題は、固定した定理の名前のついた義務を一つ解く場合にだけ前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
12. **期限**: 段ごとに別に数える。
    - **第 1 段**: **I-124 を最初に読んだ周（直した命題の固定の周）を 1 周目として、3 周目の周報告が期限。** この期限は A と B（と 3 の走らせ直し）だけにかかる。期限には、直した定理と focused な Lean ビルドと公理の監査、または閉じていない最初の命題の名前と具体的な証拠（偽であれば反例）を出す。期限に A・B の両方が閉じていなければ、第 2 段は始めずに待つ。
    - **第 2 段**: A と B が閉じた後に始める。**段 5 の命題を固定した周を新しい 1 周目として、改めて 3 周目の周報告が期限。** 期限には、4〜7 の固定した定理と 8 の定理、focused な Lean ビルドと公理の監査、または閉じていない最初の命題の名前と具体的な証拠を出す。第 1 段が期限より早く閉じた場合は、第 1 段の残りの周を待たずに第 2 段を始めてよい。
13. **そのあとは待つ。** 第 2 段の期限の報告（定理が先に閉じた場合は、その報告）、または第 1 段が閉じなかった場合の第 1 段の期限の報告を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、最初の固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、この指示の固定した定理の仕事だけ。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-124 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-124 の後の指示待ち`、`report: <報告ファイル名>` にして終える。

## I-125（2026-12-05）I-124 を受け取り、待ちを解く。提案の段 5 の後半のうち一つだけ: 適用できる候補の間の method の優先順位（spec 6.4）

**I-124 を受け取る。** 第 1 段は cycle 631 で閉じた。第 2 段は、修正して別名で固定した `ScopedTwoOrdinaryStructuralInputsRepairedI124` が cycle 633 で両方向とも閉じた（`scoped_two_ordinary_structural_inputs_repaired_holds633`）。**監督役は、cycle 632 の質問ノート `notes/questions/2026-12-04-c632-i124-stage2-new-fixed-frame.md` の修理の方針（（a）各入れ子で最初のフィールド区切りを使う読み取り、（b）投影の holder は書かれた関連型宣言ちょうど一つを指す）を、事後に確認する。** C631 の第 2 段の固定版（`ScopedTwoOrdinaryStructuralInputsI124`）は、凍結したまま、反証済みのままにする。I-124 の独立監査は実行中で、**監査が欠陥を出した場合は、後の指示を優先する。** **I-116・C610・I-118・I-119・I-120・I-121・I-122・I-123・I-124 の凍結した命題は書き換えない。** **I-124 の後の待ちは解く。**

読むもの: `work/dots-main` の `notes/handoff/dots-cycle-631.md`・`-632.md`・`-633.md`、`notes/design/i124-c633/proof.md`、`notes/design/i124-stage2-repair-approved/README.md`、`notes/design/dots-cycle-619-i117-wider-original-file-proposal.md`（段 5）。`integration/m1-final` の `spec/06-roles.md`（6.1〜6.4、特に method の優先順位、role と `impl` の可視性・読み込み・呼び出し側の読み込み、章末の K2）、`spec/05-effects.md`（`x.method` の階層ごとの探索の項）、`spec/10-inference-core.md`（10.5.3、10.14）、`spec/02-declarations.md`（`with:` の method、companion module、重複定義）。

1. **目標（提案の段 5 の後半のうち、この一つだけ）**: I-124 の修正版の断片の上に、**適用できる候補の間の method の優先順位**を足す。受け手の型が分かる `x.method` について、spec が述べる規則は次のとおりである。spec にここに無い規則があれば、それに従う。
    - 探すのは、第 1 段が受け手の型に結びついた field と `with:` で定義した method、第 2 段が role の method、第 3 段が effect 行の method（6.4、確定）。**後ろの段は、前で見つからなかったときだけ調べる**（章 5 の `x.method` の項）。
    - 同じ段に複数の候補があれば曖昧（章 5 の同じ項、10.5.3）。同じ role の重複は候補の数を増やさず、順序は結果を変えない（10.14.1）。
    - 同じ role の中の、明示した member と default の関係（6.1）は、これまでどおり。これは段の優先順位とは別である。

   扱う例は、少なくとも、同じ名前の `with:`（companion）の method と role の method、受け手の field と role の method、上の段に候補が無いので role の段に進む場合、role の段の中の曖昧である。`with:` を持つ名目の宣言など、断片に無い形は、これらの正例に要る最小の分だけ足し、範囲の外を明記する。field と `with:` の method の同名のように、同じ段の曖昧と宣言の重複のどちらになるかが問題になる例は、spec を確かめてから扱う。10.14.1 は nominal・`with:` の側の探索の結果を入力としているので、**元ファイルのバイト列からその探索の結果を導くことは、この段の新しい義務である。**
2. **保つもの**: I-124 の修正版の中身は全部保つ。一件の実 release、直接再帰、**K2 は選出と曖昧性より先**、一つの投影、default と明示の優先、二つの通常の位置、構造の head。出力は候補を絞らず、曖昧さを解かない。上の段で決まる呼び出しでは、role の段は調べないので、その呼び出しから role の goal は作られず、role の候補の K2 も起きない。role の段に進んだ呼び出しでは、K2 は今までどおり、その goal の選出と曖昧性の結果より先に決め、宣言の順に依らない。
3. **spec が定めない優先の場合は、勝手に決めない。** この断片で現れた優先の場合が、spec の基本的な仕組みでも遅延でも定まらなければ、**止まって、具体的な Yulang の例を付けた質問ノート（`notes/questions/`、遅延案を先頭）を書き、待つ。** 固定の前に、少なくとも次の二つを spec で確かめる（定まると分かれば、根拠の箇所を報告に書いて進む）。
    - 受け手の型が分かっていて、同じ名前の method を持つ role が二つあるが、`impl` が当たるのは片方だけの場合。段の「候補」が、名前を持つ role なのか、`impl` が当たる role なのか。

      ```yulang
      role Left 'a:
          our x.show: str -> str
      role Right 'a:
          our x.show: str -> str
      impl Left rose:
          our x.show s = "left"
      // (rose::one).show "x"
      // Right rose の impl は無い。曖昧にするのか、Left に決めるのか。
      ```
    - 同じ名前の二つの role の曖昧と、片方の role の goal の K2 が同時に立つ場合の、どちらを報告するか。
4. **範囲の外**: 可視性と読み込み（呼び出し側の読み込みを含む。単一ファイルのまま）、effect 行の段、row・native・signed の位置、受け手の型が最後まで分からない呼び出し、`ref` と union の受け手、`with:` の外の dot を含む名前の method、receiver の無い member、複数 release、安定化。I-124 の 5 で範囲の外にしたものも、そのまま範囲の外。範囲の外は、言語で拒否するという意味ではない。
5. **固定**: **I-125 を最初に読んだ周に、新しい `Prop` を新しい名前で一つ固定する。** 規律は I-123・I-124 に同じ。
    - この断片のすべての正準な元ファイルと実呼出し、および独立な元の証拠について、受理される報告と実配線がある。逆に、受理されるすべての組に、対応する独立な元の証拠がある。K2 の拒否と曖昧の拒否も同じ両方向に含める。
    - 呼出し側が与えるのは**元ファイルのバイト列と出現**だけ。報告と配線は、照合される主張として受け取る。**候補、適合モデル、成功の受領証、K2 の証明書、戻り経路、default の採用の印、inspection の記録、展開済みの等式、優先順位の決定（当たった段、勝った member、曖昧の判定）**、およびそれらと同値な述語を前提にしない。
    - 独立な元の関係は、バイト列から宣言的に書き、lowering と検査器を呼ばない。
    - **固定の前の洗い出し（C623・C629 の教訓）を先に行う**: 実行側が要求する欄・本体・guard を**一つずつすべて**列挙し、元側の関係がそれぞれを調べるようにする。少なくとも、受け手の型の出所、field の宣言、`with:` の method の宣言と持ち主の型、公開の語（`our` / `my`）、同名の宣言、role の method の一覧と `impl`、各段の空と非空、呼び出しの引数と本体の型、配線に残る member の出典を含める。列挙と対応（欄または本体、実行側の要求箇所、元側の条件）は固定の周の報告に書く。
6. **証明**: 固定した `Prop` の**両方向**を証明する。I-124 の修正版の証明と部品は、使えるところでは再利用する。**どの相互作用が新しいか**を、名前つきで報告に正確に書く（少なくとも、段の決定と K2 の順、段の決定と default の採用、段の決定と二つの通常の位置・投影・release）。
7. **例と対照（I-112）**: 固定の周に、固定した命題を、前提をすべて同時に満たす**実バイト列ファイル**に実際に当てはめる。
    - **正例**: `with:` の method が同名の role の method に勝つもの、field が同名の role の method に勝つもの、上の段に候補が無く role の段で決まるもの。**優先の曖昧**（同じ段に二つの候補がある。例: 同名の method を持つ二つの role の `impl` が、どちらも受け手に当たる）。**K2 が role の段の優先の解決（選出と曖昧）より先**に拒否するもの。候補と宣言の順を入れ替えたファイルで結果が同じこと。
    - **負例**（拒否されることを示す。元のファイルの欠陥は、元側の前提を満たさないことも Lean で示す）: 上の段があるのに role の method を勝者とする報告と配線、曖昧なのに片方（宣言の先の方など）を勝者とする報告、別の型の `with:` の method や field を使う配線、当たった段の偽り、K2 の例を曖昧または成功とする報告、空または偽の戻り経路。
    - I-124 の対照のうち、この段に効くものは保ち、走らせ直す。
8. **意味の問い**: 問いを出す前に、spec の基本的な仕組み、または遅延する扱いで消えないかを確かめ、残る場合だけ、具体的な Yulang の例を付けて、遅延案を先に書いた質問ノートにし、そこで止まる。**K2 の二通りの読み**は決めないままにし、この断片の fresh な主要グラフで一致することを証明して定理の名前を報告に書く。元の例で結果が分かれた場合は止まる。持ち主が二つになる投影は、I-122 の 3 と同じ規則。
9. **固定した命題は変えない**: 固定した後で命題を変える必要が出たら、変える前に質問ノートで聞く。**固定した命題が反証された場合は、反証をそのまま残し、別名の修理を提案する質問ノートを書いて、返事を待つ。** 個別の補題は、固定した定理の名前のついた義務を一つ解く場合にだけ前進と数える。準備の共有・索引・キャッシュの線は閉じたままにする。
10. **期限**: **I-125 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、次のどちらかを出す。
    - 固定した定理と、その focused な Lean ビルドと公理の監査。
    - 閉じていない最初の命題の名前と、行き詰まりを示す具体的な証拠（偽であれば反例）。
11. **そのあとは待つ。** 期限の報告（定理が先に閉じた場合は、その報告）を公開したら止まり、inbox が変わっていなければ後続の仕事を自分で割り当てない。この指示がある間は、固定の周から期限後の待ちまで、`dots-standing-orders.md` の「inbox が変わっていなければ、前回の続きをする」（手順 7）、「1 時間みっちり使う」（手順 8）、「余り時間の仕事」への移動より、この指示を優先する。期限までの周で続けてよいのは、この指示の固定した定理の仕事だけ。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-125 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-125 の後の指示待ち`、`report: <報告ファイル名>` にして終える。

## I-126（2026-12-05）I-124 の監査を受け取る。I-125 を続ける前に、残った欠陥二つ（`RawMulti` の証拠の前提、solver グラフと元の端点の接続）を閉じる

I-124 の独立監査（`integration/m1-final` の `notes/design/supervisor-audit-2026-12-05-i124/README.md`、commit `6bad177ef`）が終わった。**第 1 段と第 2 段は、凍結した quantifier の範囲で証明済みとして受け取る。** focused な厳格ビルドは通り、公理は標準の三つだけである。ただし**範囲の欠陥が二つ残る**（下の A・B）。**I-116・C610・I-118・I-119・I-120・I-121・I-122・I-123・I-124 の凍結した命題は書き換えない。** I-125 の命題を I-126 を読む前に固定していた場合は、それも書き換えない。後の監査で欠陥が見つかった場合は、後の指示を優先する。

**承認の記録について**: 監査 3 節の 15:49 UTC の承認の件は**解決した**。持ち主が、その承認を自分が送ったことを監督役に直接確認した。**今後、承認を記録するときは、inbox の記述か質問ノートへの返事を引用して残す。**

**順序: A と B の修理を I-125（method の優先順位）より先に行う。I-125 は取り消さず、I-126 の後に順番を待つ。** I-125 の作業を始めていた場合は、そこで区切って I-126 に移る。I-125 の期限の周は、I-126 の間は数えない。

読むもの: `integration/m1-final` の上の I-124 の監査の `README.md`（特に 2 節の末と 4 節）。`work/dots-main` の `notes/handoff/dots-cycle-631.md`・`-632.md`・`-633.md`、`notes/design/i124-c633/proof.md`。`integration/m1-final` の `spec/06-roles.md`（6.1〜6.3、章末の K2）と `spec/10-inference-core.md`（10.21、10.23）。

1. **欠陥 A（I-124 の 6 の前提の制限を超えている）**: `RawMulti` の末尾の二つの連言 `((∃ i,PairMatch f left right i) ∨ RawCycleAtPosition f left right) ∧ RawProjectionPhase f p x left right` は、「一致する候補があるか、再帰を調べる」という**宣言的な証拠を、順方向の前提として**要求する。根の持ち主でない投影の枝は `PairWhereReaches` も要求する。検査器を呼ばない関係ではあるが、候補の存在や K2 相当の到達を呼出し側が与えている。そのため、二つの宣言が整っていても一致が無い呼出し（監査の、実引数だけを入れ替えた例）には、この interface に報告が無い。

   **直し方**: **呼出し側の入力は、元ファイルのバイト列と出現だけにする。** 展開済みの等式、決定、検査器が計算する証拠は前提にしない。**一致か循環かの事実は、検査器がバイト列と出現から計算し、宣言的な関係との同値を定理として証明する。** 同じ内容を、別の名前の欄、同値な述語、検査器を呼ぶ前提で渡し直さない。計算した事実が偽になる呼出し（一致も循環も無い場合、消費側の投影に到達しない場合）も、前提で定義域の外に出さず、計算の結果として固定した命題の中で扱う。**固定の前に、guard を一つずつ列挙した前提の洗い出しを行う**: 直した元の関係の全欄と全連言、実行側の全 guard を並べ、各項がバイト列・出現のどの読みか、実行側のどこが要求するかを固定の周の報告に書く。
2. **欠陥 B（solver グラフが元ファイルに結びついていない）**: `actual_position_principality_holds631` は本物の §10.23 の solver を呼ぶが、`positionEqualities` が作るのは、常に slot の組 `0,1` と `2,3`（kind は `.ordinaryValue`）の四 slot の固定グラフで、**どの元ファイルでも同じ**である。バイト列から復元した物理的な端点と solver の slot を結ぶ証明が無いので、主要性は実際の元ファイルに結びついていない。

   **直し方**: 次のどちらかを行い、**どちらを取ったかを報告に明記する。**
    - （a）各ファイルで復元した物理的な端点から solver グラフを作り、端点から slot への対応を証明する。
    - （b）受理されるすべての入力について、固定のグラフが復元した端点の像であることを証明する。

   どちらの場合も、端点と slot の関係を明示し、復元した入力と需要の側のモデル対応を述べて、§10.21・§10.23 の定理につなぐ。抽象的な slot の等式についての主要性に主張を狭めるだけでは、この欠陥は閉じない。
3. **固定**: 規律は I-124 に同じ。**I-126 を最初に読んだ周に、新しい `Prop` を新しい名前で固定する。** 1 の洗い出しは固定の前に済ませる。凍結した命題と module は編集しない。独立な元の関係は、バイト列から宣言的に書き、lowering と検査器を呼ばない。I-124 の修正版の中身（一件の実 release、直接再帰、K2 は選出と曖昧性より先、一つの投影、default と明示の優先、二つの通常の位置、構造の head）は全部保つ。
4. **証明と確認**:
    - 固定した `Prop` の**両方向**を証明する。既存の証明と部品は再利用してよい。
    - **実バイト列の fixture** に、固定した定理を前提を全部満たした状態で当てはめる。**少なくとも一つは、端点がいまの四 slot の例と異なる fixture** にする。
    - **改変の対照**を走らせ、拒否されるものと結果が変わるものを名前を付けて書く。端点・slot の取り違えと、一致も循環も無い呼出しを含める。
    - **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は標準の三つ（`propext`・`Classical.choice`・`Quot.sound`）だけ。`sorry` と `native_decide` は使わない。
5. **意味の問い**: A か B の直しに、spec が定めていない言語の意味の決めが要る場合は、**質問ノート（`notes/questions/`、具体的な Yulang の例を付け、遅延案を先頭）を書き、その項は止める。** 答えを仮定して進めない。もう一方の項は、その決めに依らない範囲で続ける。固定した命題を変える必要が出た場合は変える前に質問ノートで聞き、反証された場合は反証を残して返事を待つ。
6. **期限とそのあと**: **I-126 を最初に読んだ周（固定の周）を 1 周目として、3 周目の周報告が期限。** 期限には、固定した定理と focused な Lean ビルドと公理の監査、または閉じていない最初の命題の名前と具体的な証拠（偽であれば反例）を出す。**A と B の両方が閉じたら、I-125 に進む。** I-125 の固定がまだなら I-125 の 5 に従って固定し、固定済みなら続きから行う。I-125 の「保つもの」は、I-126 で直した版を含めて保つ。固定済みの I-125 の命題を I-126 の直しのために変える必要がある場合は、I-125 の 9 に従う。A か B が閉じなかった場合や質問ノートの返事を待つ場合は、報告を公開して待ち、I-125 には進まない。
    - `integration/m1-final` の取得と inbox の確認、心拍と復旧の約束は変えない。待ちの回は、起動直後に心拍を出し、報告には「I-126 の後の指示待ち」とだけ書いて公開し、心拍を `status: completed`、`activity: 待機中: I-126 の後の指示待ち`、`report: <報告ファイル名>` にして終える。

## I-127（2026-12-05）C635 の質問への回答: I-126 の B の括弧を二箇所だけ直し、別名で固定することを承認する

cycle 635 の A の `written_only_i126_holds635`（`ScopedWrittenOnlyMultiI126635`）と、固定した B の反証 `frozen_physical_model_bridge_refuted635`・合成命題の反証 `frozen_i126_combined_refuted635` の報告を読んだ（`work/dots-main` の `notes/handoff/dots-cycle-635.md`）。質問は `notes/questions/2026-12-05-c635-i126-physical-implication-scope.md`。**I-126 の後の待ち（cycle 636〜639）は解く。**

**承認: 持ち主と監督役は、質問のとおりの最小の修理を承認する。** この承認を記録するときは、この I-127 の項、その commit、inbox の該当する行を引用する。

読むもの: `work/dots-main` の `notes/handoff/dots-cycle-635.md`、上の質問ノート、`notes/design/i126-c635/inventory.md`。

1. **新しい B を別名で固定する。** 変えるのは、モデル対応の二箇所の括り方だけである。
    - `PhysicalAssignment … → (Meaning … ↔ solver.Models …)`
    - `PhysicalAssignment … → ShapeAnchored … → (RecoveredTypes … ↔ solver.Models …)`

   **ほかは何も変えない**: 命題の制約、spec、K2、出力の扱い、端点番号の設計はそのままである。**A の宣言はそのまま再利用する。** 新しい名前を作るのは、新しい B と、B と A の合成だけである。**固定済みの B、合成命題、その反証は、記録として変えずに残す。**
2. **固定の前の確認**: いつもどおり、新しい B の guard を一つずつ短く洗い出す。あわせて、**I-126 の下で固定したすべての `Prop`** に、含意と iff の結合の強さによる同じ種類の取り違えがほかにないかを調べる。**何を調べたか（`Prop` の名前と箇所）を報告に書く。**
3. **証明と確認**:
    - 新しい B の**両方向**を証明し、A との合成を閉じる。
    - **実バイト列の fixture** に当てはめる。反証に使った入れ子の fixture では、新しい B が正しく成り立つか、正しく拒否することを示す。直接の右側再帰の fixture（`direct_right_bytes_and_physical635` のファイル）にも当てはめる。
    - **改変の対照**を走らせる。
    - **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は標準の三つ（`propext`・`Classical.choice`・`Quot.sound`）だけ。`sorry` と `native_decide` は使わない。
4. **期限**: I-126 の数え方を続ける。cycle 636〜639 は持ち主の返事を待っていた回なので、dot の周には数えない。**I-127 を読んでから、作業の周 2 回以内に報告する。**
5. **そのあと**: 直した B と合成が閉じたら、報告を公開し、**監督役の監査を待ってから I-125 を始める。** それまで I-125 の期限の周は数えないままにする。待ちの回の約束は I-126 の 6 に同じで、報告には「I-127 の後の指示待ち」と書き、心拍の `activity` は `待機中: I-127 の後の指示待ち` にする。
6. **意味の問い**: 新しい意味の問いが出た場合は、質問ノート（`notes/questions/`、具体的な Yulang の例を付け、遅延案を先頭）を書き、その項だけを止める。

## I-128（2026-12-05）C640 を受け取る（I-126 の A・B は述べた範囲で閉じた）。I-125 の method の優先順位を最初から再開する

**C640 を受け取る。** I-126 の欠陥（A）と（B）は、**それぞれの述べた範囲の中で閉じた**: 一件の release、一つの投影、二つの通常の位置、solver の正則な等式。A は `ScopedWrittenOnlyMultiI126635`（`written_only_i126_holds635`）である。B は I-127 で承認した最小の修理を別名で固定した `ScopedPhysicalModelBridgeI127640`（`physical_model_bridge_i127_holds640`）で、A との合成は `ScopedWrittenAndPhysicalI127640`（`written_and_physical_i127_holds640`）である。固定の commit は `817646a68`、証明の commit は `1f929bacf`。根拠は `integration/m1-final` の C635 の監査 `notes/design/supervisor-audit-2026-12-05-c635/README.md`（commit `2197e7882`）と、C640 の監査 `notes/design/supervisor-audit-2026-12-05-c640/README.md`。固定済みの旧 B、旧合成、その反証は、記録として変えずに残す。**I-127 の後の待ちは解く。** 後の監査で欠陥が見つかった場合は、後の指示を優先する。

読むもの: 上の二つの監査の `README.md`、`work/dots-main` の `notes/handoff/dots-cycle-640.md`、`notes/design/i127-c640/inventory.md`。あわせて I-125 の「読むもの」（この inbox の L1444）。

1. **I-125 を最初から再開する**: 提案の段 5 の後半のうち一つだけ、適用できる候補の間の method の優先順位（spec 6.4）。**I-126・I-127 の間止めていた I-125 の周の数え方は、ここから再開する。** cycle 636〜639 は数えない。I-125 はまだ固定も開始もしていないので、**I-128 を読んで I-125 の固定を行う周が 1 周目**で、期限は I-125 の 10 のとおり 3 周目の周報告。
2. **I-125 の要件は書き換えない。** 本文はこの inbox の L1440–L1484 を読む。主な要件の場所: 目標（L1446–L1451）、保つもの（L1452）、spec が定めない優先の場合の扱いと固定の前に確かめる二つ（L1453–L1466）、範囲の外（L1467）、固定と元側の前提の制限、固定の前の洗い出し（L1468–L1472）、両方向の証明と新しい相互作用の名指し（L1473）、実バイト列の正例・負例（L1474–L1477）、意味の問いと固定した命題の扱い（L1478–L1479）、期限と期限後の待ち（L1480–L1484）。
3. **土台**: **I-127 の合成定理 `written_and_physical_i127_holds640`（`ScopedWrittenAndPhysicalI127640`）の上に積む。** 反証された I-126 の固定の `Prop`（旧 B `ScopedPhysicalModelBridgeI126635` と旧合成 `ScopedWrittenAndPhysicalI126635`）の上には積まない。I-125 の「保つもの」は、I-126 と I-127 で直した版を含めて保つ: 呼出し側の入力は元ファイルのバイト列と出現だけで、一致か循環か、投影の到達は検査器が計算し、solver グラフは復元した物理的な端点に結びつく。**I-116・C610・I-118 から I-127 までの凍結した命題と module は書き換えない。**
4. **後で扱う範囲の項目（いまは行わない）**: C635 の監査（1〜2 節の「Scope of the remaining producer evidence」）が指摘したとおり、A には producer 側の前置きの前提が残っている（書かれた head の一致がただ一つであること、名目の名前の一致）。これを外すのは、**後の段 5 の、入力を広げる仕事**に属する。**I-125 が要求しない限り、I-125 の中では手を付けない。** I-125 の固定や証明がこれを外すことを要求すると分かった場合は、**質問ノートを書いて、その項を止める。**
5. **いつもの規律**:
    - 固定の前の guard の洗い出し、別名での固定、固定した `Prop` の**両方向**の証明。
    - **実バイト列の fixture** に、固定した定理を前提を全部満たした状態で当てはめる。
    - **改変の対照**を走らせ、拒否されるものと結果が変わるものを名前を付けて書く。
    - **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は標準の三つ（`propext`・`Classical.choice`・`Quot.sound`）だけ。`sorry` と `native_decide` は使わない。
6. **意味の問い**: spec が定めていない意味の決めが要る場合は、質問ノート（`notes/questions/`、具体的な Yulang の例を付け、遅延案を先頭）を書き、**その項だけを止める。** 答えを仮定して進めない。ほかの項は、その決めに依らない範囲で続ける。固定した命題を変える必要が出た場合は変える前に質問ノートで聞き、反証された場合は反証を残して返事を待つ。

## I-129（2026-12-05）C642 の質問への回答と I-125 の固定

`work/dots-main` の `notes/questions/2026-12-05-c642-i125-known-method-role-priority.md` と `notes/handoff/dots-cycle-642.md` を読んだ。**持ち主の回答は次のとおり。**

1. **ケース 1 は `Visit` に決まる。** spec 6.2 の「`impl` の中の `our` が候補として公開される」で既に決まっており、持ち主も確認した。既知の受け手では、受け手と通常引数に head が当たる可視の `impl` が候補で、`impl` のない `Guest` には候補がない。可視の role の名前を数えるのは SCC が安定しても受け手が未知の場合だけである。[spec 6.4（`spec/06-roles.md` L289–L305）](../../spec/06-roles.md)
2. **ケース 2 は role をまたいでも K2 の拒否が先。** 既知の受け手で role の段に進んだら、同名の method を宣言するすべての role の可視の `impl` を照合する。`Visit` の head が名前の無い構造的な再帰型の constructor を調べるので、`Guest` が安全でも、曖昧性の判定や選択より先に「再帰型のため解決できない」と拒否する。安全な候補の数や宣言順には依らない。[spec の K2 の追記（`spec/06-roles.md` L525–L526）](../../spec/06-roles.md#確認してほしい点)

dot は C642 の質問ノートに、この I-129 と上の spec の該当箇所を回答の参照として追記する。

1. **この意味で I-125 の `Prop` を別名で固定する。** 土台は `ScopedWrittenAndPhysicalI127640`。I-128 の数え方どおり、固定を行う周が 1 周目で、3 周目の周報告が期限である。
2. **固定する前に、guard ごとの前提を一つずつ洗い出す。** 呼び出し側の入力は元ファイルのバイト列と呼び出しの出現だけとし、固定した命題の両方向を証明する。
3. **実バイト列の fixture に当てはめる。** I-125 の例に加えて、C642 の `one-impl-two-role-names.yu` は `Visit` の選出、`one-role-k2-other-role-safe.yu` は K2 拒否を確かめる。宣言順を反転した `same-role-k2-reordered.yu` でも K2 拒否となることを確かめ、I-125・I-128 の改変の対照も走らせる。
4. **厳格ビルド**（I-128 と同じ）。Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry` と `native_decide` は使わない。
5. **role 内の K2 優先と段の順序は問い直さない。** field/`with:` → role → effect 行の順を守る。上の段で method が決まる呼び出しでは role の段を調べず、その段の候補による K2 は起きない。

## I-130（2026-12-05）C643 の独立監査を受け取る。上の段の曖昧、default の元位置、範囲の記載を直す

[C643 の独立監査](../design/supervisor-audit-2026-12-05-c643/README.md)を受け取る。**点 1（固定と土台）、点 4（固定した命題の両方向）、点 5（厳格検証）は合格。** 点 2 は断片の制限つきの合格である。`RawProducerWritten` と `RawLeafWritten` の書かれた producer head の一意一致は I-128 の例外として残っている。この前提を外す仕事は後の入力の拡大に残す。点 3 では C642 の role 段と順序の対照、上の段の別名の例、同名で呼べない構造 field が role 段を遮る例は通ったが、同じ段の名目 field と `with:` の衝突で欠陥が出た。点 6 には default の元位置と handoff の範囲の欠落がある。

**順序: A〜C の修理を先に行う。** `ScopedKnownMethodPriorityI125643`（固定 `b3c52c7b8`、証明 `61a455890`）とその証明は記録として残し、編集しない。I-131 は I-130 が閉じ、監督役が I-130 の独立監査を push するまで発効しない。

読むもの: 上の監査 README の全体（特に 2・3・6 節）、`work/dots-main` の `notes/handoff/dots-cycle-643.md` と `notes/design/i125-c643/guard-inventory.md`、この inbox の I-124〜I-129。spec は [5.8](../../spec/05-effects.md#L225-L231)、[6.4](../../spec/06-roles.md#L279-L289)、[10.5.3](../../spec/10-inference-core.md#L232-L237)、[2.5](../../spec/02-declarations.md#L220-L239) と [6.1](../../spec/06-roles.md#L15-L29) を読む。

1. **欠陥 A（同じ段の曖昧）**: 名目の field と同名の `with:` の method があっても C643 は受理し、field を調べず companion を選ぶ。spec 5.8・6.4・10.5.3 のとおり、field と `with:` は同じ第 1 段の候補として数え、二つあればその呼び出しを曖昧エラーにする。この曖昧で role の段には進まない。spec 2.5 の重複定義は companion module の合流で生じる同名の宣言についての規則である。この衝突に宣言時の禁止は足さない。既存の宣言規則がこの形に当たると分かった場合は、その条項を報告に引用する。
2. **欠陥 B（default の元位置）**: producer の root と二つの leaf の `impl` 行を prefix に置いても、default の宣言元の role の行がそこに収まるとは限らない。監査の二つのファイルでは `RightLabel` を後ろへ移しても受理され、保持した default の型・本体の span は `Source2.shadow` の位置を指したままになる。保持する release と read の出典について、default の宣言元を含めて、型・本体の span を**元ファイルのバイト列から再計算し、同じ元バイト列と照合する**。書き換えた前置きの座標をそのまま持ち越さない。default の採用と宣言の可否は spec に従う。
3. **欠陥 C（上の段のファイル範囲の記載）**: 固定する元の関係、guard の表、handoff に、監査 6 節の制限二つを明記する。
    - 上の段の受け手を認識するファイルでは、`validMultiArities` が、**すべての二引数 `impl` の role が、呼び出された名前の method を宣言する**ことを要求する。呼び出し名の method を宣言しない role の `impl` が一つでもあれば、各宣言の静的検査に通っても、このファイルの guard に通らない。
    - 上の段の元の関係が `WrittenUpperMember` を要求し、role 段が旧文法だけを読むため、**関数 field または名目の companion を持つ拡張形で、呼び出し名に合う上の段の member がない場合、role 段への fallback はこの断片の外**である。可視で当たる role の `impl` があっても同じである。

   二つとも断片の制限として記載し、言語全体の制限にはしない。監査の `upper-unrelated-visible-impl.yu` と `companion-requested-member-missing.yu` で境界を確かめる。
4. **洗い出しと固定**: I-130 を最初に読んだ周に、実行側の全欄・本体・guard を一つずつ元の関係の条件と対応させてから、**新しい `Prop` を別名で一つ固定する**。その表は固定の周の報告に載せる。第 1 段の各候補と曖昧、default の元の宣言・型・本体と保持する出典、C の両制限を表に含める。入力は元ファイルのバイト列と呼び出しの出現だけ。報告と実配線は照合する主張とし、候補、選出、K2、戻り経路、default の採用、適合モデル、展開済みの等式やそれらと同値な述語を入力に足さない。I-128 の producer 側の例外を明記する。独立な元の関係はバイト列から宣言的に書き、lowering と検査器を呼ばない。受理された報告・実配線と元の関係の**両方向**を、曖昧と K2 の拒否も含めて証明する。
5. **実バイト列の fixture と改変の対照（I-112）**: 固定の周に、監査が使った元の UTF-8 バイト列で、該当する前提を満たして固定命題を当てはめる。
    - `companion-field-and-method-share-name.yu` は、呼び出しで曖昧として拒否する。companion を勝者とした旧報告と配線は退ける。
    - `upper-field-wins-late-default-holder.yu` と `upper-companion-wins-late-default-holder.yu` は、spec が拒否を求めるなら根拠を示して拒否し、受理するなら default の型・本体の span が指す元バイトを両方確かめる。旧い座標への差し替えは拒否する。
    - C642 の `one-impl-two-role-names.yu` は `Visit` の選出、`one-role-k2-other-role-safe.yu` と `same-role-k2-reordered.yu` は K2 拒否を保つ。C643 および C635・C640 の既存の対照は、A・B で修正する結果を除いて同じ結果を確かめる。上の段で決まる場合に role の goal と K2 が生じないこと、role 段で K2 が選出・曖昧に先立つことも保つ。
    - 上の衝突一件と default 移動二件の実バイト列で、旧い `ScopedKnownMethodPriorityI125643` 自体に反例があるかを調べる。あれば反証を Lean で示して記録に残す。旧命題の量化と結論の範囲で反証にならない場合は、旧検査が実際に受理したものと、どの義務が旧命題に欠けていたかを報告する。
6. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry` と `native_decide` は使わない。
7. **意味の問い**: spec の基本規則と遅延で決まるかを先に確かめる。なお未決なら、具体的な Yulang の例と選択肢を示し、遅延案を先頭に置いた質問ノート（`notes/questions/`）を書き、その項だけを止める。ほかの項は、その決めに依らない範囲で進める。
8. **期限とそのあと**: **固定の周を 1 周目とし、3 周目の周報告が期限。** 固定した定理と focused な厳格ビルドと公理監査を報告する。閉じていなければ、最初に残った命題の名前と具体的な証拠（偽なら反例）を報告する。報告後は I-130 の独立監査を待つ。

## I-131（2026-12-05）提案の段 5 の次の一つ: 呼び出し側の `impl` の読み込みと可視性

**I-132 が閉じ、監督役が I-132 の独立監査を push し、`integration/m1-final` にその監査が現れた時点で I-131 が有効になる。** それまでは I-131 の固定も作業周の計数も始めない。

読むもの: `work/dots-main` の `notes/handoff/dots-cycle-643.md`、`notes/design/i125-c643/guard-inventory.md`、`notes/design/dots-cycle-619-i117-wider-original-file-proposal.md`（L51–L54）。この inbox の I-124〜I-130 と、`integration/m1-final` の C635・C640・C643・I-130 の監査の README も読む。

1. **目標（段 5 のこの一つだけ）**: 既知の受け手の role 段で、`impl` の候補を、その `impl` を含むファイルの実際の読み込みと、具体化した呼び出し側での可視性で絞る。C619 の段 5（L51–L52）にある「外側可視性」の一歩である。根と、対応する断片で到達した `where` の子を、同じ具体化位置から調べる。
    - [spec 6.2 L60](../../spec/06-roles.md#L60) は `impl` 内の `our` が候補に出す member、`my` が helper であることを定める。[L71–L75](../../spec/06-roles.md#L71-L75) はファイルの読み込みを必要条件とし、読み込み後は通常の module 可視性に従うこと、根と入れ子の `where` を具体化側で探すこと、同じ role・型の二つの `impl` が同じ場所から候補になれば曖昧であることを定める。辞書の出典は実際に具体化した側の `impl` に結ぶ。
    - [spec 2.2 L110–L118](../../spec/02-declarations.md#L110-L118) の `my`（module 内）、`our`（同じ band 内）、`pub`（band の外へ公開）と、[2.3 L145–L148](../../spec/02-declarations.md#L145-L148)・[L160–L171](../../spec/02-declarations.md#L160-L171) のファイル形式の `mod` と親子の可視性を使う。名前の明示的な取り込みは [2.4 L184–L195](../../spec/02-declarations.md#L184-L195) の範囲で読む。standalone `impl` の可視性の語の位置は[構文リファレンス](../../syntax-reference/ja/src/statements/impl-shell.md#L12)を参照する。
    - [spec 6.4 L287–L289](../../spec/06-roles.md#L287-L289) と [章末 K2 L523–L526](../../spec/06-roles.md#L523-L526) の順序を使う。上段で決まる場合は role の goal を作らない。role 段では、読み込まれ、具体化位置から可視な `impl` を照合し、その範囲で K2、選出・曖昧を判定する。
2. **範囲と土台**: 同じ band の entry file と、直下に書かれた `mod name;` で読む少数の `name.yu` に絞る。一意な直接パスと、この断片で要る明示的な名前の参照・`use` を扱う。role・nominal の宣言の出典が一意に書面で分かり、C643 の既知受け手と二つの通常の位置に収まる例を使う。呼び出しの出現は元ファイルとその中の位置で区別する。候補の欠落・曖昧・K2 を含め、選出の成否で文法範囲を切らない。
    - 土台は **I-130 で閉じた修正版の定理**と、その下の **`written_and_physical_i127_holds640`**（`ScopedWrittenAndPhysicalI127640`）。既存の単一ファイルの対照を残し、一件の実 release、一つの投影、二つの普通の位置、default と明示の優先、実端点と正則 solver の対応を保つ。別ファイルの宣言・辞書・where の出典は元ファイルと元 span に結ぶ。既存の凍結命題は参照として残す。
    - C635・C640 の監査が記録した producer 側の前置き（`RawProducerWritten`・`RawLeafWritten` の書かれた head の一意一致、`RawReads`・`RawAgreement` の nominal 名の一致）は、既存の一件の release の断片条件として明記する。今回の loader と可視性はこの前置きに依存する新たな前提を増やさず、前置きの証拠が要る箇所は元バイト列から復元する。前置きの条件自体を外す仕事は、後の入力の拡大に残す。
    - 範囲の外は、band をまたぐ解決、一般の import・再公開・読込み順・module の統合、未知の受け手、effect 行の段、row・native・signed の位置、複数 release、安定化とする。
3. **固定の前に guard を一つずつ洗い出す。** 読み込みの元宣言と対象のファイル、module・band・具体化位置、名前の束縛と可視性、`impl` の元ファイル・role・member・head・where の各出現、候補の空と複数、上段、K2、辞書と実配線まで、実行側が読む全欄・全 guard を独立な元の関係の箇所と対応させる。固定の周の報告にその表を載せる。
4. **別名で一つ固定し、両方向を証明する。** 入力は元ファイル群の実 UTF-8 バイト列（ファイルを区別できる形）と元の呼び出しの出現だけ。読み込み済み集合、可視候補、具体化位置の環境、選出・K2・戻り・投影・default の証拠、適合モデル、展開済み等式や同値な述語を入力の前提に足さない。元の関係はバイト列を宣言的に読み、lowering と検査器を呼ばない。順方向では独立な元の結果に対応する受理可能な報告と実配線を得る。逆方向では受理されたすべての組から、同じファイル群・同じ具体化位置の独立な元の結果と元出典を復元する。候補なし・曖昧・K2 の結果もこの両方向に含める。
5. **実バイト列の例と対照（I-112）**: ファイル群を実際に読み、該当する前提を全部満たして固定した定理を当てはめる。
    - **正例**: 呼び出し側で直接読み込んだ同じ band の別ファイルにある、一つの可視で当たる `our impl` を選ぶ。`pub impl` でも同じ band 内から選べることを対照で示す。辞書と配線からそのファイル・宣言の位置まで辿れることを示す。書面上の読み込みが異なる二つの呼び出し側で、同じ需要の候補が変わる対照を置く。各根で使った可視範囲を記録し、子の `where` に到達する例では同じ根の範囲で解くことを確かめる。
    - **負例**: 同じ `impl` のファイルが実在しても読み込まなければ候補なし。同じファイルを読み込んだまま、`our impl` を `my impl` に替えると、その module の外の呼び出しからは候補にならない。`impl` 本体の member の `our` は両方の例で同じにする。別ファイルの二つの安全な `impl` が同時に当たれば曖昧。K2 を起こす head を持つファイルの読み込みだけを切り替え、安全な候補の選出と K2 拒否を対にする。両候補が可視な場合は順を反転しても同じ結果を得る。
    - **改変の対照**: 未読込みの `impl` を足した候補列、可視な `impl` の落ちた候補列、定義側や別の呼び出し側の範囲を流用した報告、別ファイルの同じ綴り・ordinal に出典を差し替えた辞書または配線を拒否する。上段で決まる C643・I-130 の対照も走らせ直し、role の goal や K2 を生じないことを確認する。各対照の名前と結果を報告する。
6. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は標準の三つ（`propext`・`Classical.choice`・`Quot.sound`）だけ。`sorry` と `native_decide` は使わない。定理と実ファイルへの適用を確認し、監査した宣言と範囲を書く。
7. **意味の問い**: spec の基本規則と遅延で決まるかを先に確かめる。なお未決なら、具体的な Yulang の例と選択肢を示し、遅延案を先頭に置いた質問ノート（`notes/questions/`）を書いて、その項だけを止める。K2 の二通りの読みは I-125 の 8 と同じ扱いとする。既存の固定命題の変更が要る場合も、先に質問ノートを出す。反証は記録に残す。
8. **期限とそのあと**: I-131 の発効後、**命題を固定した周を 1 周目、3 周目の周報告を期限**とする。固定した定理・focused な厳格ビルド・公理監査を報告する。閉じていなければ、最初に残った命題の名前と具体的な証拠（偽なら反例）を報告する。報告後は次の inbox の指示を待つ。

## I-132（2026-12-05）C645 の独立監査を受け取る。I-131 の前に role 段の保持 release の元位置を直す

[C645 の独立監査](../design/supervisor-audit-2026-12-05-c645/README.md)を受け取る。**上の段について 8 点すべて合格。I-130 の A と C は閉じた。B は上の段の fixture について閉じた。** 旧 `ScopedKnownMethodPriorityI125643` についての dot の見立てを受け取る。C643 で受理された三つの組には旧命題どおりの証拠があり、旧命題への反例にはならない。同じ段の曖昧と、保持した子の出典を元バイト列に結ぶ義務が旧い結論に欠けていた。

**順序: role 段に残った B の欠陥を先に直す。** `ScopedKnownOriginalI130645` とその証明は、引き継いだ role 段の結論を含めて記録として残し、編集しない。I-131 は引き続き待ちとする。**I-132 が閉じ、監督役が I-132 の独立監査を push し、`integration/m1-final` にその監査が現れた時点で発効する。** これを I-130 の監査を待つ旧条件に代える。それまでは I-131 の固定も作業周の計数も始めない。

読むもの: 上の監査 README の全体（特に 4・6〜8 節）、同じ監査の `fixtures/` と `probes/`、この inbox の I-130・I-131、[spec 6.1](../../spec/06-roles.md#L15-L29) と [6.4](../../spec/06-roles.md#L279-L289)。

1. **欠陥 B の残り（role 段の元位置）**: [監査の role の例](../design/supervisor-audit-2026-12-05-c645/fixtures/role-late-default-holder.yu)では、出現 16 で `.kept 12` を選んで受理するが、保持した右の default 本体の `[865,876)` は UTF-8 として読めない。元の本体は `[862,873)`、型は `[797,802)`（旧 `[800,805)`）にある。二つの span を元の位置に直した配線は C645 の検査器が拒否する。I-130 の B と同じく、role 段で保持する release の型・本体の span を**元ファイルのバイト列から再計算し、同じ元バイト列と照合する**。前置きより後ろの default の宣言元も含め、どの宣言のどの token を採ったかを結論で確かめる。default と明示の採用は spec に従い、role の選出・K2 の順序と実端点と正則 solver の対応を保つ。
2. **洗い出しと固定**: 固定の前に、実行側の全欄・全 guard を独立な元の関係の条件と一つずつ対応させる。role 段の release で保持する型・本体それぞれの宣言元、default と明示の区別、元の span と公開する配線との照合を表に載せ、固定の周に報告する。I-128 の producer 側の例外を明記する。その上で**新しい `Prop` を別名で一つ固定する**。
3. **入力と両方向**: 入力は元ファイルのバイト列と元の呼び出しの出現だけ。報告と実配線は照合する主張とし、候補・選出・K2・default の採用・出典・適合モデルや展開済みの等式を入力の前提に足さない。元の関係は元バイト列から宣言的に書き、lowering と検査器を呼ばない。順方向では独立な元の結果に対応する受理可能な報告と実配線を得る。逆方向では受理されたすべての組から、同じ元バイト列と出現について独立な元の結果と出典を復元する。
4. **実バイト列の fixture と改変の対照（I-112）**: 固定の周に、該当する前提を満たす実ファイルに新しい命題を当てはめる。
    - `role-late-default-holder.yu` は `integration/m1-final` の監査に入ったファイルを一バイトも変えずに再生する。spec 上有効なら、`.kept 12` と元の型・本体の span を持つ配線を受理するのが期待する結果である。spec が拒否を求めるなら、該当する条項を示して拒否する。受理した場合は、型と本体の両方について元バイト列の slice と綴りを確かめる。
    - role 段のまま、多バイト文字を含む変種と、宣言より前の長さや型・本体自体のバイト長を変えて span がずれる変種を加える。各変種でも元バイト列から期待する位置を独立に求める。旧い `shadow` 座標への差し替えを型だけ・本体だけ・両方で試し、宣言元や default の印の差し替えも拒否する。
    - C642・C643・C645 の対照をすべて変更せずに再生する。C642 の `Visit` の選出と二つの K2 順序の対照、C643・C645 の上の段の曖昧・元位置・範囲の対照も含める。
    - [C645 監査にコミットされた `probes/`](../design/supervisor-audit-2026-12-05-c645/probes/) も README の手順どおりに再生する。旧い role の挙動を観測する probe は固定済みの C645 で再生し、修理後の結果は新しい命題の対照で確かめる。
5. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry` と `native_decide` は使わない。
6. **意味の問い**: spec の基本規則と遅延で決まるかを先に確かめる。なお未決なら、具体的な Yulang の例と選択肢を示し、遅延案を先頭に置いた質問ノート（`notes/questions/`）を書いて、その項だけを止める。ほかの項はその決めに依らない範囲で進める。
7. **期限とそのあと**: **固定の周を 1 周目とし、3 周目の周報告が期限。** 固定した定理、実ファイルと改変の結果、focused な厳格ビルドと公理監査を報告する。閉じていなければ、最初に残った命題の名前と具体的な証拠（偽なら反例）を報告する。報告後は I-132 の独立監査を待つ。

## I-133（2026-12-05）C649 の独立監査を受け取る。先に読み込んだ unary `impl` の宣言検査を直す

[C649 の独立監査](../design/supervisor-audit-2026-12-05-c649/README.md)を受け取る。**点 1（固定）、点 2（前提、I-128 の producer 制限つき）、点 4（固定した命題の両方向）、点 5（厳格ビルドと再生）は合格。** 点 3 には spec との不一致が一件あり、点 6 の範囲の記載にも補いが要る。**先にこの欠陥を直し、通常入力の共変な行位置は I-134 に回す。**

読むもの: 上の監査 README 全体（特に 2・3・5・6 節）と同じ監査の `fixtures/`・`probes/`、この inbox の I-128・I-131・I-132、`work/dots-main` の `notes/handoff/dots-cycle-648.md`・`dots-cycle-649.md`、`notes/design/i131-c648/guard-inventory.md`。

1. **欠陥（読み込んだ `impl` の method 検査）**: [spec §6.2 L61](../../spec/06-roles.md#L61) に「足りない method、role にない method は検査で報告される。」とある。[監査の例](../design/supervisor-audit-2026-12-05-c649/fixtures/invalid-private-unary.yu)では、entry から読み込んだ `my impl Cool acorn` が、`Cool` に宣言された `cool` の代わりに `our x.warm` を定義する。旧 `checkStaticDeclAt` と `WrittenDecls635` は `Row2.impl` だけを検査し、`Row2.legacy (.impl …)` を通すため、正しい `Inspect` が選出されるとこの組を受理してしまう。元バイト列から得た静的検査用の全読み込み済み `impl` 行について、unary・binary とも、それぞれの role が宣言する method と照合し、不足した method と role にない method を静的診断で報告して拒否する。entry の行も読み込んだ子の非公開行も検査する。内部の `my` helper と `our` method の区別は [spec §6.2 L60](../../spec/06-roles.md#L60) に従う。呼び出し側の候補選出は可視性の規則に従う。
2. **範囲を量化に合わせる**: 点 6 の記載を実際の guard と照合して直す。以下は spec で書けるが、C649 の断片から外れる入力である。修正後も残る制限は根拠となる guard とともに明記し、解消した制限があれば、それを支える対照を示す。
    - 読み込んだ子に未使用の `pub enum` がある場合。認識した全 `pub enum` に書かれた `use` を要求する。明示の import は別名なしの厳密な `use child::name` に限り、同じ band から見える `our` の名前も入らない。子の型変数 `'acorn` のように import した名と綴りが重なり、token scan が名目型の参照とみなす場合も外れる。
    - 呼び出し名と無関係な正しい binary `impl`。C649 の `validMultiArities` は静的なビューのすべての binary 行の role に呼び出し名を要求し、上の段で決まる場合も、子の `my impl` にも適用する。他の宣言検査（arity、head 変数、対応する本体・出力、`where` の形）も guard の範囲を示す。今回加える method 照合と、断片を切る guard の違いは、静的診断と範囲外の結果に反映する。
    - 空の読み込み済みファイル、先頭の余分な LF、末尾の余分な LF、監査の連続 LF の配置、`our` member と並ぶ合法な `my` helper。読み込む原本には UTF-8 の往復、末尾 LF、非空のブロックへの正規の分割を要求する。通常の 2 LF 区切りは通る。entry は冒頭に `mod`・`use` をまとめ、空でない本体を持つ。直下の読み込みは重複・自己参照・入れ子なしの `name.yu` に限り、spec が認める `name/mod.yu` だけの配置は入らない。射影後のブロックについての C649 の証明は、読み込んだ原本の配置を広げない。
    - 同じ band の直下の読み込み、一つの release と投影、既知の受け手と二つの通常位置、書かれた producer・leaf の head の一意性と名目型名の一致は引き継ぐ。必要な leaf の欠落と、該当する上段 member のない拡張受け手から role への fallback も断片外とする。別 band・再公開・一般の module graph、別 module の一般化された関数、未知の受け手と effect 行での探索、複数 release、一般の入れ子の resolver とコンパイラの飽和は含まない。順方向でどの書かれた前提を満たす組を扱い、逆方向でどの提出結果まで照合するかを示す。
3. **洗い出しと固定**: 固定前に実行側の全欄・全 guard を洗い出し、読み込んだ集合と可視候補、全行の role と method の対応、診断と元ファイル・バイト窓を、独立な元の関係の条件か結論に一つずつ対応させる。その表を固定周の報告に載せ、別名の `Prop` を一つ固定する。入力は各元ファイルの UTF-8 バイト列、パス、元の呼び出しの出現だけ。候補、行の照合結果、診断、選出、K2、配線を前提に足さない。元の関係はバイト列を宣言的に読み、lowering と検査器を呼ばない。不正な行のある入力も扱い、順方向で元の結果に対応する静的診断または報告・実配線を得て、逆方向で受理されたすべての提出結果を同じ原本・位置の元の結果に戻す。
4. **旧命題の記録**: `ScopedKnownDirectVisibilityI131648` と C649 の証明は記録として残す。監査の再現例で旧命題自体の反証が可能かを調べ、可能なら Lean で反証する。旧命題の量化と結論では反例にならない場合は、旧検査が何を受理し、どの静的検査の義務が結論に欠けていたかを記録する。
5. **実バイト列の fixture と改変の対照（I-112）**:
    - `integration/m1-final` の監査に入った再現 bundle を、ファイルのパス・読み込み・呼び出し出現も含めて使う。再現用の元ファイルはバイト単位で一致させる。旧検査での受理と、新しい静的診断による拒否を両方確かめる。
    - 宣言済みの method を落とす不足版と、宣言済みの method を残したまま role にない method を足す余分版を置く。unary・binary をそれぞれ実ファイルで通し、余分版は top-level の `my impl` と `pub impl` の両方を、読み込む場合と読み込まない場合で確かめる。各 fixture は該当する読み込み・原本の形の前提を満たすことを示す。読み込めばどちらの可視性でも静的診断を出す。余分な名前を除いた対照、診断の名前・元ファイル・バイト窓の差し替えも確かめる。
    - [spec §6.2 L71](../../spec/06-roles.md#L71) に従い、未読込の行は候補にも role の解決にも入らず、選出とその出典・配線に影響しないことを対照で確かめる。未読込ファイル自体の静的検査を entry の検査に含めるかは [質問ノート](../questions/2026-12-05-i133-unloaded-impl-static-check.md) に置く。今回の静的検査の主張は読み込んだ宣言を対象とする。
    - C642〜C649 の既存の対照は元ファイルも期待結果も変えずに再生する。監査の [`probes/`](../design/supervisor-audit-2026-12-05-c649/probes/) もコミットされた形で再生する。旧スナップショットで旧受理を含む監査結果を再現した上で、修正版には同じ原本の拒否を確認する。両方で使った revision と変わった結果を報告する。
6. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry`・`admit`・`native_decide` は使わない。
7. **期限とそのあと**: **命題を固定した周を 1 周目とし、3 周目の周報告が期限。** 固定した定理、実ファイルと改変、既存対照と監査 probe の再生、focused な厳格ビルドと公理監査、実際の断片の範囲を報告する。閉じていなければ、最初に残った命題と具体的な証拠（偽なら反例）を報告する。報告後は I-133 の独立監査を待つ。

## I-134（2026-12-05）提案の段 5 の次の一つ: 通常入力の共変な行位置

**I-133 が閉じ、監督役が I-133 の独立監査を push し、`integration/m1-final` にその監査が現れた時点で I-134 が有効になる。** それまでは I-134 の固定も作業周の計数も始めない。

読むもの: `work/dots-main` の `notes/design/dots-cycle-619-i117-wider-original-file-proposal.md`（L15–L16、L31、L35、L51–L54）、`notes/handoff/dots-cycle-649.md`（特に L37–L41）、`notes/design/i131-c648/guard-inventory.md`、`notes/design/dots-cycle-572-elected-result-and-raw.md`（L7–L16）。この inbox の I-131・I-133 と、統合枝の C635・C640・C643・C645・C646・C649 および I-133 の監査 README も読む。

1. **目標（段 5 のこの一つだけ）**: 二つの通常の位置のうち、既知の受け手に渡す引数の側に、行 kind の共変な位置を一つ足す。具体的には、非再帰の名目型の行パラメータを、単相 field の関数の戻り行で一度だけ使う。元の宣言・head・実引数から、この行の kind、対応する端点と行の制約を得る。C619 L51–L52 の kind 別の照合の一歩であり、L35 の C572 で扱った共変 row を原本につなぐ。C649 で対象外にした row・native・signed のうち、今回は row だけを扱う。effect 行を使った method 探索の段は範囲外とする。
    - [spec 4.4 L130–L134](../../spec/04-types.md#L130-L134) の `struct` の型引数と構築、[4.6 L221–L236](../../spec/04-types.md#L221-L236) の宣言された行パラメータと field 局所の多相の区別、[6.5 L459–L466](../../spec/06-roles.md#L459-L466) の宣言時の極性を使う。[5.1 L17–L19](../../spec/05-effects.md#L17-L19)・[L30–L35](../../spec/05-effects.md#L30-L35) に従い、実 operation 呼び出しから戻り行の effect を読む。[5.5 L119–L132](../../spec/05-effects.md#L119-L132)・[5.5b L144–L151](../../spec/05-effects.md#L144-L151) の注釈は検査であり、行を閉じる根拠には使わない。
    - [spec 4.7b L288–L302](../../spec/04-types.md#L288-L302) の要求による順序を使う。[10.21 L796–L798](../../spec/10-inference-core.md#L796-L798) は行を固定した層なので、行の向きと制約の回収は [10.24 L844–L854](../../spec/10-inference-core.md#L844-L854)、値型と行の割当ての対応は [10.26 L874–L880](../../spec/10-inference-core.md#L874-L880) に従う。共変な比較では下側から上側へ行の包含を出す。同じ元位置の同一性のために要る等式と、共変の包含を区別する。
    - 候補は [spec 6.2 L60–L61](../../spec/06-roles.md#L60-L61)・[L71–L75](../../spec/06-roles.md#L71-L75)、[6.4 L279–L289](../../spec/06-roles.md#L279-L289) のとおり。関連出力で候補を絞らず ([6.3 L244](../../spec/06-roles.md#L244))、K2 は選出と曖昧に先立つ ([章末 K2 L517–L527](../../spec/06-roles.md#L517-L527))。片付いていない出力による展開の保留 ([6.3 L188–L203](../../spec/06-roles.md#L188-L203)) と、未定型を唯一の impl から補わない規則 ([10.14.4 L554–L558](../../spec/10-inference-core.md#L554-L558)) を使う。
2. **範囲と土台**: 土台は I-133 で静的検査を直し、監査を通った定理とする。同じ band の entry・直下の mod と具体化位置での可視性、一件の実 release、一つの投影、既知の受け手、二つの通常の位置を保つ。新しい行位置では、型引数を持たない family の直接の operation 呼び出し、空行とこうして得られる有限の行、単相で非再帰の宣言を扱う。行の比較は元の包含で行い、候補に当たったか、行に解があったかで断片を切らない。
    - producer の書面上の一意 head と nominal 名の一致、単一 ASCII の識別子境界、および I-133 の監査で確かめた静的検査と可視性を引き継ぐ。C645 の二つの断片制限（すべての二引数 `impl` の role が呼び出し名を宣言、該当する上段 member がない拡張受け手からの role への fallback は範囲外）は、I-133 後に残る範囲を明記する。証拠が要る箇所は元バイト列から復元する。一般の import・再公開・別 band、未知の受け手、rank 2、handler・保護や解除を要する新しい行経路、native・signed の位置、複数 release、安定化は範囲外とする。signed に必要な元 prior・issuer・grant は C619 L52 の後段に残す。
3. **固定前の guard の洗い出し**: 実行側の全欄・全 guard を、独立な元の関係のどの条件または結論に当てるか一つずつ表にする。宣言と引数の kind・極性、可視な全候補、実引数と head の行パラメータの対応、行と値を混同しない端点、生成した各包含・等式とその元ファイル・バイト窓、K2・選出・辞書・実配線を含め、固定周の報告に表を載せる。
4. **別名で一つ固定し、両方向を証明する。** 入力は元ファイル群の UTF-8 バイト列、各パス、元の呼び出しの出現だけ。候補列・可視環境・行の端点や kind の証拠・展開済みの制約・選出・K2・default の採用・適合モデルを入力に足さない。元の関係は元バイト列を宣言的に読み、lowering と検査器を呼ばない。順方向では独立な元の結果から受理される報告と実配線を得る。逆方向では受理されたすべての組から、同じ原本・位置の元の結果と、行の由来、制約、端点を復元する。候補なし・曖昧・K2 を含める。行と値の制約は、この断片で元の全解と生成した問題の全解を対応させる。既存の凍結命題と証明は参照として残す。
5. **実バイト列の例と対照（I-112）**: 固定周に実 `.yu` ファイル群を置き、前提を全部満たすことを元の UTF-8 で示して、固定命題を当てはめる。
    - **正例**: 例えば `struct relay 'e { run: () -> ['e] bool }` を置き、`flip::coin()` を本体で呼ぶ単相関数を `relay` の field に入れる。既知の受け手の method にその値を渡し、直下の mod の可視な `impl` が head の `(relay 'e)` で行を捕捉して選ばれる例を作る。元 operation、引数、head の位置と、別々の物理端点、非空の `flip` 行を確かめる。
    - **負例**: 行を持つ実引数と呼び出しを同じにして、読み込んだ子の `our impl` だけを `my impl` に替える（member の `our` は同じ）。role の候補なしを示す。さらに同じ型に当たる可視の二つの `impl` は、並びを反転しても曖昧であることを示す。
    - **対照**: 正例の関数本体を純粋な `true` に替えた実ファイルで、同じ head が空行を捕捉することを確かめる。非空行の原本への報告だけを空行のものにすり替える、端点・行 kind・包含の向き・元スパンを一つずつ差し替える、必要な包含を一つ落とす、または別ファイルの同じ綴りの head に出典を替える改変は拒否する。共変の向きは片向きの包含だけが成り立つ割当てでも確かめる。I-133 の静的検査と、C649 の可視性・上段・K2・保持した元位置、C640 の値位置の対照を走らせ直す。
6. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry`・`admit`・`native_decide` は使わない。定理と実ファイルへの適用を確認し、公理監査の対象と範囲を報告する。
7. **意味の問い**: spec の基本規則と既定の遅延を先に照合する。それでも未決なら、具体的な Yulang の例と選択肢を示し、遅延案を先頭に置いた質問ノートを `notes/questions/` に書き、その項だけを止める。
8. **期限とそのあと**: 発効後、**命題を固定した周を 1 周目、3 周目の周報告を期限**とする。固定した定理、focused な厳格ビルド、公理監査、実例と対照の結果、断片の範囲を報告する。閉じていなければ、最初に残った命題の名前と具体的な証拠（偽なら反例）を報告する。報告後は次の inbox の指示を待つ。

## I-135（2026-12-05）I-133 の未読込ファイルの質問への回答

[I-133 の質問ノート](../questions/2026-12-05-i133-unloaded-impl-static-check.md)への持ち主の回答は **案 (a)（読み込みまで遅らせる）**。未読込ファイルは構文解析も検査もせず、構文・型・宣言の診断は出さない。読み込んだファイルは、使用や可視性にかかわらず、`my` の項目も含めて全体を検査する。[spec §2.3 L160–L161](../../spec/02-declarations.md#L160-L161)、[spec §6.2 L61](../../spec/06-roles.md#L61)、[L71–L75](../../spec/06-roles.md#L71-L75)

1. **I-133 の未読込の対照**: role にない method を定義するファイルを読み込まない実バイト列の fixture で、そのファイルからの診断が出ず、呼び出しの選出・出典・配線に影響しないことを確かめる。
2. **I-133 の読み込み済みの対照**: 同じ欠陥を持つ `impl` を読み込み、どの呼び出しでも使わない実バイト列の fixture でも、role にない method の静的診断で拒否されることを確かめる。

この質問で止めた項があれば I-133 の中で再開する。I-133 の作業周は引き続き、命題を固定した周を 1 周目、3 周目の周報告を期限とする。I-134 の発効条件と期限は I-134 の記載どおり。

## I-136（2026-12-05）C650 の独立監査を受け取る。静的検査の説明と診断側の呼び出し位置を直す

[C650 の独立監査](../design/supervisor-audit-2026-12-05-c650/README.md)を受け取る。I-133 の修理は C650 の断片について合格。監査 7 節に残った記載と範囲を次のとおり扱う。

**I-136 は直ちに発効する。I-134 の着手前か、I-134 の着手と同じ周の冒頭で扱う。I-134 の発効条件は I-134 の記載どおりとし、I-136 の完了や独立監査を待たずに I-134 に進む。**

読むもの: 上の監査 README の 2・3・7 節と同じ監査の `probes/Runtime.lean`、`work/dots-main` の `notes/handoff/dots-cycle-650.md` と `notes/design/i133-c650/guard-inventory.md`、この inbox の I-133〜I-135。

1. **`CleanSourceWritten` の docstring**: 連言の第 1 項である `StaticScopeWritten p` は、子の非公開 `impl` も含む、読み込んだ静的ブロックすべて（`p.staticBlocks`）を読む。第 2 項の `SourceWritten645` が可視な射影を読む。この区別が分かるように説明を直す。固定済みファイルにある旧 docstring は固定時のまま保存し、別名で置く宣言の docstring に訂正を入れる。
2. **診断側の呼び出しの出現**: 診断側でも、末尾の ordinal で指定した位置に、この断片の method 呼び出しが実際に書かれていることを元ファイルのバイト列から確かめる。末尾のパスと ordinal が合っていても、呼び出しのない行を指す組はこの断片の診断結果として受理しない。この条件は呼び出しの出現に限り、候補・選出・配線の成立は要求しない。
    - **洗い出しと固定**: 変更する guard・報告欄と、独立な元の関係の条件・結論との対応を表にして報告する。固定済みの命題・依存ファイル・証明は編集しない。変更が固定に及ぶなら、元の UTF-8 バイト列・パス・元の呼び出し出現を入力とし、呼び出しの証拠や診断を入力の前提に足さず、元の関係を lowering と検査器から独立に書く。別名の `Prop` を一つ固定して両方向を証明する。旧 `ScopedLoadedMethodStaticI133650` は残し、その量化と結論に対する反例があれば Lean で反証し、反例にならなければ旧検査が受理した結果と旧結論に欠けていた義務を記録する。
    - **実バイト列の fixture と改変の対照（I-112）**: C650 監査の、実際の呼び出しと読み込んだ不正な `impl` を持つ bundle で、元の静的診断と出典が得られることを確かめる。新しい命題を固定する周には、この正例が前提全体を満たすことを Lean で示し、固定した定理を適用する。呼び出し行だけを監査と同じ `my answer = true` に替えた版と、元のバイト列を保って ordinal だけを誤った値に替えた版では、診断結果を返さず、元の診断 packet の提出も拒否する。C650 の旧スナップショットでは呼び出しなしの旧受理を再現する。使った revision と対照の結果を報告する。
3. **延期（子 module の宣言検査の範囲）**: 子の role 宣言と可視性の語を付けない子の `impl` は packer で外れ、静的診断に届かない。[spec §6.2 L73–L75](../../spec/06-roles.md#L73-L75) は、子 module を含む読み込んだファイルの全 `impl` の検査を求める。この差を修理の README に既知の制限として記載し、spec の当該箇所と [C650 の独立監査 README](../design/supervisor-audit-2026-12-05-c650/README.md#L91-L97) を参照する延期項目に置く。範囲の拡大は後の仕事に残す。
4. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry`・`admit`・`native_decide` は使わない。
5. **期限とそのあと**: **固定の周を 1 周目とし、3 周目の周報告が期限。** 新たな固定が要らない場合は着手の周を 1 周目とする。固定した命題があればその名前、実ファイルと改変の結果、focused な厳格ビルドと公理監査、README の延期項目を報告する。閉じていなければ、最初に残った命題の名前と具体的な証拠（偽なら反例）を報告する。I-134 の作業周は I-134 の記載どおり数える。

## I-137（2026-12-06）C651 の独立監査を受け取る。診断側の呼び出し判定を元の構文に合わせる

[C651 の独立監査](../design/supervisor-audit-2026-12-06-c651/README.md)を受け取る。正常側と静的検査の docstring は確認できた。診断側では、元のバイト窓を読む C651 の判定に、コメント内と不正な引数の誤受理が残る。空白の差による取りこぼしと README の参照先も扱う。

**I-137 は直ちに発効する。I-134 の最終命題を固定する前に I-137 を扱う。C652 で始めた I-134 の固定前の調査は続けてよい。I-134 の作業周は I-134 の記載どおり、その命題を固定した周から数える。**

読むものは、上の監査 README 全体と同じ監査の `fixtures/`・`probes/`、この inbox の I-134・I-136、`work/dots-main` の C651 周報と公開ソース `e6bdab26e` の `notes/design/i136-c651/README.md`。

1. **診断側の出現判定**: 指定のパスと ordinal にこの断片の method 呼び出しが書かれているかを、元ファイルのバイト列から、実際の構文解析器 `yu-syntax` と同じ条件で判定する。出現窓より前から続く字句状態も追い、コメントや文字列の中の呼び出し風の綴りは除く。引数は構文として整っていることを確かめ、欠けた構文を回復で補った引数は退ける。呼び出しの出現と、候補・選出・配線の成否は独立に扱う。[spec §1.2](../../spec/01-lexical.md#L16-L31) · [spec §3.6](../../spec/03-expressions.md#L198-L212)
2. **空白の範囲**: `extra-space.yu` では `answer` と `=` の間に空白を一つ足すと、構文解析器は回復なしで呼び出しを読むが、C651 は診断を返さない。小さな変更で済むなら、断片の呼び出しで構文解析器が受理する空白の変種も通す。断片の字句範囲として正準の空白に限るなら、この fixture の取りこぼしを既知の制限として修理の README に明記し、固定する主張にもその範囲を示す。
3. **洗い出しと固定**: 変更する guard と報告欄を、独立な元の関係の条件・結論と対応させて固定周に報告する。固定済みの命題・依存ファイル・証明は編集せず、新しい `Prop` を別名で一つ固定する。入力は元ファイル群の UTF-8 バイト列、各パス、呼び出しの出現だけ。pack・roster・`StaticWritten` の証拠や、候補・勝者・診断・バイト窓を入力の前提に足さず、関係の内側で扱う。元の関係は lowering と検査器から独立に書く。対象とする字句範囲で、guard の成立と元の構文上の出現が同値であることを示す。順方向では元の関係から同じ原本・出現に対応する受理可能な結果を得て、逆方向では受理されたすべての提出結果を同じ原本・出現の元の関係に戻す。
4. **旧命題と README**: `ScopedDiagnosticOccurrenceI136651` を残す。下の二つの誤受理の実バイト列で旧命題そのものを反証できるなら Lean で反証し、旧命題の量化と結論では反例にならないなら、何を受理し、構文上のどの義務が旧結論に欠けていたかを記録する。`notes/design/i136-c651/README.md` に、旧固定命題の第 1 節は `PackedEntry`・roster（`LoadedMethods`）と `StaticWritten` を局所的に取り、元入力だけで使える形は `input_only_iff651` であると明記する。併せて二つのリンクを、公開版からも辿れる固定 revision の該当箇所に直す。[spec §6.2 L73–L75](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L73-L75) · [C650 の独立監査 §7](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/notes/design/supervisor-audit-2026-12-05-c650/README.md#L91-L97)
5. **実バイト列の fixture と改変の対照（I-112）**: 監査の原本束と改変ファイルをバイト単位で同じにして使う。固定周に原本へ定理を適用し、元の静的診断とその出典を確かめる。
    - `open-block-comment.yu` は前行で開いたままのブロックコメント内に呼び出し風の綴りが入り、`reserved-argument.yu` の `if else` は構文解析器が欠けた構文を報告する。C651 で両方の旧受理を再現し、修正版では両方ともこの断片の診断を返さず、元の診断 packet の提出も拒否することを確かめる。
    - `extra-space.yu` も構文解析と両実行入口で確かめる。空白を通す修理なら元の静的診断とその出典を得て、元の packet を受理する。正準の空白に限る場合は、回復なしの構文と断片の範囲外という結果を記録する。
    - C651 の公開リプレイと既存の独立対照を再生する。呼び出しなし、ordinal ±1、別ファイル、行コメント、前方の UTF-8、選出不能、正常側、未読込ファイルの置換を含め、修正版でも既存の期待結果を確かめる。構文解析結果と診断の有無、packet の受理・拒否を、使った revision とともに報告する。
6. **厳格ビルド**: Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理は `propext`・`Classical.choice`・`Quot.sound` の三つだけ。`sorry`・`admit`・`native_decide` は使わない。
7. **期限**: **命題を固定した周を 1 周目とし、3 周目の周報告を期限とする。** 固定した定理と両方向、実ファイルと対照、厳格ビルドと公理監査、README の訂正と断片の範囲を報告する。閉じていなければ、最初に残った命題の名前と具体的な証拠（偽なら反例）を報告する。

## I-138（2026-12-06）入力を構文木にして、型の核に集中する

**ユーザーの決定（2026-12-06）:「入力を構文木にして、型の核に集中させる」。この指示は直ちに発効する。** 型定理の入力、I-137 の終了、I-134 の着手・範囲・期限後の待ちについて、衝突する常設指示（手順 7・8、「余り時間の仕事」を含む）と旧 inbox の指示より I-138 を優先する。I-133 の独立監査の公開や I-137 の最終定理を、以下の着手の条件にしない。

1. **型定理の入力**: Lean で定義した AST、または構文に近い中間表現を入力とし、パーサー出力を信頼境界とする。load-tree と可視性の事実は、宣言を含むモジュール木の一部として与えてよい。Rust の実パーサーとの一致は [2026-12-06 の実測](../verification/2026-12-06-i137-parser-observation/) と同様に観測で確認する。Lean でパーサーとの一致を証明しない。元ファイルのバイト列、バイト位置、UTF-8、loader、lexer、CST 座標、診断のバイト窓は型定理の証明義務から外す。
2. **持ち込みを防ぐ**: 候補列、勝者、K2 の判定、solver の解、辞書、およびそれらを実質的に与える欄や述語を、入力や前提に足さない。行の端点・kind・生成済み制約も AST から導く。独立な宣言的判断を立て、命題の固定、両方向の証明、改変対照の規律を AST 上で続ける。
3. **I-137 はここで閉じる**: C671 までの現行の限定モデルを、その範囲のまま、短時間で固定できるなら固定する。固定に追加の実装・証明・観測が要るなら「未固定の限定モデル」として記録する。得られた結果、仮定、未達の範囲、固定の有無を一度だけ周報に書き、この線の parser・lexer の作業と証明を終了する。旧来の固定命題、その依存・証明と反証には手を入れない。
4. **最初の定理（I-134 を AST 上で立て直す）**: 既知の受け手に渡す通常引数のうち、非再帰の名目型に宣言された行パラメータが、単相 field の関数の戻り行に一度だけ現れる断片を扱う。行制約は、変数間の包含、空行の上限、型引数のない family の直の operation 呼び出しから生じる有限個の必須 effect に絞る。operation の署名は単相で、追加 effect の明記がない形を扱う。値型の骨格は宣言から照合する。role 選出、handler、一般の閉じた非空上限はこの一件の範囲外とする。対象範囲を AST の形で示し、解の存在や検査の成功を範囲の条件にしない。
    - **宣言的判断**: 任意の対象 AST と行割当てについて、モジュール木の宣言・可視性から名目型、行 kind、実引数と期待側の対応する field を定める。リテラル本体が要求する行は空であり、直の operation 呼び出しは可視の宣言と署名に従い、その family の effect を要求する。実引数の field の関数の戻り行は本体が要求する effect を含む。共変な比較は **実引数側の戻り行 ⊆ 期待側の戻り行** とし、同一の行変数の共有と、明示的な空行の上限を保つ。注釈によって未拘束行を空にしない。判断は AST の構成と行の意味から書き、制約生成器・solver・検査器を呼ばない。[spec §4.4・§4.6](../../spec/04-types.md) · [spec §5.1・§5.5・§5.5b](../../spec/05-effects.md) · [spec §6.5](../../spec/06-roles.md) · [spec §10.24・§10.26](../../spec/10-inference-core.md)
    - **実行側と両方向**: 同じ AST から端点・包含・必須 effect を生成し、`RowFlowSchemes` と `CommonRowHeadSolver.solve_all_instances_exact` を土台に解を表す。求解には `Common.Row` と `Common.rowLe` を使い、制約が有限であることから行割当ての台に有限性を課さない。任意の元の行割当てについて、宣言的判断が成り立つことと、solver が返したスキームの具体化が元の行位置でその割当てに一致することを同値にする（`Common.Row` の点ごとの相互包含、すなわち等号）。すべての宣言的解を回収し、任意の具体化から宣言的解が得られ、解のない対象 AST では解を返さないことを示す。量化は元の行位置を明記し、内部に新設した slot は必要なら存在量化する。operation の宣言照合と行に入る family を区別する。
    - **その先の型の仕事**: I-134 と後続の指示は、現行の推論断片を AST 上で扱い、独立な宣言的型付けに対する推論・検査の健全性、仕様が意図する範囲での完全性・主型、effect 行 solver の全解の一致を目標にする。仕様から意味論が決まらない点に当たったら、選択肢・推奨・Yulang の例を `notes/questions/` の質問ノートに書き、その判断が必要な作業を止めて回答を待つ。
5. **固定と対照**: I-138 を最初に読んだ周に、独立な判断と実行側の欄・guard の対応、および量化子を明記し、新しい名前で `Prop` を一つ固定する。意味論の回答が必要なら、固定に先立って質問する。固定周に AST fixture に定理を当てる。たとえば `relay 'e` の `run` に `flip::coin()` を呼ぶ本体を置き、実引数側が期待側の真部分集合になる割当てを通す。期待側を純粋にする改変と、呼ぶ operation を未宣言にする改変では解が消えることを確認する。純粋な本体との対照、未拘束行の非空の具体化、無関係な宣言だけを改変する対照も置く。改変は AST に加え、生成物の差し替えで済ませない。
6. **検証と期限**: Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通す。新しい主要定理の依存公理を `#print axioms` で調べ、許容するのは `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。**命題を固定した周を 1 周目とし、3 周目の周報告を期限とする。** 固定した命題、両方向、AST と改変の結果、厳格ビルド、公理監査を報告する。閉じていなければ最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。期限の報告、または先に閉じた場合はその報告を出したら、次の inbox の指示を待つ。

## I-139（2026-12-06）C672 の独立監査を受け取る。受け手・field・行位置を宣言つき AST から導く

C672 の `ScopedAstRelayAllRowsI138C672` は、平坦な `Ast n` に対する両方向と宣言的判断の独立性が確認できた。I-138 への適合は Partial。受け手を宣言から引く対応、field の名前による選出、行位置と元の binder 宣言の対応が残る。[C672 の独立監査](../design/supervisor-audit-2026-12-06-c672/README.md)

**I-139 は直ちに発効する。I-138 の続きに先立って I-139 を扱い、I-138 の作業周は新しい命題の固定から数え直す。**

1. **型定理の入力**: I-138 §4 の断片について、平坦な番号付きの入力を、宣言を含む Lean のモジュール木と、受け手と field を名前で参照する式からなる AST に替える。名目型の宣言には名前つきの field と行パラメータの宣言を置き、木には可視性を伴う family・operation の宣言を置く。宣言的判断では、モジュール木を名前と可視性で探索して受け手の署名宣言を引き、対応する名目型の宣言から同じ名前の field が一意に定まることを要求する。元の行位置は binder の宣言と出現から導き、同じ binder の参照は同じ位置を使う。宣言に由来しない行位置を受理しない。内部の番号は AST から導き、同一性を表す番号を入力として受け取らない。
2. **持ち込みを防ぐ**: I-138 §2 をそのまま適用する。候補列、勝者、K2 の判定、solver の解、辞書、それらを実質的に与える欄や述語を入力や前提に足さない。行の端点・kind・制約は AST から導く。宣言的判断は制約生成器・solver・検査器から独立に書く。
3. **固定と両方向**: I-139 を最初に読んだ周に、宣言的判断と実行側の欄・guard の対応、元の行位置に対する量化子を明記し、新しい名前で `Prop` を一つ固定する。意味論の回答が必要なら固定に先立って質問する。任意の対象 AST と元の行割当てについて、宣言的判断の成立と、返却されたスキームの具体化が元の行位置でその割当てに一致することの両方向を証明する。`ScopedAstRelayAllRowsI138C672` とその依存・証明は固定時のまま保存する。監査の対照を旧命題の量化と結論に照らし、反例なら Lean で反証する。現時点の監査では旧命題の両方向は成立している。反例にならない場合は、旧版が何を受理し、宣言との対応のどの義務が旧命題に欠けていたかを記録する。
4. **AST の改変対照**: 固定周に基準の AST fixture に定理を適用する。監査の対照を次の AST 改変として行い、結果を報告する。
    - 受け手の参照名だけを未宣言の名前に替えると、宣言の探索に失敗し、解が消える。
    - 同じ名目型に同名の可視 field をもう一つ置くと、一意に選べず拒否する。
    - 同じ名目型に別名の可視 field を一つ足しても、選ばれる field と元の行位置での解の集合は変わらない。
    - binder 宣言を増やさずに行位置だけを一つ足す改変は、AST で表せないこと、または拒否されることを示す。
    - I-138 §5 の対照も AST 上で再実行する。実引数側が期待側の真部分集合となる割当て、純粋な期待側と未宣言 operation による解の消失、純粋な本体、未拘束行の非空の具体化、無関係な宣言だけの改変を含める。生成物の差し替えで済ませない。
5. **I-134 の範囲**: C672 周報の「原本の字句状態と実 owner の境界を接続する」は取り下げる。I-134 のバイト列・lexer・CST の作業はここで止め、I-138 が定めた AST 上の型の仕事だけを続ける。三重引用符の文字列内を束縛として拾う誤検出はパーサー側の問題であり、この作業の範囲外とする。
6. **検証と期限**: Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通す。新しい主要定理の依存公理を `#print axioms` で調べ、許容するのは `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。**新しい命題を固定した周を 1 周目とし、3 周目の周報告を期限とする。** 固定した命題と両方向、AST の対照、旧命題についての判定、厳格ビルド、公理監査を報告する。閉じていなければ最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。期限の報告、または先に閉じた場合はその報告を出したら、次の inbox の指示を待つ。

## I-140（2026-12-07）C673 の独立監査を受け取る。名前解決を宣言的判断に入れる

`ScopedDeclaredAstRelayAllRowsI139C673` は固定した AST と判断に対して両方向が成立し、厳格ビルドとリプレイも一致した。I-139 への適合は Partial。`Header` と `HeadDeclared` は実行側の `visibleDecls` に依存し、`VisibleAt` は出典補題に留まる。族の同一性を入力の数値で与え、可視性を祖先のフラグで与えている。同じ scope の `accept` も一律に曖昧としている。[C673 の独立監査](../design/supervisor-audit-2026-12-07-c673/README.md)

**I-140 は直ちに発効する。I-139 の期限を置き換え、新しい命題の固定から周を数え直す。**

1. **独立な名前解決** — I-138 §4 の断片について、モジュール木、呼び出しの所属 module、書かれた参照 path から、宣言的判断自身が名前を解決する。受け手の署名、名目型、family と operation の解決を帰納関係または関係式で書く。親子の字句可視性、`::`、`use` の別名・再公開・衝突など、対象 AST に現れる規則を仕様に従って扱う。祖先の可視フラグを解決結果として与えない。固定する宣言的判断とその解決関係は、`visibleDecls`、共有の lookup リスト、実行側の走査を参照しない。実行側の解決との対応は別の補題で証明する。同じ AST で実行側の走査だけを変えると実行結果が変わり、宣言的判断はそのまま成立する対照などを置き、両者が定義的に同じ判断でないことを示す。I-138 §2 の持ち込み禁止も引き継ぐ。[spec §2.3](../../spec/02-declarations.md#L136) · [spec §2.4](../../spec/02-declarations.md#L176)
2. **書かれた名前と path** — AST の宣言と参照に元の綴りを残し、family 名・operation 名と module path から宣言を解決する。intern 済みの番号を入力に取らず、内部で番号を使うなら AST から導く。署名を照合し、行に入る head は解決した family から導く。兄弟 module に同じ `flip::coin` を置き、`left::flip::coin()` と `right::flip::coin()` がそれぞれの宣言に届き、異なる family の head を要求することを示す。不可視の module の `coin` を path で指定した呼び出しは拒否する。参照 path を残したまま宣言を囲む module を `clients` から `unrelated` に改名し、旧 path が一致しなくなると解決が失敗することを示す。[spec §2.3–2.4](../../spec/02-declarations.md#L136) · [spec §5.1](../../spec/05-effects.md#L8)
3. **同じ scope の再束縛と field** — 受け手が通常の `my` binding である対照を明示する。同じ scope の先の `my accept` に空の戻り行、後の `my accept` に `'upper` を持たせ、両方の後から参照すると後の束縛が前を隠し、後の束縛だけを置いた場合と同じ解になることを示す。§2.1 の後勝ちは `my` に限り、同じ module の同名 `our` / `pub` binding は仕様どおりエラーとする。C673 の署名だけの受け手宣言について、対応する宣言種別が仕様から決まらない場合は、その小項目を止め、Yulang の例・選択肢・推奨を `notes/questions/` に書いて回答を待つ。field は I-139 の規則を引き継ぎ、参照時に同名の可視 field が複数見つかったときだけ重複を理由に拒否する。宣言時の重複禁止は加えない。[spec §2.1](../../spec/02-declarations.md#L7) · [spec §4.4](../../spec/04-types.md#L121) · [spec §4.6](../../spec/04-types.md#L212)
4. **固定と両方向** — C673 の固定命題とその依存・証明はそのまま保存する。監査の指摘を旧命題の量化子と結論に照らし、反例が成立するなら Lean で反証し、そうでなければ旧命題に欠けた義務として記録する。宣言的な解決規則と実行側の対応、元の行位置への量化を明記し、新しい名前で `Prop` を一つ固定する。任意の対象 AST と元の binder 宣言上の任意の行割当てについて、宣言的判断の成立と、返却スキームの具体化が元の行位置でその割当てに一致することの両方向を証明する。対象に解の存在や解決の成功を仮定せず、行の台に有限性を課さない。
5. **AST の改変対照** — 固定周に基準 AST に定理を適用する。I-138 §5 と I-139 §4 の全対照に加え、[C673 の監査の対照](../design/supervisor-audit-2026-12-07-c673/Probes.lean)を新しい AST 上で再現する。名前・path・宣言順・可視性を AST 上で改変し、旧版の数値トークンや祖先フラグの対照は上の名前解決の対照に置き換える。受理時は選ばれた宣言と元の行位置の具体化を調べ、拒否時は実行結果が空で宣言的判断を満たす割当てがないことを調べる。生成物の差し替えで済ませない。
6. **検証と期限** — Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通す。`#print axioms` で新しい主要定理を調べ、許容するのは `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。**新しい命題を固定した周を 1 周目とし、3 周目の周報告を期限とする。** 固定した命題と両方向、名前解決の対応補題と独立性の対照、AST の改変結果、旧命題についての判定、厳格ビルド、公理監査を報告する。閉じていなければ最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。期限の報告、または先に閉じた場合はその報告を出したら、次の inbox の指示を待つ。

## I-141（2026-12-07）名前解決済み AST 上で小さな核の型推論を始める

[C674 の独立監査](../design/supervisor-audit-2026-12-07-c674/README.md)を受け、C674 は監査で確認した断片について受理する。旧固定命題とその依存・証明は保存する。**I-141 は直ちに発効し、I-140 の名前解決の作業と期限を置き換える。**

1. **名前解決を信頼境界に置く（2026-12-07、ユーザーの決定）。** パーサーと同様に名前解決器（elaborator）を信頼し、各参照が参照先の宣言の同一性を持つ、糖衣を除いた AST を型定理の入力にする。名前解決器と仕様の一致は Lean の証明義務から外す。解決済みの宣言の同一性は入力にしてよい。候補列、勝者、K2 の判定、solver の解、辞書、生成済み制約と、それらを実質的に与える欄や前提は持ち込まない。型に依存する選出を名前解決に預けない。[spec §10.1](../../spec/10-inference-core.md#L9-L21)
2. **C674 の名前解決の指摘は仕様作業として保留し、今回は着手しない。** field 可視性を与える `Bool`、再公開や `my` と `use` の併存で衝突が参照側から見落とされる問題、および `::` の先頭セグメントの探索、import path の起点、再公開の連鎖、宣言種別間の名前空間の共有を保留する。[C674 の監査](../design/supervisor-audit-2026-12-07-c674/README.md#L30-L50) · [spec §2.3–2.4](../../spec/02-declarations.md#L136-L219)
3. **次の型の仕事は (A)、小さな核の推論とする。** 対象は §10.5.1 の解決済み変数・基本リテラル・λ・computation application・非再帰 let・分岐・pair と射影・空 record と record 構築および field アクセス・variant 注入に、§10.5.2・§10.11 の operation 呼び出し・保護と解除の境界操作・shallow handler（`catch`）を加えた再帰的な式とする。各宣言的規則に対応する仕様節を付け、制約生成器・solver・推論器から独立に書く。構文や意味規則を足さない。既存の `Core.Expr` と型付け・effect の定義を照合し、対応する行制約には `RowFlowSchemes` と `CommonRowHeadSolver` の定理を部品として使う。行の部品の定理や制約生成の対応だけで核の推論器の健全性を報告しない。[spec §10.2](../../spec/10-inference-core.md#L23-L40) · [§10.5.1–2](../../spec/10-inference-core.md#L148-L230) · [§10.11](../../spec/10-inference-core.md#L377-L389) · [§10.24](../../spec/10-inference-core.md#L844-L854) · [§4.7](../../spec/04-types.md#L251-L284) · [§5.1–5.5](../../spec/05-effects.md#L8-L143)
4. **solver 方針の判断が要る箇所は、固定前に質問する。** ∃-置換と求解に関して、何をいつ保留するか、残余にどの標準形を要求するか、不変区間をどう扱うか、どの行変数をどの時点で一般化するかを確認する。仕様の「Lean 側で扱う」などの委ね方だけで未決と判断せず、先に既存の設計文書と [spec の出典](../../spec/00-sources.md) を調べる。すでに決まった規則を適用し、未決の選択に宣言的判断や完全性・主型性の命題が依存するなら、Yulang の例・選択肢・推奨を `notes/questions/` の質問ノートに書き、その箇所の固定はユーザーの回答を待つ。[spec §10.5](../../spec/10-inference-core.md#L146-L241) · [§6.5 の不変区間](../../spec/06-roles.md#L409-L411)
5. **証明に着手する前に、健全性を固定して報告する。** 小さな核の AST、独立な宣言的型付け、推論器の入出力（値型・effect 行・残余制約）、健全性の新しい `Prop` と全量化子・前提を固定し、固定した定義と命題をその周の報告に載せる。健全性は、対象の環境と AST について、推論器が返す型・行が宣言的に導出できることとする。スキームを返す場合は、その返却結果が表すすべての型・行が対象になる。証明は健全性から始め、完全性、主型性の順に進む。完全性と主型性は、必要な solver 方針の回答を得た後、それぞれ別の `Prop` として固定する。停止性は後の実装と並行して示してよい。[spec §10.1](../../spec/10-inference-core.md#L19) · [§10.6](../../spec/10-inference-core.md#L243-L253)
6. **固定周に小さな AST で対照を置く。** 恒等関数、effect を伴う application、処理対象の effect を除く handler、型の合わない式の拒否を確認する。例えば handler を外して処理対象の effect が残る対照や、適用の関数位置を非関数のリテラルに替えると拒否される対照を置く。改変は AST に加え、生成制約や解の差し替えで済ませない。[spec §10.5.1–2](../../spec/10-inference-core.md#L166-L208) · [§10.26.3](../../spec/10-inference-core.md#L901-L911)
7. **検証と期限。** Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通す。`#print axioms` で新しい主要定理を監査し、許容するのは `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。**健全性を固定した周を 1 周目とし、3 周目の周報告を期限とする。** 固定した命題と量化子、証明の成否、AST 対照、厳格ビルド、公理監査を報告する。閉じていなければ、最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。期限の報告、または先に閉じた場合はその報告を出したら、常設指示の手順 7・8 や余り時間の仕事よりこの待機を優先し、次の inbox の指示を待つ。

## I-142（2026-12-07）C676 の独立監査を受け取る。操作の同一性・外部環境・境界の出典を健全性に入れる

C675 は `Yulang.I141.C675.ResolvedRecursiveCoreSoundnessI141C675` を固定し、C676 は `resolved_recursive_core_sound676` でその健全性を証明した。監査では宣言的判断の独立性、固定、厳格ビルド、公理、主張の範囲は Pass。I-141 の仕様との対応は Partial。[C676 の独立監査](../design/supervisor-audit-2026-12-07-c676/README.md) · [AST 対照](../design/supervisor-audit-2026-12-07-c676/Probes.lean)

**I-142 は直ちに発効する。下の三点を扱う健全性の `Prop` を新しい名前で固定する。C675 の固定済み定義・命題・依存には手を入れず、C676 の証明も保存する。**

1. **操作の同一性。** 監査では `ping()` を `pong` の arm で囲んだ式を純粋な受け手に渡すと、二つの宣言の effect key が異なる場合は拒否され、同じ key にすると代替が返る。名前解決済み AST で異なる operation の同一性を区別する。別の operation に同じ key を割り当てられないことを入力の宣言表の整形式条件として命題に明示するか、操作の同一性を構造で表す。候補や solver の結果に一意性を仮定せず、固定する健全性の範囲から key の衝突を除く。監査の衝突対照を移し、同じ key を与える改変が入力として表せない、定理の入力条件から外れる、または推論入口で拒否されることを示す。key が異なる元の対照も拒否を確認する。[spec §10.3.1](../../spec/10-inference-core.md#L44-L54) · [§10.11](../../spec/10-inference-core.md#L377-L389)
2. **effect を持つ外部環境。** C675 の閉じた `CompTerm Empty` の即時行は常に空であり、外部の `action : int ! [io]` を表せない。環境の項に effect 行を持たせる。対象の §10 の核にこの環境が不要と判断するなら、該当する仕様節を引いて、その範囲で不要な理由を設計ノートに書く。外部の effect 付き束縛を使う正例を置く。§10.5.1 の `action` を let で束縛して unit を返す例なら、実返却に `unit ! [io]` を表す代替があることを確認する。[spec §10.5.1](../../spec/10-inference-core.md#L148-L166)
3. **境界と許可の出典。** handler の incoming permission や境界の mask は、`coreView` が同じでも受理を変える。これらが信頼する名前解決済み AST の入力であることと、どの注釈・境界に由来するかを設計ノートに書く。宣言的型付けでは、handler の許可と保護・解除の境界および mask を該当規則の前提に明示し、対応する仕様節を各規則に付ける。固定周に、action と arms を保って `.all` を対象操作を含まない `.only` に替え、`coreView` は同一のまま実返却ありから拒否へ変わる対照を置く。[常設指示](dots-standing-orders.md#L68-L76) · [spec §5.4–5.5](../../spec/05-effects.md#L85-L143) · [§10.3.2–4](../../spec/10-inference-core.md#L56-L114) · [§10.11](../../spec/10-inference-core.md#L377-L389)
4. **固定と AST 対照。** I-141 の小さな核の範囲と、パーサー・名前解決器（elaborator）を信頼する境界を引き継ぐ。候補列・生成済み制約・求解済みの割当てなど、推論の答えを入力や前提に加えない。`Typing` は生成器・solver・推論器から独立に定義し、各規則に対応する仕様節を付ける。許された任意の入力について、実際の `infer` の返却リストに属する任意の代替を取り、その任意の行・値パラメータによる具体化が宣言的に型付けできることを述べる。証明に着手する前に入力、宣言的判断、推論入口、命題と全量化子・前提を固定する。固定周に正負の対照を置き、正例では実返却の要素の存在を、負例では拒否を確認する。証明後は正例の要素への定理の適用も示す。対照の改変は AST に加える。[I-141 §3・§5–6](dots-inbox.md#L1779-L1782) · [spec §10.1](../../spec/10-inference-core.md#L9-L21)
5. **完全性・主型性には着手しない。** `echo : 'a -> 'a` について、`catch echo::echo true:` の操作 arm を `echo::echo x, k -> k x`、通常 arm を `v -> v` にすると、宣言的には型付けできるが実際の `infer` は `.deferred` を返す。この例は既知の不完全性として設計ノートに記録し、今回は修正しない。監督役が owner に求解方針を確認している。保留の条件と時点、残余の標準形、不変区間、行一般化の時点、readback に求める強さは、未決なら先に owner に聞く。回答を先取りする判断や命題は固定しない。[多相 handler の対照と導出](../design/supervisor-audit-2026-12-07-c676/Probes.lean#L107-L156) · [spec §10.5.2](../../spec/10-inference-core.md#L196-L222)
6. **検証と期限。** Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通す。`#print axioms` で新しい主要定理を監査し、許容するのは `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。**新しい健全性を固定した周を 1 周目とし、3 周目の周報告を期限とする。** 固定周に命題と全量化子・前提を報告し、期限までに証明の成否、三点の対応と AST 対照、厳格ビルド、公理監査を報告する。閉じていなければ最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。期限の報告、または先に閉じた場合はその報告を出したら、次の inbox の指示を待つ。

## I-143（2026-12-07）名前解決済みの核の完全性と主型性を固定する

**I-143 は、I-142 の強化した健全性について、固定後 3 周目を期限とする報告が出てから発効する。先に証明を閉じて報告した場合は、その報告後に発効する。** それまでは I-142 の固定・証明・報告を続ける。[I-142](dots-inbox.md#L1785-L1796)

1. **先に再開入口と命題を固定する。** I-141・I-142 の名前解決済みの小さな核について、`infer` が返す保留と残余、その受け渡しと再開入口、再開後の返却の意味を固定する。再開は実際の `infer` の返却から始め、未検査の義務を返却済みの `Alternative` に載せず、残余の同値はモデル集合の一致で述べる。完全性と主型性は全量化子・前提が読める別々の `Prop` として新しい名前で固定し、固定済みの命題・定義・依存・証明には手を入れない。パーサーと名前解決器（elaborator）を信頼境界とし、入力は参照先の宣言の同一性を持つ AST とする。候補列、勝者、求解済みの割当て、生成済み制約など、推論の答えを入力や前提に加えない。`Typing` は制約生成器・solver・推論器から独立に書き、各規則に対応する仕様節を付ける。[spec §10.26.5](../../spec/10-inference-core.md#L921-L979) · [I-141](dots-inbox.md#L1773-L1783) · [I-142](dots-inbox.md#L1785-L1796)

2. **固定周に正負の AST 対照を置く。** `echo` の `x, k -> k x` は宣言的な導出を添え、`infer` から再開して実返却に代替がある正例にする。保留を経る場合はその受け渡しも示す。ほかの監査例も表現できる範囲で置く。`strip` と `strip2` は純粋な条件で残余のモデル集合が一致すること、`send` は記号的な family 引数を一般化できること、`both` の `run` は `f` の捕捉行を共有しつつ二つの使用で `g` の局所行を別々に具体化できること、`\x -> 1` は即時行を弱化できることを確認する。負例は、例えば適用の関数位置を非関数のリテラルに替え、実返却では拒否されることを確認する。改変は AST に加え、表現できない対照はその理由を報告する。[C676 の監査の質問 1–5](../design/supervisor-audit-2026-12-07-c676/README.md#L45-L126) · [spec §10.26.5](../../spec/10-inference-core.md#L921-L979)

3. **完全性を証明する。** 対象の任意の環境と AST について、宣言的に型付けできるなら、`infer` と明示した再開段階を通じて実返却に型付け結果を表す代替が得られることを示す。`echo` にもこの命題を適用できることを確認する。[spec §10.26.5 の決定 1・4](../../spec/10-inference-core.md#L921-L979)

4. **完全性の次に主型性を証明する。** 外側の推論入口の返却について、任意の宣言的な値型・effect 行が、返された主型 scheme の具体化と subsumption（部分型付け・行の弱化）で得られることを示す。記号的な family 引数を初めから対象とし、不変区間の中心が名指す未確定引数を一般化する。let では捕捉行と新鮮な局所行を区別し、相関を含む制約の消去は外側へ送る。中間段階では保存した scheme の意味を示し、その場で消去できる局所成分については先に消去する読みとの一致を補題で示す。[spec §10.26.5 の決定 2–5](../../spec/10-inference-core.md#L921-L979)

5. **停止性と未決の方針。** 健全性を先に扱い、停止性は実装と並行して示すという順序を引き継ぐ。I-143 で停止性を扱うのは、再開段階に fuel が必要な場合に限る。その場合は fuel と再開の関係を固定命題に明示し、任意に置いた fuel 仮定で型付け可能な入力の取りこぼしを隠さない。仕様と今回の五つの決定に答えがない solver 方針は、先に例・選択肢・推奨を `notes/questions/` の質問ノートに書いて owner に聞く。回答に依存する命題の固定は回答を待つ。[I-141 §4–5](dots-inbox.md#L1780-L1781) · [常設指示](dots-standing-orders.md#L68-L76)

6. **検証と期限。** Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通す。`#print axioms` で新しい主要定理を監査し、許容するのは `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。完全性と主型性の固定は別々の周でもよい。**それぞれの固定周を 1 周目とし、それぞれの 3 周目の周報告を期限とする。** 固定周に命題と全量化子・前提、再開入口と AST 対照を報告する。期限までに証明の成否、厳格ビルド、公理監査を報告し、閉じていなければ最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。

## I-144（2026-12-08）判定可能な断片の完全性・主型性と、拒否の健全性を固定する

2026-12-08、判定可能な断片を閉じて断片外は明示的に保留する案 A と、型・行の言語を拡張して無条件の完全性を目指す案 B を示した。owner の回答は「Aかなあ」。**案 A を採用する。I-144 は直ちに発効し、C679〜C689 の反例ごとの回復を打ち切る。C675・C677・C678 の固定成果は、定義・命題・依存・証明と反証を含めて保存する。** [C687 独立監査の方向の提案](../design/supervisor-audit-2026-12-08-c687/README.md#L205-L222) · [I-143](dots-inbox.md#L1798-L1812)

1. **形状ごとの回復を止める。** 一つの反例の形状を狙った入口や認識器を新設しない。監査では C679〜C687 に具体的な入口 57 件、形状認識 50 段の追加を数えた。既存の仕事は、一般規則が必要とする部品としてだけ再利用してよい。[C687 独立監査の集計](../design/supervisor-audit-2026-12-08-c687/README.md#L135-L154)

2. **断片 `F` を独立に定める。** 名前解決済み AST・宣言表・環境に対する判定可能な述語として、構造に沿う合成的な規則で定義し、各規則に対応する仕様節を付ける。`infer`、solver、従来の入口を走らせず、残余も調べない。できるだけ自然な断片にし、通常の第一階のプログラム（let・λ・適用・record・variant・継続を呼ぶ操作 arm を持つ handler）を含める。§10.26.5 の五つの対照は表現できる範囲で含め、`echo` の `x, k -> k x` と記号的な family 引数を持つ `send` は含める。`send` には C689 の割当て前の記号的入口を部品として使ってよい。 残る対照は、純粋な条件で残余のモデル集合が一致する `strip` / `strip2`、`run` の二つの使用で捕捉行を共有し局所行を別々に具体化する `both`、即時行を弱化できる `one` とする。C676 の通常の record の field アクセスと、C687 監査の `if true: (1, true).0 else: ((), 2).1` も含める。C685 の閉じた handler の最小型、C686 の二行の非交差、C683/C686 の record の必須・任意観測は断片外に置いてよい。除外する場合は、入力の構文に対する規則を明記する。[spec §10.5.1–2](../../spec/10-inference-core.md#L148-L230) · [決定 1–5](../../spec/10-inference-core.md#L921-L979) · [C676 の field 対照](../design/supervisor-audit-2026-12-07-c676/Probes.lean#L39-L40) · [C687 の対照と実行表](../design/supervisor-audit-2026-12-08-c687/README.md#L64-L80) · [表現上の境界](../design/supervisor-audit-2026-12-08-c687/README.md#L90-L133)

3. **証明に着手する前に、外側の入口と命題を新しい名前で固定する。** `F`、入口と明示的な再開の受け渡し、返却の意味、全量化子と前提を固定周の報告に載せる。(a)–(c) は任意の scope と許容入力を対象とし、宣言的な値型・effect 行の結果をすべて量化する。
   - **(a) `F` 上の完全性と正確さ。** `i ∈ F` なら、任意の結果について、その結果が宣言的に型付けできることと、外側の入口（必要なら決定 1 の明示的な再開を経たもの）の実返却に属する代替を具体化し、決定 5 の subsumption（部分型付け・行の弱化）を適用してその結果が得られることが同値。結果の同一視には相互包含を使う。再開は入口が実際に返した保留から始め、未検査の義務は残余として渡す。残余の同値は決定 2 のモデル集合の一致で述べる。[決定 1・2・5](../../spec/10-inference-core.md#L921-L979)
   - **(b) `F` 上の主型性。** 型付け可能な `i ∈ F` ごとに、外側の入口が実際に返した一つの scheme があり、任意の宣言的結果をその具体化と subsumption で覆う。決定 3 に従って未確定な記号的 family 引数を一般化する。決定 4 に従って let の捕捉行と新鮮な局所行を区別して保存し、相関する制約の消去を外側へ送り、外側の返却に対して主張する。中間の scheme の意味を示し、その場で消去できる局所成分は先に消去する読みとの一致を補題で示す。これは I-143 が要求し、監査で未固定と分かった独立の `Prop` である。[決定 3–5](../../spec/10-inference-core.md#L951-L979) · [I-143 §1・§4](dots-inbox.md#L1802-L1808) · [C687 独立監査](../design/supervisor-audit-2026-12-08-c687/README.md#L33-L35)
   - **(c) 全許容入力での拒否の健全性。** 新しい入口が `.rejected` を返したなら、宣言的に型付けできる結果は一つもない。`F` への所属は前提に入れない。断片外でも、型付け可能な入力は残余を明示して `.deferred` を返す。C689 では、操作署名が `unit -> (bool | int)` で arm が `true` を渡して再開する式に宣言的な型が付く一方、凍結入口は `.rejected` を返した。`unit -> bool` に替えると代替が返る。継続の反変な引数位置にある和が旧 solver の文法を外れたための誤った型エラーである。この二つを AST 対照にし、新しい入口が和の例を拒否しないことを確認する。出典は `work/dots-main` の `notes/handoff/dots-cycle-689.md`（`MinimalUnionCounterexample.typed` と実行ガード）。[決定 1](../../spec/10-inference-core.md#L925-L935)
   - **(d) 再利用のための補題（任意）。** C687 の結果を再利用するのに役立つなら、`F i → covered i` を別の補題で示してよい。[C687 の `covered` の依存](../design/supervisor-audit-2026-12-08-c687/README.md#L47-L62)

   固定周に正負の AST 対照を置く。断片内では宣言的に型付けできて実代替が返る例と、型付けできず拒否される例を置く。断片外では型付けできる例が残余つきの保留になることを確認する。例えば適用の関数位置を非関数のリテラルに替える改変を AST に加え、所属と実返却を確かめる。改変対照は生成制約や解の差し替えで済ませない。[C687 の AST 対照](../design/supervisor-audit-2026-12-08-c687/Probes.lean) · [実行表](../design/supervisor-audit-2026-12-08-c687/coverage.txt)

4. **断片の拡張は (a)–(c) の証明後に行う。** `F` を広げるときは、その拡張の証明義務を伴う一般の合成規則を加える。個別の例を足して広げない。[C687 独立監査の案 A](../design/supervisor-audit-2026-12-08-c687/README.md#L205-L213)

5. **表現上の境界は内部に留める。** 表面の型言語と公開する scheme の構文は拡張しない。二行の非交差などの検査制約は内部に保持してよい。除外規則に新しい意味論の判断が要る場合は、先に `notes/questions/` に Yulang の例・選択肢・推奨を記した質問ノートを置き、回答に依存する定義や命題の固定は回答を待つ。[C687 独立監査の公開境界](../design/supervisor-audit-2026-12-08-c687/README.md#L215-L222) · [常設指示](dots-standing-orders.md#L68-L76)

6. **信頼境界・独立性・検証を引き継ぐ。** パーサーと名前解決器を信頼し、参照先の宣言の同一性を持つ AST を入力とする。候補、解、生成済み制約、solver の成功を入力や前提に加えない。`Typing` は制約生成器・solver・推論器から独立に定義する。固定済みの命題には手を入れない。Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通し、`#print axioms` で新しい主要定理を監査する。許容する公理は `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。停止性は再開に fuel が必要な場合に限って扱う。その場合は fuel と再開の関係を固定命題に明示し、型付け可能な入力を fuel の仮定で除かない。[I-141 §1・§5–7](dots-inbox.md#L1777-L1783) · [I-143 §5–6](dots-inbox.md#L1810-L1812) · [常設指示](dots-standing-orders.md#L58-L76)

7. **期限は固定から 3 周目。** 固定周を 1 周目とし、3 周目までに (a)・(b)・(c) の証明の成否、AST 対照、厳格ビルド、公理監査を報告する。閉じていなければ、最初に残った義務を名前と具体的な証拠（偽なら反例）つきで示す。(a)・(c) の組と (b) は別々の周に固定してよい。その場合はそれぞれの固定周を 1 周目として、それぞれの 3 周目を期限とする。[I-143 §6](dots-inbox.md#L1812)

## I-145（2026-12-08）断片 `F′` を狭く定め、一つの入口で完全性・主型性と拒否の健全性を固定する

**I-145 は直ちに発効する。2026-12-08 の owner 決定 A のもとで I-144 を具体化する。構文で判定できる断片を閉じ、断片外は明示的に保留し、型言語は拡張しない。この指示に新たな owner 判断は要らない。** [I-144](dots-inbox.md#L1814-L1836) · [C694 独立監査の方向の提案](../design/supervisor-audit-2026-12-08-c694/README.md#L132-L142)

C694 の独立監査では、現行の型言語で主 scheme への読み戻しが課題として残る形が `F` に入っていた。操作局所変数が正負に現れる積 `(α, α → Unit)` を返す handler では一つの極値代入が足りず、入れ子の handler では Top と Bottom の二端点が通っても別の代入で比較が崩れる。ground 側では形状別の段が増え続け、C694 までに入口 19 件・認識 15 段に達した。C690〜C695 で I-144 の (a)–(c) を固定した 5 回は、いずれも (a)・(b) が反証され、その多くは固定と同じ周だった。 [C694 の反例](../design/supervisor-audit-2026-12-08-c694/README.md#L79-L85) · [固定と反証](../design/supervisor-audit-2026-12-08-c694/README.md#L31-L43) · [入口・認識の集計](../design/supervisor-audit-2026-12-08-c694/README.md#L86-L99)

C695 では `KernelBoundary.joined_entry_not_full` が (a)・(b) を反証した。入れ子の操作 arm の局所型 `A(A((Variant₀ X, A(X))))`（`A(X) = X → Unit`）については、`no_finite_common_target_cover` と `no_static_finite_cover` により、どの静的な有限カバーでも足りないことを示した。(c) の `FamilyHandoff.joined_safe` と、`F` 上の family 側を覆う `joined_family_exact`・`joined_family_principal` は成果として保存する。出典は `work/dots-main` の `notes/handoff/dots-cycle-695.md`（監督側では `refs/fuzukue/watch/work/dots-main`）。

1. **合成的な構文規則で断片を絞る。** 既存の `F` は編集せず、現行の型言語で主型を表現できない形を除いた判定可能な述語 `F′` を新しい名前で定義する。所属は名前解決済み AST と宣言の構造から判定し、推論入口・solver・残余は調べない。操作局所の型変数がペイロード、再開引数または継続の位置で正負両方に現れ、一つの極値代入では足りなくなる形と、その入れ子を出発点とする。署名の極性と arm の binder の使用をどう合成するかは dot が設計する。各規則に根拠となる仕様節と、除外する反例を対応づける。C685 の閉じた handler の最小型、C686 の二行の非交差、C683/C686 の record の必須・任意観測、C694 監査の積・入れ子の handler、C695 の `no_static_finite_cover` を扱う。 [spec §10.5.1–2](../../spec/10-inference-core.md#L148-L230) · [§10.26.5](../../spec/10-inference-core.md#L921-L979) · [C685・C686・C683/C686 の表現上の境界](../design/supervisor-audit-2026-12-08-c687/README.md#L90-L133) · [C694 の積・入れ子の対照](../design/supervisor-audit-2026-12-08-c694/README.md#L79-L82)

   - `echo` の `x, k -> k x`、記号的な family 引数を持つ `send`、`strip` と `strip2`、`both`、`one` を含める。 [spec §10.26.5 の決定 1–5](../../spec/10-inference-core.md#L921-L979)
   - 通常の record の field アクセス、組の射影の対照 `if true: (1, true).0 else: ((), 2).1`、同じ let 多相の `id` を `int` と `bool` で使う例を含める。 [C676 の field 対照](../design/supervisor-audit-2026-12-07-c676/Probes.lean#L39-L40) · [C687 の AST 対照](../design/supervisor-audit-2026-12-08-c687/README.md#L64-L80) · [C694 の対照表](../design/supervisor-audit-2026-12-08-c694/README.md#L60-L75)
   - C692 の多相の局所関数を値として組に入れて持ち出す例、C693 の record を構築する捕捉ラムダ `g = \x -> { x: f x }`、継続を呼ぶ操作 arm を持つ通常の第一階のプログラムを含める。 [C692・C693 の固定対照](../design/supervisor-audit-2026-12-08-c694/README.md#L31-L43) · [I-144 §2](dots-inbox.md#L1820)
   - 必須対照を残すことと境界の形を除外することが両立しない場合は、固定に進まず、Yulang の例・選択肢・推奨を `notes/questions/` の質問ノートに書いて owner の回答を待つ。 [常設指示](dots-standing-orders.md#L68-L76)

2. **一つの入口を一度だけ固定する。** 外側の入口一つと次の三つの `Prop` を、新しい名前で同じ周に固定する。入口が実際に返した保留と残余を明示的な再開に渡し、残余の同値はモデル集合の一致で述べる。検査を通して現行の公開 scheme に読み戻した実返却を対象とする。入口・受け渡し・返却の意味・全量化子と前提を固定周の報告に載せる。 [I-144 §3](dots-inbox.md#L1822-L1826) · [spec §10.26.5](../../spec/10-inference-core.md#L921-L979)
   - **(a) `F′` 上の完全性と正確さ。** 任意の許容入力 `i ∈ F′` と任意の値型・effect 行について、独立な宣言的型付けが成立することと、実際に返した代替の具体化に subsumption（部分型付け・行の弱化）を適用してその結果が得られることを同値とする。
   - **(b) `F′` 上の主型性。** 型付け可能な各許容入力 `i ∈ F′` について、実際に返した一つの scheme の具体化と subsumption で、すべての宣言的結果を覆う。
   - **(c) 全許容入力での拒否の健全性。** `F′` への所属を仮定せず、実際に拒否を返した入力には宣言的な型付け結果が一つもないことを示す。

   C693/C695 の family の定理と C695 の (c) は積極的に再利用してよい。固定した入口と命題は 3 周目の期限報告までそのまま保つ。期限前に反証が出たら、その命題を最初に残った義務として名前とカーネルで確認した反例つきで報告し、期限報告まで再固定しない。 [C693 の family 定理](../design/supervisor-audit-2026-12-08-c694/README.md#L51-L58) · [C694 独立監査の方向の提案](../design/supervisor-audit-2026-12-08-c694/README.md#L132-L142)

3. **形状別の認識器を増やさない。** ground handler は `F′` 上の一般の合成規則で扱う。断片内の形のために有限カバーや形状別の段を新設しない。断片外の形の回復は今回の対象から外す。 [I-144 §1](dots-inbox.md#L1818) · [C694 の入口・認識の集計](../design/supervisor-audit-2026-12-08-c694/README.md#L86-L99)

4. **I-141〜I-144 の信頼境界・独立性・検証を引き継ぐ。** パーサーと名前解決器を信頼し、参照先の宣言の同一性を持つ AST を入力とする。候補・勝者・生成済み制約・求解済みの割当て・solver の成功や、それらを実質的に与える欄や仮定を持ち込まない。各型付け規則に仕様節を付け、`Typing` は制約生成器・solver・推論器から独立に定義する。固定済みの命題には手を入れない。Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通し、主要定理を `#print axioms` で監査する。許容する公理は `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。`F′` 外でも型付け可能な入力は、残余を明示して `.deferred` を返し、拒否しない。表面の型言語と公開する scheme の構文は変えない。 [I-141〜I-143](dots-inbox.md#L1773-L1812) · [I-144 §5–6](dots-inbox.md#L1832-L1834) · [常設指示](dots-standing-orders.md#L58-L76)

5. **期限は固定から 3 周目。** 固定周を 1 周目とし、3 周目の周報告を期限とする。固定周の報告には `F′` の全規則、§1 の対照一つひとつの内外と理由、正負の AST 対照を載せる。断片内で型付け可能な例の検査済み実返却、型付け不能な例の実拒否、断片外で型付け可能な例の残余つきの実保留を確認する。対照の改変は AST に加える。期限の報告には (a)–(c) の成否、厳格ビルド、公理監査を載せ、閉じていなければ最初に残った義務を名前と具体的な証拠つきで示す。 [I-144 §3・§7](dots-inbox.md#L1822-L1836) · [常設指示の報告項目](dots-standing-orders.md#L64-L66)

## I-146（2026-12-08）注釈付き callback を `F′` に残し、行減算の読戻しを一つにする

**I-146 は直ちに発効し、owner 決定 A のもとで I-145 を具体化する。** 構文で判定できる断片を閉じ、断片外の型付け可能な入力は明示的に保留する。公開型は既存の仕様で定まっているため、新たな owner 判断は要らない。 [I-144 §5](dots-inbox.md#L1832) · [I-145](dots-inbox.md#L1838-L1864) · [spec §5.4–5.5](../../spec/05-effects.md#L85-L142) · [T2](../../spec/traps.md#L39-L71)

C696 の `CandidateF` は独立監査を通った。所属は構文から独立に判定でき、13 の対照がすべて内側に入り、監査した境界の形は外側にある。C697 は、呼び出し元から受け取った thunk の呼出しを操作ハンドラで囲む例について、`Tail.Actual.actual_resumed_row_slice` と `no_exact_family_of_numbered_receipts` を証明した。後者の不可能性は現行の `CompTerm`／番号付き `Receipt` の内部表現に限られる。仕様の公開型は、入力行 `['a, stop]` と出力行 `['a]` でこの減算を表せる。C697 の引継ぎが提案した `ActionScope.Proposed` はこの例を除外するため、注釈で許可した効果を高階引数の行から引くという基本的な handler の抽象化を失う。 [C696–C697 独立監査](../design/supervisor-audit-2026-12-08-c697/README.md#L5-L14) · [公開型と反証の範囲](../design/supervisor-audit-2026-12-08-c697/README.md#L16-L42) · [引継ぎの境界](../design/supervisor-audit-2026-12-08-c697/README.md#L80-L82) · [検証記録](../design/supervisor-audit-2026-12-08-c697/verification.txt)

1. **注釈付き callback を `F′` に残す。** `ActionScope.Proposed` は採用しない。handler の action が呼び出し元から受け取った関数を呼ぶこと自体を除外条件にしてはならない。監査の次の例を I-145 §1 に加える必須対照とする。 [I-145 §1](dots-inbox.md#L1846-L1851) · [監査の `Callback.yu`](../design/supervisor-audit-2026-12-08-c697/Callback.yu)

   ```yulang
   act stop:
       our abort: () -> ()

   my run(f: () -> [stop] ()) = catch f():
       stop::abort(), _ -> ()
       v -> v
   ```

   `run` の期待する公開型は `(() -> ['a, stop] ()) -> ['a] ()`。callback の反変位置にある `[stop]` は `stop` の捕捉を許可し、処理後の行は同じ tail `'a` を共有する。 [spec §5.4–5.5](../../spec/05-effects.md#L85-L142) · [T2](../../spec/traps.md#L39-L71) · [spec §7.4b](../../spec/07-display.md#L117-L124)

2. **内部の読戻し表現を拡張する。** 明示 head と共有 tail を扱い、作用域の全座標にわたる handler の行減算の捕捉条件（解決済み操作の同一性と全座標での重み 0）を保存する内部表現を加える。入口の実保留から実際に再開して得た packet と、検査済みの公開 head/tail scheme の具体化と subsumption が、任意の行・型の割当てについて同じ結果集合を表すことを両方向に証明する。表面の型言語と公開 scheme の構文は仕様どおりとする。 [行減算と共有 tail](../design/supervisor-audit-2026-12-08-c697/README.md#L37-L42) · [spec §7.3](../../spec/07-display.md#L43-L64) · [spec §10.26.5 決定 1・2・5](../../spec/10-inference-core.md#L921-L979)

3. **読戻しを一つの経路に揃える。** 監査で別々の比較に頼っていた `both`、`echo`、`strip` / `strip2` と、三つの family 対照（`send`、捕捉 record ラムダ、多相 `id` の持ち出し）、§1 の callback を、実際の名前解決済み AST から検査済み公開 scheme へ自動で読み戻す同じ経路に接続する。fixture の期待型や solver の証人を入力に渡さない。 [監査の実返却の比較](../design/supervisor-audit-2026-12-08-c697/README.md#L64-L68)

4. **§1–3 の完了後、一つの外側の入口を一度だけ固定する。** I-145 §2 に従い、入口と (a) `F′` 上の完全性と正確さ、(b) `F′` 上の主型性、(c) 全許容入力での拒否の健全性を、新しい名前で同じ周に固定する。§1 の callback を回帰対照に含める。固定した入口と命題は 3 周目の期限報告までそのまま保つ。期限前に反証が出たら、最初に残った義務として命題名とカーネルで確認した反例を報告し、再固定しない。 [I-145 §2](dots-inbox.md#L1853-L1858)

5. **I-141〜I-145 の他の要件を引き継ぐ。** パーサーと名前解決器を信頼境界に置き、参照先の宣言の同一性を持つ AST を入力とする。候補・勝者・生成済み制約・求解済みの割当て・solver の成功や、それらに相当する答えを入力や前提に持ち込まない。 `Typing` は制約生成器・solver・推論器から独立に定義し、固定済みの命題は編集しない。Lean 4.35.0 の focused ビルドを `-j 1 --trust=0 -DwarningAsError=true` で通し、主要定理を `#print axioms` で監査する。許容する公理は `propext`・`Classical.choice`・`Quot.sound` のみ。`sorry`・`admit`・`native_decide` は使わない。`F′` 外の型付け可能な入力は拒否せず、残余を明示して `.deferred` を返す。形状別の認識器を新設しない。 [I-141〜I-144](dots-inbox.md#L1773-L1836) · [I-145 §3–4](dots-inbox.md#L1860-L1862) · [常設指示](dots-standing-orders.md#L58-L76)

6. **期限は固定から 3 周目。** 固定前の各周報告には、§1–3 のそれぞれについて完了の有無と根拠を記す。固定した周を 1 周目とし、3 周目までに I-145 §5 の期限報告を出す。 [I-145 §5](dots-inbox.md#L1864) · [常設指示の報告項目](dots-standing-orders.md#L64-L66)

## I-147（2026-12-08）C704 までに `F′` の外側の入口を一つに固定する

**I-147 は直ちに発効し、owner 決定 A のもとで I-145・I-146 の固定条件と期限を具体化する。** C702 までに I-146 §3 の八対照は共通の内部読戻しに揃った。実保留からの再開と証明つきの拒否を含む外側の入口は未成立で、(a)–(c) も未固定である。 [I-145](dots-inbox.md#L1838-L1864) · [I-146](dots-inbox.md#L1866-L1893) · [C698–C702 独立監査の判定](../design/supervisor-audit-2026-12-08-c702/README.md#L5-L14) · [I-147 の提案](../design/supervisor-audit-2026-12-08-c702/README.md#i-147-の提案)

1. **C704 の終了を固定期限とする。** C703 は入出力と実保留の受け渡しの接続に使う。C704 終了までに、外側の入口一つと三つの `Prop` (a)–(c) を、新しい名前で同じ周に一度だけ固定する。固定周を 1 周目とし、3 周目の周報に各命題の成否を載せる。C704 に固定した場合は C706 が報告期限となる。C704 終了までに固定できなければ、期限未達、最初に残った接続、対象 AST、実返却を記録する。新しい走査を足すために期限を延ばさない。 [I-145 §2・§5](dots-inbox.md#L1853-L1864) · [C702 監査の提案 §1](../design/supervisor-audit-2026-12-08-c702/README.md#L135)

2. **名前解決済み AST から走る外側の入口を一つにする。** 入口自身が実際に返した残余から再開し、scheme を返すときは同じ公開検査を通す。外側の返却は `.returned`・`.deferred`・`.rejected` のいずれかとする。まず既存の共通経路から I-146 §3 の八対照（`both`、`echo`、`strip`、`strip2`、`send`、捕捉 record ラムダ、多相 `id` の持ち出し、`run`）を接続する。次に通常の data と値 let 多相の対照を接続し、続いて `badCallee` が宣言的に型付け不能であることの証明を伴う拒否を同じ入口に接続する。構成子ごとの走査や構文で選ぶ証明済みの部品は内部で共有してよい。 [I-146 §3](dots-inbox.md#L1887) · [C702 監査の対照と実返却](../design/supervisor-audit-2026-12-08-c702/README.md#L42-L92)

3. **旧入口を無条件の fallback に使わない。** C698 の `combinedDisplay`・`auditedDisplay` と C699 の `correlatedDisplay` を、未選出や保留のときに無条件で呼び出してはならない。`Negative.lean` の `unusedBadClosure_untypable` と `oldCombinedEmitsUnusedBadClosure` は、宣言的に型付け不能な `unusedBadClosure` に `combinedDisplay` が scheme を返すことを示す。`oldAuditedEmitsUntypableInstance` は、`auditedDisplay` が C699 の単相引数の反例で `correlatedDisplay` と同じく、内側の組を `(Int, Bool)` とする無効なインスタンスを返すことを示す。 [未使用の不正な閉包](../design/supervisor-audit-2026-12-08-c702/Negative.lean#L87-L99) · [単相引数の不正インスタンス](../design/supervisor-audit-2026-12-08-c702/Negative.lean#L101-L121) · [C702 監査の負例](../design/supervisor-audit-2026-12-08-c702/README.md#L24-L36)

4. **固定時の `F′` は、入口が扱う範囲のうち所属を構文だけで独立に判定できる形に絞る。** `run` を含め、I-145・I-146 の必須対照を保つ。所属とその理由は名前解決済み AST と宣言の構造から与え、fixture 名、推論や solver の成否、残余に依存させない。通常の data には `DataSlice`、family には解決済み宣言の同一性を使う既存規則を土台にしてよい。旧 `CandidateF` 全体、異なる捕捉マスクの一般合成、C702 の追加対照は固定の要件にしない。 [I-145 §1](dots-inbox.md#L1846-L1851) · [I-146 §1](dots-inbox.md#L1872-L1883) · [C702 監査の提案 §3](../design/supervisor-audit-2026-12-08-c702/README.md#L137)

5. **固定前に (a)–(c) の命題と全量化子を確認する。** [I-145 §2・§4](dots-inbox.md#L1853-L1862) · [C702 監査の提案 §4](../design/supervisor-audit-2026-12-08-c702/README.md#L138)

   - **(a) `F′` 上の完全性と正確さ。** `F′` に属する任意の許容入力、任意の中心割当て・値型・effect 行について、独立な `Typing` が成立することと、入口が実際に返した代替の具体化に subsumption（部分型付け・行の弱化）を適用してその結果が得られることを同値とする。
   - **(b) `F′` 上の主型性。** 型付け可能な各許容入力 `i ∈ F′` について、入口が実際に返した一つの scheme の具体化と subsumption で、すべての宣言的結果を覆う。
   - **(c) 全許容入力での拒否の健全性。** `F′` への所属を仮定せず、入口が実際に `.rejected` を返した入力には宣言的な型付け結果が一つもないことを示す。

   前提に候補・生成済み制約・求解済みの割当て・solver の成功など、結論にあたる結果を持ち込んでいないことを確認する。必須対照ごとの `F′` への所属とその根拠、同じ外側入口での実返却を確かめ、残余の同値はモデル集合の一致で述べる。固定周の周報には入口、再開の受け渡し、返却の意味、`F′` の規則、命題の全量化子と前提、対照の確認結果を載せる。一般証明の完了は固定の条件にしない。固定した入口と命題は期限報告まで保つ。3 周目の周報には厳格ビルド、公理監査、各命題の成否を載せ、閉じていなければ最初に残った義務を名前と具体的な証拠つきで示す。反証が出た場合は命題を保持し、Lean のカーネルで確認した反例を添え、再固定しない。 [I-145 §2・§5](dots-inbox.md#L1853-L1864) · [spec §10.26.5](../../spec/10-inference-core.md#L921-L979)

6. **断片外の型付け可能な入力は実残余つきで保留する。** 入口が生成した残余を `.deferred` で返し、対象 AST と残る義務を記録する。例えば C702 が比較した、先に保存した多相関数を後続の record ラムダの欄から呼ぶ一般形は、固定時の `F′` の外なら、その全モデル同値を固定後の義務に回す。C693 の必須対照は既存の共通読戻しで維持する。断片外の義務を理由に固定を延期しない。 [C702 監査の範囲](../design/supervisor-audit-2026-12-08-c702/README.md#L104-L106) · [C702 監査の提案 §5](../design/supervisor-audit-2026-12-08-c702/README.md#L139)

7. **C699 の補助監査の未解決名を直す。** `lean/AuditI146C699A.lean:32–33` の `discardedOpenCall` と `discardedBad` は、`Yulang.I146.C698.Shared.Assembly` の `open` が欠けているため解決しない。`open Yulang.I146.C698.Shared.Assembly (discardedOpenCall discardedBad)` を追加し、Lean 4.35.0 の `-j 1 --trust=0 -DwarningAsError=true` で当該ファイルを再実行して、guard と公理照会の結果を報告する。I-146 §5 の信頼境界・独立性・検証を引き継ぐ。 [C702 監査の再現](../design/supervisor-audit-2026-12-08-c702/README.md#L108-L131) · [I-146 §5](dots-inbox.md#L1891)

**owner 質問なし。** callback の可視性、表面の型言語と公開 scheme の構文、保留・再開と subsumption の意味は既存仕様に従う。 [spec §5.4–5.5](../../spec/05-effects.md#L85-L142) · [spec §10.26.5](../../spec/10-inference-core.md#L921-L979)

## I-148（2026-12-08）`goal/` の純粋核で型推論の健全性・完全性・主型性を証明する

**2026-12-08 の owner 決定により、I-148 は直ちに発効し、I-144〜I-147 に取って代わる。** `F′` の外側の入口・読戻し・固定の作業を打ち切る。I-147 に基づく固定は一切行わず、`lean/` に新しい走査器や読戻しの入口を加えない。 [I-144〜I-147](dots-inbox.md#L1814-L1919) · [純粋核の設計](../design/statement-first-2026-12-08/README.md)

1. **目標は `main` の `sorry` をなくすこと一つとする。** `Yulang.Goal.Impl.infer` を実装し、固定した三つの述語をその実装について証明する。 [Main.lean](../../goal/Goal/Main.lean#L11) · [Impl.lean](../../goal/Goal/Impl.lean) · [Spec.lean](../../goal/Goal/Spec.lean#L385-L404)

   ```lean
   theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer
   ```

   `Spec.lean` の三つの定義を原文のまま示す。

   ```lean
   /-- Every successful result has an instance, and every instance is derivable
   at that type in the same environment. -/
   def Sound (I : Env → Expr → Except InferError Scheme) : Prop :=
     ∀ (env : Env) (expr : Expr) (scheme : Scheme),
       I env expr = .ok scheme →
       (∃ type, scheme.Instance type) ∧
         ∀ type, scheme.Instance type → Typing env expr type

   /-- Every declaratively typable expression succeeds in the same environment. -/
   def Complete (I : Env → Expr → Except InferError Scheme) : Prop :=
     ∀ (env : Env) (expr : Expr) (type : MonoTy),
       Typing env expr type →
       ∃ scheme, I env expr = .ok scheme

   /-- Every declarative type is above an instance of the actual returned scheme. -/
   def Principal (I : Env → Expr → Except InferError Scheme) : Prop :=
     ∀ (env : Env) (expr : Expr) (type : MonoTy),
       Typing env expr type →
       ∃ scheme instanceType, I env expr = .ok scheme ∧
         scheme.Instance instanceType ∧ Subtype instanceType type
   ```

2. **固定ファイルを守る。** 下表を起点の SHA-256 とする。

   | ファイル | SHA-256 |
   | --- | --- |
   | `goal/Goal/Spec.lean` | `f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67` |
   | `goal/Goal/Main.lean` | `34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2` |
   | `goal/lakefile.toml` | `f3c48418ad40260650ff678dbd4c37d8c5c8c15389a73bf221cc38644c133713` |
   | `goal/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

   **唯一の例外は、`Main.lean` の `main` の `:=` に続く証明項 `by sorry` の置き換え。** 定理の文面は空白も含めてバイト単位で同一に保ち、証明項の外側は一切編集しない。監督役は毎周、`main` の定理文を起点と照合し、他の 3 ファイルのハッシュが表と一致することを確認する。`Main.lean` のハッシュは毎周実測値を報告し、証明項の置き換えによる変化は許す。証明者による `Main.lean` の編集は、この例外について I-148 に従う。 [起点のハッシュ](../../goal/README.md#frozen-sha-256-hashes)

3. **自由ファイルで作業する。** `goal/Goal/Impl.lean` と `goal/Goal/` の下に新設するファイルを使う。`Smoke.lean` と既存の例は引き続き通す。`Effects.lean` は固定対象外のスケッチで、今回は手を付けない。 [純粋核の設計](../design/statement-first-2026-12-08/README.md#L1-L3)

4. **`goal/` を独立させる。** `goal/` から `lean/` のモジュールを一切 import しない。旧 `lean/` は読み取り専用の参照資料とし、既存の証明は `goal/` の自由ファイルにコピーしてよい。 [証明者の規則](../../goal/README.md#prover-rules)

5. **`Impl.infer` は計算可能にする。** `noncomputable` にせず、Lean の終了検査を通す。`#print axioms Yulang.Goal.Impl.infer` に `Classical.choice` と `sorryAx` が出ないことを確認する。選択公理で型付け可能性を判定する `infer` は認めない。証明では古典論理を使ってよい。 [証明者の規則](../../goal/README.md#prover-rules)

6. **固定した命題を変えない。** 書き換え、弱化、分割、対象や量化の範囲の変更を行わない。dot 独自の置き換え命題や中間の「固定」命題を立てず、通常の補題は加えてよい。反証として数えるのは、固定した文そのものに対して Lean カーネルで確認した反例だけとする。具体的な `env` と `expr` を示し、どの `infer` でもその性質が破れることを証明するか、現行の `infer` で破れることを証明したうえで、どの `infer` でも改善できない理由を示す。内部表現の限界だけでは反証にならない。この条件を満たす反例が出たら `notes/questions/` に質問ノートを置き、他の部分の作業を続ける。`Spec.lean` を改めるのは owner だけとする。 [反証の扱い](../design/statement-first-2026-12-08/README.md#L117-L122)

7. **残る技術上の義務を確認する。** [設計のリスク](../design/statement-first-2026-12-08/README.md#L79-L89)

   - `infer` 自身が生成する境界に有限型の解があるかを判定するか、同じことを保証する構成的な求解を示す。Simple-sub と MLsub は再帰型も認めるため、それらの結果だけでは有限型での充足可能性は決まらない。
   - `Subtype` はすべてのキャスト表を量化する。式の要求検査が空の表を使う場合も、部分型付けの全キャスト表での比較を保つ。
   - 自己適用 `λx. x x` を受理し、`(int & (int -> bool)) -> bool` を覆う。循環する境界を一律に拒否しない。

8. **各周の報告に検証結果と次の義務を載せる。**

   - 厳格ビルドの `cd goal && lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` と、`lake env lean --trust=0 -DwarningAsError=true` を使った直接検査のコマンドと結果。 [検証コマンド](../../goal/README.md#verification)
   - §2 の 4 ファイルの SHA-256 実測値と、`main` の定理文。
   - `#print axioms Yulang.Goal.main` と `#print axioms Yulang.Goal.Impl.infer` の結果。
   - `goal/` 全体に残る `sorry` の件数と位置。
   - 次に残る義務。

9. **継続する規則を守り、着手前に空き容量を確保する。** Lean 4.35.0 を使う。証明で許す公理は `propext`・`Classical.choice`・`Quot.sound` のみ。`native_decide` は使わない。dot は `integration`・`integration/m1-final`・`main`・`spec` に書き込まず、`spec/` を編集しない。C703 終了時の空きは 9.8 MB だった。着手前に、不要になった旧 `lean/` モジュールの重複 `.olean` など、再生成できるビルド出力を整理する。ソースと履歴は削除しない。 [常設指示](dots-standing-orders.md#L68-L76)

**owner 質問なし。**

## I-149（2026-12-09）形ごとの判定を足すのをやめ、制約の一般の解法を一つ完成させる

**owner 了承のもと、I-149 は直ちに発効し、I-148 を補う。** 目標（`goal/Goal/Main.lean` の `main`）、固定ファイル、検証・報告の規則は I-148 のまま変えない。 [I-148](dots-inbox.md#L1921)

**現状の診断。** C713〜C724 で、値側と要求側を分けた伝播、書かれた型の構造に沿った必要条件の補題、有限グラフでの到達の判定が一般の形で証明された。これは保つ。一方、受理の側は毎周「次に拒否された形」を読み取る判定を一つ足し、候補を作って元の制約で検査し、合わなければ未判定を返す形のままである（欄一つのレコード→入れ子→分岐→複数欄→クロージャー、と続いた）。`Complete` は宣言的に型が付くすべての式についての主張なので、型付け可能な式に未判定や予算切れが一つでも残る限り `main` は閉じない。形を足す方法では終わりが見えない。

1. **新しい形の読み取り判定や、特定の拒否例のための経路を足さない。** 既存の判定は、2. の解法で置き換えるまで残してよい。

2. **生成器が純粋核で発行しうる制約の言語を、一つの型として網羅的に定義する。** 閉じた下限・上限、変数間の部分型と受理、欄の射影、呼び出し、和・交差・レコード・矢印を含む型式など、実際の生成器が出す行の形をすべて含める。生成器の出力がこの言語に入ることを Lean で示す。既存の正規化を通した後の言語でもよいが、その場合は正規化が全インスタンスまたは解の存在を保つことを示す（返すスキームは元のまま）。

3. **その言語全体に対する飽和（伝播）手続きを一つ定義する。** 型変数ごとに値側と要求側の閉じた下限・上限の集合を別々に持ち（Simple-sub / MLsub の境界の伝播に当たる）、到着するのは書かれた型の部分式に限ることから、有限の集合の上で停止することを証明する。作業量の上限や候補の予算を入れない。

4. **十分性を一般に証明する。** 飽和が矛盾なく閉じたら、その飽和状態から有限型の解を**構成的に**作れることを、言語全体について示す。候補の探索や、検査して駄目なら未判定、という形で済ませない。必要性（矛盾があれば解がない）は C713〜C724 の補題を土台にしてよい。値側と要求側の候補は C720 の反例のとおり別々に取る。

5. **`Impl.infer` の受理を 3.・4. の判定に置き換える。** 発行された制約について、解があれば元のスキームを返し、なければ拒否する。未判定の経路を残さない。これで `Complete` は「型が付く式の発行制約には解がある」（既存の生成器の補題）と判定の正しさから従うはずである。

6. **十分性が言語全体で成り立たない場合。** 飽和が矛盾なく閉じたのに有限型の解がない具体的な制約を見つけたら、それは解法の設計の問題である。Lean で確かめた例を `notes/questions/` に置き、飽和を一般の形で強めて対処する。その例のためだけの経路は作らない。固定した命題そのものへの反例（I-148 §6）とは区別して報告する。

7. **各周の報告に加えるもの。** 2.〜5. のどこまで進んだか、`Impl.infer` に残る未判定・予算切れの経路の数と場所（目標は 0）。新しい形の判定を足した周があれば、その理由。

**owner 質問なし。**

## I-150（2026-12-10）未判定と旧経路を数で追う

**I-149 を補う。目標・固定ファイル・I-149 の方針は変えない。** 監督の監査（dots-main `d404bfac3`、固定 4 ファイルのハッシュ一致、`lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` 成功、`main` = [propext, sorryAx, Quot.sound]、`Impl.infer` = [propext, Quot.sound]）では問題はなかった。一方、I-149 §7 の「未判定・予算切れの経路の数」は C740〜C742 の報告に数として出ていない。C742 の検証記録では 280 件と 1,638 件の公開推論が「成否の差分なし」で、新しい判定が公開の受理を一件も変えていないのか、変えるべき入力が集まりに無いのかが読み取れない。

1. **毎周の報告と検証記録に、次の数を表で載せる。** 同じ固定の入力集合（280 件・1,638 件・各周の実生成制約の対照）について、前周との差分も付ける。
   - 公開の `Impl.infer` が `ok` を返した件数と `untypable` を返した件数。
   - `untypable` のうち、共通判定が `some false`（解なしと確定）だった件数と、`none`（未判定）のまま落とした件数。
   - 受理のうち、`SignedPressure` の判定で決まった件数と、`LexicalWitness.inspect`・回数上限つき `GraphNormalize.saturate`・その他の旧経路に頼った件数。
   - その周で `untypable` から `ok` に変わった件数（逆向きがあれば必ず理由を書く）。

2. **未判定で落とす入力を集める。** 宣言的に型が付く（有限型の解を Lean で確かめた）のに公開の `Impl.infer` が `untypable` を返す式を、生成器の行の形が異なるものから探し、固定の対照集合に加える。見つからない場合は、どの範囲を探したかを書く。この集合の件数が 0 になることが `Complete` への近道である。

3. **`Impl.infer` から到達できる回数上限・予算を数える。** 数値の上限を引数に取る関数のうち、`Impl.infer` から呼ばれるものの名前と呼び出し箇所を列挙する。I-149 の目標はこれを 0 にすることである。

**owner 質問なし。**

## I-151（2026-12-10）速度より、数値上限を一般の判定に置き換えることを先にする

**I-149・I-150 を補う。目標・固定ファイル・方針は変えない。** 監督の監査（dots-main `ab1468054`、C750 終了時点）: 固定 4 ファイルのハッシュ一致、`lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` 成功、`main` = [propext, sorryAx, Quot.sound]、`Impl.infer` = [propext, Quot.sound]。C743〜C750 で入れ子の値 let の発行、Ω の有限型不能性、値の制約の共有などが進み、I-150 の固定対照で「未判定で拒否」は 0 件になった。一方、C750 の報告では公開入口から届く恣意的な候補数・サイズ上限が少なくとも 13 箇所あり、C745 以降ほぼ減っていない。C748〜C750 の作業の中心は展開量と実行時間だったが、速度は固定の `main` に含まれない。

1. **次の数周は、13 箇所の上限を一つずつ取り除くことを主な作業にする。** 各箇所について、(a) その候補・上限つきの判定が扱う制約を、上限のない共通の判定（I-149 の飽和と有限解の構成）で確定させる、または (b) 上限が入力から決まる十分な値であることを証明して入力依存の尺度に置き換える、のどちらかを行う。(b) の場合は、十分性の定理を示す。どちらもできない箇所は、上限を超える入力で型が付くのに拒否される具体例を探し、見つかれば I-150 §2 の対照に加える。

2. **速度の改善は、上の作業に必要な範囲に限る。** 展開量や実行時間の測定・改善を周の主な成果にしない。指数的な展開が上限の置き換えを妨げる場合だけ扱い、その理由を書く。

3. **報告に、上限の箇所ごとの表を載せる。** 箇所名、数値、その周で (a)/(b)/未着手 のどれか、前周との差。I-150 の表も続ける。

**owner 質問なし。**

## I-152（2026-12-11）I-150 の対照集合を元に戻し、「発行なし」の拒否を確かめる

**I-150・I-151 を補う。目標・固定ファイル・方針は変えない。** C757 の報告では「以前の I-150 コーパスの原生成器は未回復」として代替集合で数えた。同じ名前（280・1,638・900 件）でも中身が変わり、C750 までの数（例: 280 件で ok 135）と比べられない。代替集合には「拒否・発行なし」が 1,638 件中 126 件、900 件中 72 件ある（C750 の集合では 0 件）。

1. **対照集合を消えない形で固定する。** 元の 280・1,638・900 件を作る生成器を復元するか、復元できなければ現在の代替集合の入力そのもの（式の列）を `goal/` の外の追跡されるファイル（例: `notes/handoff/i150-corpus/`）に保存し、ハッシュを報告に書く。以後の周はその固定ファイルから数える。復元できた場合は、元の集合と代替集合の両方の表を一度並べる。

2. **「発行なし」で拒否した入力を調べる。** 代替集合の「拒否・発行なし」（126 件・72 件など）について、宣言的に型が付くかを分類する。型が付かないと Lean で確かめたもの、型が付くと確かめたもの（＝完全性の穴、I-150 §2 の対照に加える）、未分類、の件数を報告する。型が付くものがあれば、I-151 の上限撤去より優先して、その発行の欠けを直す。

**owner 質問なし。**

## I-153（2026-12-12）残る打ち切りを機械的に全部挙げ、深さ 64 の未完了を確かめる

**I-149〜I-152 を補う。目標・固定ファイル・方針は変えない。** 監督の監査（dots-main `6371a5338`、C772 終了後）: 固定 4 ファイルのハッシュ一致、`lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` 成功、`main` = [propext, sorryAx, Quot.sound]、`Impl.infer` = [propext, Quot.sound]、`Main.lean` 以外に sorry・native_decide・axiom なし。C771〜C772 で `complete_mixed_lambda_on_written_language` と `complete_value_let_on_written_language` が公開入口まで届き、残りが「生成器の出す行が書かれた言語に入る」ことにまとまってきた。これは良い方向である。一方、I-151 の台帳は手で名指しした箇所の表で、C768 では台帳外の `take 1024` が見つかった。C772 でも「残る任意の候補上限が全てなくなったことを意味しない」と書いている。

1. **公開入口から到達する定義の中の数値打ち切りを、機械的に一覧にする。** C772 の 3,871 定義の到達監査を土台に、到達する各定義の本体に現れる自然数リテラル（`take n`・`bounded n`・燃料引数・`min n`・比較の右辺の定数など）を、Lean のメタプログラムまたは同等の機械的な走査で全部抜き出す。各項目を「(a) 入力から決まる十分な尺度に置換済み」「(b) 正しさに無関係（表示・ハッシュなど）」「(c) 候補・探索を打ち切る未処理の上限」に分類した表を `notes/handoff/` に保存し、件数を報告する。走査の手順は再実行できる形で残す。(c) が 0 になるまで、各周の報告に (c) の件数を載せる。

2. **C771 の深さ 64 の負例が時間内に終わらなかった件を確かめる。** 判定が停止して否定を返すのか、未判定なのか、停止するが遅いのかを、時間制限を伸ばすか、手続きの尺度を数えて調べる。停止しない可能性があるなら、その手続きの停止証明がどこにあるかを示す。遅いだけなら、深さに対する増え方（多項式か指数か）を報告する。速度の改善は I-151 §2 どおり後回しでよい。

3. **主な作業は C772 の続きでよい。** 「生成器の出す全行が書かれた言語に入る」ことの証明、またはそれに入らない実際の発行行の具体例（I-149 §6 の扱い）を優先する。

**owner 質問なし。**

## I-154（2026-12-12）共通判定の未判定と打ち切りを、証明済みの全域判定 `totalDecision` で置き換える

**I-149〜I-153 を補う。目標・固定ファイル・方針は変えない。** 監督が別に、打ち切りのない有限木の判定器を作って検証した。資料は `notes/design/astra-fresh-plan-2026-12-12/`（`PLAN.md`、`stageA/`、`stageB/`、`dotprobe/` と各 `REPORT.md`）。測定は dots-main `0829348ce`（C778）、凍結 Spec の SHA-256 一致、監督の手元で `dotprobe/build.sh check` が終了コード 0。

- `StageB.decideScheme`：`EmittedShape s → (decideScheme s = true ↔ ∃ t, s.Instance t)`。飽和と「同一経路上の状態の再訪」で決める。深さ・回数の上限なし。
- `DotProbe.normalize`：非単純な値側の部分型を新しいスロットへ持ち上げる。`normalize_shape : EmittedShape (normalize s)`（無条件）、`normalize_instances`（`eligible s` = 部分型行の右辺が単純、のもとで解の有無を保つ）。
- `DotProbe.totalDecision s := decideScheme (normalize s)`。公理は `[propext, Quot.sound]`。`totalDecision_iff : eligible s = true → (totalDecision s = true ↔ ∃ t, s.Instance t)`、`totalDecision_reject` は無条件。
- `lexical_eligible`（`Lexical.generate` の出力）と `mixed_eligible`（`MixedMono.lexicalEmission` の出力）で、二つの候補生成器の出すスキームはすべて `eligible`。
- 固定 2,818 件：候補 2,620 件すべてで公開判定と一致（不一致 0）。候補なし 198 件は公開でも拒否。パネル外の `λg. g {0: λx. {0:x, 1:x}}` も一致。

1. **これらのモジュールを `goal/` の自由モジュールとして取り込む。** 名前空間や配置は変えてよい。凍結 4 ファイルは変えない。取り込み後に Lake 対象のビルド、`--trust=0 -DwarningAsError=true`、`#print axioms`（`Impl.infer` は Classical.choice・sorryAx なし）を確かめる。

2. **二つの候補生成器から得たスキームの判定を `totalDecision` に置き換える。** `eligible` は証明済みなので、その答えは未判定ではなく確定として扱ってよい（例：`LexicalWitness.inspect` の境界で `.inl b`）。成功時に返すのは従来どおり元のスキーム。拒否を `none` から作ってはいけない点は変わらない。

3. **不要になった打ち切りと旧経路を消す。** `GroundHorizon.uncertifiedDepths [2,3,4,1]` を含め、I-153 の (c) 項目のうち置き換えで到達しなくなったものを削除し、(c) の件数を報告する。0 になったらそう書く。消せないものがあれば、どの公開経路から到達するかを示す。

4. **その上で一般の Complete に向かう。** 残る義務は「宣言的に型の付く式には、二つの生成器のどちらかが候補を出す」こと（発行の被覆）と、公開入口がその候補を判定に渡すこと。証明するか、反例となる実際の式を挙げる。発行なしの 198 件は既存の型不能性証明の対象である。

5. **C779 までの切断・射影の証明は、置き換え後も公開経路で使うものだけ残せばよい。** 速度は後回し（I-151 §2）。各周で固定 2,818 件の回帰を取り、判定の変化を報告する。

**owner 質問なし。**

## I-155（2026-12-12）固定ゴール v2（型構築子と不変区間）に進む

**`goal/` の v1 は C780 で `main` が証明済みとして凍結のまま残す（以後変更しない）。次の目標は新しい Lake プロジェクト `goal-v2/`。** 内容: 有限の型適用 `Ty.tycon`、宣言ごとの引数の向き（共変・反変・不変・未使用）、不変位置の区間 `[lo, hi]`。オーナーの決定（2026-12-12 再確認）: (1) 区間は重なりで比較する（`[a,b] <: [c,d]` は `a <: d` と `c <: b` だけ）。同じ実引数への区間は §6.5 どおり中心を共有して合流する。(2) case の分岐は要求まで合流しない（`list int`・`list bool` は結果の下界のまま、`list 'x` を要求したときだけ合流して失敗）。(3) 分解した不変 payload は中心に束縛する。詳細は [`goal-v2/README.md`](../../goal-v2/README.md#決定) の「決定」。

1. **凍結ファイル**: `goal-v2/Goal/Spec.lean`・`Main.lean`・`Smoke.lean`・`lakefile.toml`・`lean-toolchain`（SHA-256 は README にも記載）。`Impl.lean` は仮の置き場で、自由に置き換えてよい。他の自由モジュールも追加してよい。

   ```text
   1e57070ff8f34367a3179d73423c8e0595f3e64e638864c6c40655d69359520c  goal-v2/Goal/Spec.lean
   34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2  goal-v2/Goal/Main.lean
   f0fcf1c49bd379a50cd8ceac75816a88d17e55174a603528371e812539c4615f  goal-v2/Goal/Smoke.lean
   db8ab28ed74b546022c4ff1b6aa098bc1398d6be87bd066f04fdd3b5b41c8b50  goal-v2/lakefile.toml
   ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal-v2/lean-toolchain
   ```

2. **目標**: `theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer`。公理・計算可能性の条件は v1 と同じ。
3. **進め方**: v1 の証明と判定器（`totalDecision` を含む）は `goal-v2/` の自由モジュールへ写して再利用してよい。v1 の `goal/` は書き換えない。v1 で残っていた作業（I-154 の打ち切り件数の報告など）は C781 で片付いた分を最初の報告でまとめ、以後は v2 に集中する。
4. **報告**: 各周で凍結ファイルのハッシュ一致、`lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke`、`main` と `Impl.infer` の公理、残る sorry の数を載せる。

**owner 質問なし。**

## I-156（2026-12-12）固定ゴール v3（Mono）を置く。v2 が閉じてから進む

**今の作業は v2（I-155）のまま。** `goal-v3/` は v2 の Spec をそのまま先頭に含み、4 つめの義務 `Mono Impl.infer Impl.monomorphize` を足した固定ゴール。v2 の `main` の sorry が消えて監督の監査を通るまで、v3 には着手しない（v3 の Impl を作らない）。内容: 計算可能な `monomorphize` が、`infer` の成功した閉じた入力について、`Copy`（値の右辺だけ複製、計算の右辺は一つ共有）・型変数のない単相の型付け・使用箇所ごとの精度（流入する下界の合併→なければ要求の交差→なければ任意の具体型）を満たす出力を返す。オーナー決定（2026-12-12）: `any → any` のような粗いコピーは不可、評価の保存は含めない、入力側に union を書けない点は問題にしない（v2 で表せる範囲の精度）。詳細は `goal-v3/README.md`。

1. **凍結ファイル**: `goal-v3/Goal/Spec.lean`・`Main.lean`・`Smoke.lean`・`lakefile.toml`・`lean-toolchain`（SHA-256 は README にも記載）。

   ```text
   ec659349dac0e5fad5ec4a5f59b25db15079bc4c62eafc71426ff5293db381c7  goal-v3/Goal/Spec.lean
   0e8004b8df1bba17da9d068c4dc8edfdf7f6e9aae40303cfb927e69f5778c69b  goal-v3/Goal/Main.lean
   a76ad34e1fd0c316337d6b1f754624ac5a96e6dd14c08e3dbe6a6b2460b87bad  goal-v3/Goal/Smoke.lean
   3d3cf34c517e2173558a506fcae5174c1867d2662593bc6ad3d032ae08646203  goal-v3/lakefile.toml
   ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal-v3/lean-toolchain
   ```

2. **v2 の証明は自由モジュールとして写して再利用してよい。** v2 の `goal-v2/` は書き換えない。

**owner 質問なし。**

## I-157（2026-12-13）v2 の完全性は、形ごとの認識器ではなく「全構文の正確な発行」と「区間つきの全域判定」で閉じる

**I-155 を補う。目標・固定ファイル・方針は変えない。** 監督の監査（dots-main `d8d300164`、C789 終了後）: goal-v2 凍結 5 ファイルのハッシュ一致、`lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` 成功、`leanchecker` exit 0、`main` = [propext, sorryAx, Quot.sound]、`Impl.infer` = [propext, Quot.sound]、`Impl.infer_sound : Sound Impl.infer` と `Impl.infer_principal_iff_complete` は標準 3 公理。記録は `notes/design/supervisor-audit-2026-12-13-c789/`。健全性が全入力で閉じ、主型性が完全性に帰着したのは良い。

一方、C785〜C789 の完全性は「射影とリテラルとレコードだけの本体」「別名だけの let」「読める不変 scrutinee の case」のような**構文の形ごとの認識器**を足していく形になっている。この進め方は終わりが見えない（ラムダ本体での呼び出し、一般の値・計算の let、入れ子の case、捕捉を起点とする射影…）。v1 は「前処理＋候補の発行が全構文を被覆する」ことと「打ち切りのない全域判定 `totalDecision`」の組で閉じた。v2 も同じ構成で閉じること。

1. **全構文の正確な発行。** C786 の `symbolicCaseCandidate_exact` と C789 の `infer_scopedLambda_exact` の形（`Typing Γ e t ↔ ∃ u, R.Instance u ∧ Subtype u t`）を、v2 の**全構文**（var・lit・lam・app・値 let・計算 let・record・field・ctor・payload を束縛する case）について一つの再帰的な発行関数で示す。形ごとの特別扱いは、一般の発行の特殊例として吸収してよいが、新しい形の認識器を増やさない。同じラムダ引数の読みは読みごとに正負の対を取り、入力側は要求の交差に集める（C787〜C789 の知見）。case の payload は中心（名前つきの未知）に束縛する（決定済み、I-155）。
2. **区間つきの全域判定。** C787 の `primitiveSchemeDecision` の `none`（読めない比較・融合できない複合上限・型変数を含む複合上限）をなくし、発行される全スキームについて `decide s = true ↔ ∃ t, s.Instance t` を示す。v1 の `StageB.decideScheme`／`DotProbe.totalDecision`（`notes/design/astra-fresh-plan-2026-12-12/`、v1 の goal/ に取り込み済み）の飽和＋同一経路上の再訪による停止の方法を、不変区間・中心・型適用に拡張するのが第一候補。深さ・回数の上限は置かない。
3. **`Impl.infer` = 発行 → 判定。** 1 と 2 から `Complete Impl.infer` を得て `main` を閉じる。
4. **報告。** 各周で (a) 正確な発行が被覆する構文の一覧と残り、(b) 判定が `none` を返しうる場合の一覧と件数、(c) 凍結ハッシュ・ビルド・公理を載せる。C783 の指数的な展開（`4·2^d−3`）は正しさの後でよいが、判定の停止尺度に影響するなら報告する。
5. **宣言の不整合。** C785 の「共変と宣言した引数が payload の関数の入力側に出る」例のように、宣言の向きと使われ方が食い違う入力も凍結 Spec では量化範囲に入る。これが完全性の証明の障害になったら、回避策を作り込まず、具体例と理由を報告する（固定ファイルは変えない）。

**owner 質問なし。**
