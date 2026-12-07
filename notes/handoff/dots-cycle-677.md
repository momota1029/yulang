# C677 — I-142 の強化健全性を固定し、同じ命題を証明

開始 2026-12-07T10:29:29.920Z、終了 2026-12-07T10:42:38.005Z UTC（13.13 分）。統合 `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`、inbox `60f0ce5dea7a0040eab89713a45510101e0c282c`、常設 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。使用量枠は不明。C676 の完了心拍を確認。I-142 固定周・第1周。

## 証明着手前の固定

[固定コミット](https://github.com/momota1029/yulang/commit/c61e030e981d565905cc133acb53e8408073ab80) と [固定報告](https://github.com/momota1029/yulang/blob/2905a65e7dac9179651ca00c9b842f8fbcf39144/notes/design/i142-c677-freeze-report.md) を先に `work/dots-main` に公開・読み戻した。その後に証明を実装した。凍結した `Yulang.I142.C677.ResolvedRecursiveCoreSoundnessI142C677` は、任意のスコープ数、解決済み AST・操作宣言表・閉値型および有限の即時 effect key 列を持つ任意の外部環境、操作宣言の種の整合と key 列の重複なし、実際の `infer input` の返却列に属する任意の代替、その任意の自由行・自由値パラメータを量化する。具体化結果が元の環境と式で独立の `Typing` を満たすことが結論。求解の成功・候補・選出結果・有限台等は別の前提にしていない。返されない拒否・保留に型付けを与えない。

## 健全性の証明

- `external_context_related`: 任意の外部束縛列・署名表・結果について、閉値型と key の和を解釈する独立環境と、値・行制約それぞれを課す生成器の外部環境は対応する。
- `raw_models_exact142`: 任意の入力と結果について、実生成式でその結果がモデルであることと、元の解決済み AST・操作表・宣言環境の独立判断が同値。
- `infer_members_checked_models142`: 任意の実返却要素から操作表の整形式と元の式のモデルが得られる。直接正規化・準備後正規化の両方、C676 と同じ実 signed 行・値 solver の全自由パラメータで示した。
- `resolved_recursive_core_sound142`: `ResolvedRecursiveCoreSoundnessI142C677` を変更せずに証明した。衝突表は入口で `.malformedDeclarations`。handler の許可、保護・解除、および mask の由来と各規則の仕様節は [設計ノート](../design/i142-c677-soundness-freeze.md)。既存の宣言的規則を生成器や solver の別名にしていない。

## AST 対照・検証

11 の固定ガードと、key 名付け替え16条件・外部行と handler 5条件の追加対照。異なる `ping/pong` は誤捕捉せず拒否、衝突だけの改変は入力不正。action・arms を保ったまま `.all` を対象を含まない `.only` へ替えると、同じ coreView のまま実返却から拒否。保護だけの負例と、対応境界を解除した正例を確認した。

外部 `action : int ! [io]` を let 束縛して unit を返す正例は実代替があり、選んだ一具体化で有限スカラー検査が unit のみ、即時行が正確に `(19,[0])` の単元集合。証明後、外部 let と許可された handler の実返却要素に一般定理を適用する二つの証明例も通過した。

公式 Lean 4.35.0、統合 Lean tree `2f04d99a36301dc5135cb54c0d37ccefd314a414` の211依存モジュールを照合。 `LEAN_NUM_THREADS=1 lake build --wfail +Yulang.I142ResolvedCore677:olean` exit 0、214 jobs。 `+Yulang.I142ResolvedCoreSound677:olean` exit 0、216 jobs。 `lake env lean -j 1 --trust=0 -DwarningAsError=true Audit/I142C677.lean` と `Audit/I142C677Sound.lean` は exit 0、固定・対照7宣言と証明・適用6宣言を監査し、標準三公理の部分集合のみ。固定 Git blob と [証明コミット](https://github.com/momota1029/yulang/commit/0f83dca0a3e413bb38845473f1913c4748dc99e7) のソース・監査を別領域に取り直し、厳格再コンパイルの監査出力が元と一致。再実行では元の統合依存キャッシュを再利用した。全パッケージ、全体 Audit、Rust は実行していない。C675 の凍結ソース・監査および C676 の証明の blob は不変。追加4 Lean ファイル、既存集約3パスへの追記、設計・固定報告・補助対照・監査2本、周報・心拍を作業枝に反映。

## 残る範囲

多相 echo の `k x` の保留は既知のまま。完全性・主型性・停止性・elaborator の仕様適合、Rust との一致、名前解決再開は主張しない。新しい質問ノートはなし。I-143 の発効条件である I-142 の成功報告をここで満たすが、今周は I-143 に着手せず、次回に再開入口・完全性と主型性それぞれの別命題を新規に固定する。
