# C674 — I-140: 書かれた名前と path から行の全解へ

開始 2026-12-06T23:30:00Z、周報 2026-12-06T23:42:29.944Z、12.50 分。統合 `d94aabbd11bebc24bc84df49ee577bd0ab92e119`、常設 `7db3199e610a4cd97eea1a5ab55d7bbdb0387383`、inbox `5fcfd083eaef16eb2319e513657fae8a0c3888a9`。前回の完了心拍と C673 周報を確認した。固定・証明 [189e3fc97f6d](https://github.com/momota1029/yulang/commit/189e3fc97f6ddbb384de6aa8e457ec3df9b03791)。使用量枠は不明。

## 固定した命題と両方向

`Dots.I140.C674.ScopedNamedPathAllRowsI140C674` と `all_rows`。対象 AST と、元の全 binder 宣言位置から `Common.Row` への任意の割当てについて、独立な宣言的判断が成立することと、返却されたスキームのいずれかの具体化がその割当てに全位置で等しいことは同値。可解性、名前解決の成功、行の有限台を仮定しない。解がなければ、その元の割当ては実行側からも出ない。

宣言側は木の降下 `Reach`、宣言位置、字句の可視範囲、最も近い名前、同じ scope の普通の `my` の後勝ちを関係として定義した。実行側の走査とは別の `resolve_exact` で両方向を接続する。名前解決から元の binder・共変な包含・operation の所属族を得て、既存の全行 solver に渡す。`familyHead_path_exact` は完全修飾名が異なれば effect の番号も異なることを証明する。番号を入力には取らない。健全性・完全性および全具体化の回収はこの断片だけであり、言語一般の主型性は主張しない。

## 旧命題と AST 対照

C673 の iff は旧 AST と旧 `meaning` に対して破れていない。旧 `Header` と `HeadDeclared` が走査を共有しているという監査の指摘は、反例ではなく独立な名前解決の要件を充足しなかったということ。C672、C673 の固定した命題・依存・証明は変更していない。

- `left::flip::coin()` と `right::flip::coin()` は別の宣言に届き、別の effect を要求する。同じ族の別 operation・明示別名・一段の再公開では族の同一性は変わらない。実行側だけ呼び出しの所属を根に替えると、同じ AST の宣言的判断は成立したまま、実行側は受け手を見失う。
- 普通の `my accept` を二つ置くと後の束縛だけの場合と全割当ての解集合が同じ。順序交換で空上限側を選ぶ対照も確認。同じ module の同名 `our` / `pub` は、今回の参照時判定で失敗する。名目 field については参照時の可視一意性だけを要求し、宣言時の禁止は足していない。
- AST 上の拒否19件すべてで、実行結果が空で任意の元の行割当てが宣言的判断を満たさない。例は参照先の module 改名、隠れた module、未宣言名、同名 field、衝突する明示 import、同じ綴りの別の名目宣言。真包含、同じ binder の共有、binder 順序の変更、純粋本体と空上限、未使用の全域行も確認した。

## 検証・Yulang2 との照合

公式 Lean 4.35.0。`lake build --wfail +Yulang.I140FamilyNameIdentity674:olean` は exit 0（49 jobs）。[focused ログ](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/notes/design/i140-c674/lake-focused.txt)。`-j 1 --trust=0 -DwarningAsError=true` で対象22宣言を監査し、GitHub 上の原本から転送した固定ソースで、統合の推移依存43本・C673 固定版・今回の5 Lean ファイルを別領域で再構築。新しい監査22件はローカルと一致し、標準三公理の部分集合のみ。[再生ログ](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/notes/design/i140-c674/replay.txt)。旧 C673 の50公理出力も原本のまま再生した。全 Lake、全体監査と `tools/verify-lean.sh` は行っていない。

仕様の §2.1–2.4、§4.4/4.6、§5.1 を照合した。旧世代の監査台帳を再読したが、今回の名前解決について新しい Yulang2 実機照合はない。Rust の parser 一致は主張しない。

## 範囲と残り

一 band、一呼び出し、一行 binder scope、非再帰の単相 field。直接宣言を対象とする名前指定の一段 import まで。glob/group、import 先がさらに import の場合、複数 band、computed binding の評価順、companion の拡張、署名だけの受け手の新しい意味は対象外。実装の一般化や言語仕様への昇格はしていない。[設計と再現](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/notes/design/i140-c674/README.md)。

新しい Lean 5本と既存の集約入口・README への追記3本、補助文書・ログ、心拍のみ。今回の断片の両方向が閉じたので、I-140 の終了条件に従い、ここで次の inbox を待つ。
