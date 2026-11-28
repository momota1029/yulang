# C499 → C500 統合前の字句検査

C499 の公開範囲の Lean 新規ファイルを、固定 authority `46cf6f91fd34dce95eb28aa4c81a4e8939bd24b9` にある `tools/verify-lean.sh` の追加行用字句条件に照らした。スクリプト全体は実行していない。

`lean/Yulang/GeneralDeclarativeI65I74G06DeclaredComparison499.lean`（公開 blob `c6c24a5222d47e9bca112926daf00f3fcbc1b0e7`）の 125 / 128 行にある局所仮定の名前 `admit` が、同スクリプト 68 行目の禁止単語検査に一致する。Lean が仮定を未証明にしているわけではないが、I-94 の字句条件には違反する。C499 の対象ビルド・公理確認が通ったことは統合ゲート合格を意味しない。

推奨修正は以下の局所名を定義と使用箇所で一緒に改名するだけ。公開済みファイルを独断で書き換えないため、この周では提案のみ。変更の統合は監督側で判断してほしい。

```diff
-    have admit : (admitContext table context lo && admitContext table context hi) = true :=
+    have admittedEndpoints : (admitContext table context lo && admitContext table context hi) = true :=
-    have emitted : compileInContext table context lo hi = some rows := by simp [compileInContext,admit,eq]
+    have emitted : compileInContext table context lo hi = some rows := by simp [compileInContext,admittedEndpoints,eq]
```

同じ公開 blob から作った別のローカルコピーで、この2箇所だけ変更。Lean 4.35.0 の対象コンパイルと専用 Audit の `--trust=0 -DwarningAsError=true` は終了0で、C499 公開版と監査出力が全バイト一致した（出力 SHA-256 `a2bc25e5909c79a3209d2db57ef1f6ccd421f1cac6f297ed8ed820a35aa7160b`）。候補 blob は `7642f9d812545b7c52119514e52dc7087d1a2e26`。命題も通常の実行コードも変えない。C498 で I-101 に従い記録した Audit 二重 import の移設明細は、この別件の2行改名の許可ではない。
