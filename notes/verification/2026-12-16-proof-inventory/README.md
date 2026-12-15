# Lean の依存と退避した場合の影響

> これは退避前の調査記録である。以下の件数と再現手順は `972ef645e` の作業ツリーに対応する。
> 実際に退避した範囲は[退避と取り出し方](../../../lean/ARCHIVE.md)、
> 退避後の照合は[検証記録](archive.md)を参照する。

2026-12-16。調査時点の `lean/` は `f45a08026` と同じ tree
`1140677fa6fbe8e4aae5fd9e86f5256e0074e025`。証明・既定ターゲット・監査・CI は変更していない。

[モジュール別一覧](modules.csv) の `outside=1` は、下記の入口群から import をたどっても
届かない 9,308 本を表す。**全てが当時の既定ビルドに入る**。そのまま別の場所へ移せる
という判定には使えない。個別の調査では [仕様からの参照候補](spec.csv) も確認する。

## 何を起点にしたか

| 起点 | `lean/Yulang/` 内のモジュール数 | 読み方 |
|---|---:|---|
| [RecursiveExecution.sound](../../../lean/Yulang/RecursiveExecution.lean) | 23 | 定理の型・証明本体から参照する非システム宣言 1,635 件の定義元 |
| `recursive` | 42 | 上記定理のファイルを読み込むための import。自身を含む |
| `core` | 67 | [統合設計](../../design/2026-12-15-unified-inference.md) §6 周辺の 17 入口とその依存。別に Fresh 8 本 |
| `fresh` | 82 | `Fresh.lean` と `Fresh/Audit.lean` |
| `examples` | 401 | `Main.lean`、`SpecExamples.lean`、`SpecExamplesSettled.lean` |
| `runners` | 214 | `Run*.lean` 49 本と `tools/census/*.lean` 5 本 |
| `core`、`fresh`、`examples`、`runners` の和集合 | 543 | 各列には重複がある |
| 和集合の外 | 9,308 | `outside`。うち `GeneralDeclarative*` 3,786 本、`GeneralDictionary*` 1,446 本、`GeneralNominal*` 1,257 本 |
| [Lake の既定ターゲット](../../../lean/lakefile.toml) | 9,851 | `Yulang` と `Yulang.EOFRoleInference` の和集合 |

最初の見積もり 9,310 本から `SpecExamples.lean` が直接読む
`CommonDeclarationVarianceExamples` と `CommonRoleFiniteShadowExamples` を除いた。
`SpecExamplesSettled.lean` だけではこの 2 本を拾えない。
`Main.lean` は旧 M1 の入口。`core` の範囲は [inventory.py](inventory.py) の
`COMPANIONS` に明記した調査上の選択で、定理自身の依存は `sound` 列で確認できる。

## 9,308 本を一括で退避した場合

| 影響先 | 現在の依存 |
|---|---|
| [Yulang.lean](../../../lean/Yulang.lean) | 9,301 本を直接 import。6 本は間接依存。残る [EOFRoleInference](../../../lean/Yulang/EOFRoleInference.lean) は参照用の独立した既定ターゲット |
| [Audit.lean](../../../lean/Audit.lean) | 98 本を直接 import。全体の `#print axioms` 10,306 件のうち 6,798 件の定義元。モジュール単位の許可公理検査では 242,464 宣言が対象から外れ得る |
| [個別監査](https://github.com/momota1029/yulang/tree/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit) | 3,431 本中 3,427 本が直接依存。間接依存を含め 3,430 本。例外は `Cycle575I111S2ByteWindowPreflight` |
| [仕様](../../../spec/) | [§6](../../../spec/06-roles.md) に 2 本、[§7](../../../spec/07-display.md) に 1 本、[§10](../../../spec/10-inference-core.md) に 96 本の参照候補。重複を除くと 98 本 |
| 記録・資料 | `notes/verification/` の 2,235 ファイルに 5,364 本、`notes/design/` の 186 ファイルに 911 本の参照候補。調査した文書等の全体では 2,801 ファイルに 7,534 本 |

[Lean CI](../../../.github/workflows/lean.yml) は既定ビルド、`Audit.lean`、実行例 13 本を検査する。
`Audit/*.lean` を個別に走らせる処理は旧検証用の [verify-lean.sh](../../../tools/verify-lean.sh)
にあり、変更範囲等によって対象が変わる。このスクリプトにはファイル削除の検査もある。
[Fresh/check.sh](../../../lean/Fresh/check.sh) は Fresh を分離ビルドし、指定に応じて
5 本の Export と Rust・JIT の照合も行う。各実行例と Fresh の import は集計に含めた。

`Yulang.lean` のローカル import は 9,844 回、重複を除くと 9,812 モジュール。
うち 3 本は `Main`、`SpecExamples`、`SpecExamplesSettled` である。2 回ずつ現れる 32 本は `barrel=2` で抽出できる。
`outside=1` で `prints`、`audits`、`refs` が全て 0 のものも 304 本ある。
これらは全て他の `Yulang/` モジュールから直接 import されている。

## ほかの入口からも届かないファイル

既定ターゲット、実行例、Fresh、Main、仕様例、全監査、`tools/*.lean` の閉包の外には
次の 4 本が残る。いずれも `lean/` 直下にあり、上の 9,851 本とは別に数えた。

| ファイル | 内容と注意点 |
|---|---|
| [B2Check](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/B2Check.lean) | リストの置換・重複に関する `#check` |
| [B2LiteralProbe](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/B2LiteralProbe.lean) | 文字列・リスト・リテラルの `#check` |
| [B2SolverProbe](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/B2SolverProbe.lean) | `CommonBoundRefSolver` に対する 2 件の `#eval` |
| [B2SafetyProbe](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/B2SafetyProbe.lean) | [CommonPatternComputationSafety](../../../lean/Yulang/CommonPatternComputationSafety.lean) と同じ名前空間・定理名を持つ別の証明。監査の `typing_safe` は後者を参照する |

## 一覧の読み方と再現

`modules.csv` は 1 行 1 モジュール。上記の 0/1 列に加え、`sound` は定理から届く宣言数、
`decls` は読み込んだ宣言数、`prints` は `Audit.lean` の `#print axioms` 件数。
`barrel` は `Yulang.lean` からの直接 import 回数。`users` と `audits` はそれぞれ
`Yulang/` と `Audit/` 内で直接 import するファイル数。`refs` は資料等で一致したファイル数。

ビルド済みの同じリビジョンでリポジトリのルートから実行する。初回は `lean/` で
`lake build --wfail` が必要。生の宣言表、全 import 辺、監査別の影響、資料別の参照先は
再生成できるため Git には重複して保存しない。

```sh
v=notes/verification/2026-12-16-proof-inventory
out="$(mktemp -d)"
echo Yulang.UnifiedInference.RecursiveExecution.sound > "$out/roots"
(
  cd lean
  YULANG_REACH_ROOTS="$out/roots" YULANG_REACH_OUTPUT="$out/decls.tsv" \
    lake env lean --trust=0 ../tools/Reach.lean
)
python3 -B "$v/inventory.py" "$out/decls.tsv" "$out"
cmp "$v/modules.csv" "$out/modules.csv"
cmp "$v/spec.csv" "$out/spec.csv"
# 例として role 解決の停止性の反例の依存先、直接の利用元、資料の順に調べる
m=Yulang.GeneralNominalProgressObstruction
awk -F, -v m="$m" '$1==m' "$out/imports.csv"
awk -F, -v m="$m" '$2==m' "$out/imports.csv"
awk -F, -v m="$m" '$1==m' "$out/references.csv"
```

- [Imports.lean](Imports.lean) は Lean の `parseImports` で `lean/` と `tools/` の
  14,283 ファイルのヘッダを読む。`imports.csv` はローカルの辺のみを重複なしで出力し、
  `audit.csv` は個別監査から `outside` に届くかを記録する。
- [Reach.lean](../../../tools/Reach.lean) は宣言の型と opaque を含む値の定数をたどる。
  対象は読み込まれた非システム宣言 293,490 件。全 `#print axioms` の名前を定義元と照合した。
  この調査では既存のビルド成果物を用いた。全証明の再ビルドや公理監査の再実行はしていない。
- `references.csv` はパス・モジュール名・完全修飾された宣言名などの文字列照合。
  仕様ではバッククォート内の短いモジュール名・名前空間付きの宣言名も含めた。同名の語による誤検出、
  短縮名や動的に構築したパスの見落としがあり得る。対象のディレクトリと拡張子は
  `references` に明記した。ガイド、未追跡ファイル、リポジトリ外の利用は調査対象外。

## Rust の依存整理と再計測

`6147a7d3a`。workspace の 5 パッケージは全て使用中。`yu-syntax` が参照するのは
ローカルの `chasa-recover` であり、未使用だった外部の `chasa` と、その経由の
`copy-range` を依存から外した。`cargo xtask check-graph` で
`chasa-recover`、`yu-syntax`、`yu-core`、`yu-playground` の順序を検査する。

[前回](../2026-12-15-check-types-census/parse/README.md) と比較した。
[固定 610 件](../2026-12-15-check-types-census/parse/execution.csv) の入力バイト、
型検査の成否・公開型・診断、実行の成否と失敗理由に差はない。型検査成功 302、実行成功 286。
型検査失敗 308 件は Unknown 127、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。実行時失敗は 16 件。

[Y2 原文](../2026-12-15-check-types-census/parse/raw.csv) は runtime 91/128 本が正常実行、
72 本が標準出力一致。examples は 27/34 本が正常実行、23 本が標準出力一致。
計 162 本の入力ハッシュ、公開型、実行判定、出力と診断の一致判定は変化なし。
現行 examples 47 本と playground 11 本は CLI で型検査・実行に成功した。

[交互計測](../../../tools/census/runs.md) で基準版 `301c0cfdf` と共通の成功 193 件は、
推論中央値の合計が 202.48 → 229.35 ms、99 件で増加した。別のビルドも並行している。
下表は Y2 の保存値と両方で計測できた入力の合計。計測環境と区間が異なる。

| 集合 | 件数 | Y3 推論 ms | Y2 build_poly ms | Y3 実行 ms | Y2 実行 ms |
|---|---:|---:|---:|---:|---:|
| 固定集合 | 256 | 589.70 | 67720.80 | 176.22 | 14745.38 |
| runtime 置換なし | 66 | 247.44 | 17480.20 | 112.80 | 8741.84 |
| runtime 一時ファイルあり | 25 | 952.36 | 7680.40 | 30.87 | 1024.04 |
| examples | 27 | 74.22 | 5946.30 | 9.48 | 67.48 |

今回の整理による §6 の未対応項目の減少は 0。解決済みの核で扱える再帰と符号付き捕捉の
範囲は従来通り。群を決める宣言解決、一般の role 辞書、操作に応じた一般の payload、
Rust の伝播とスキームへの対応は残る。
