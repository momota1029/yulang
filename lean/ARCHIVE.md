# 旧証明の退避と取り出し方

2026-12-16 の退避前の版は [`972ef645e`](https://github.com/momota1029/yulang/tree/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean)。
この版の `lean/` には、退避したモジュールと、それらが使っていた定義・監査・ビルド設定が
そろっている。2026-10 のスプリントを保存した `archive/proof-sprint-2026-11-04` とは別の版である。

## 現行ツリーを変えずに読む

以下はリポジトリのルートから実行する。指定したコミットの履歴が必要になる。

```sh
rev=972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc
git show "$rev:lean/Yulang/GeneralNominalMixedCandidateExample.lean"
git ls-tree -r --name-only "$rev" -- lean/Audit/
```

当時の Lean プロジェクトを別のディレクトリに展開して調べる場合は、次のようにする。
退避したファイルだけを現在の `lean/` に重ねると、定義の版や監査の範囲が混ざる。

```sh
out=$(mktemp -d)
git archive --format=tar.gz -o "$out/lean.tar.gz" "$rev" -- \
  lean tools/Reach.lean tools/AxiomGate.lean tools/verify-lean.sh .github/workflows/lean.yml
tar -xzf "$out/lean.tar.gz" -C "$out"
echo "$out"
```

展開先の `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` を使える。
旧版の既定ビルドは約 1 万モジュールに及ぶ。個別監査は同じ場所で
`lake env lean --trust=0 Audit/Cycle220Target.lean` のように実行する。
履歴を比較する旧スクリプトや当時の Rust まで必要な場合は、代わりに
`git worktree add --detach "$out/repo" "$rev"` で同じ版の全体を開く。

## 境界の決め方

[退避前の調査](../notes/verification/2026-12-16-proof-inventory/README.md) を起点に、
旧研究の `Yulang.General*` 系列だけを `Yulang/` 内の退避候補とした。
系列外の全モジュール、統合設計 §6 の周辺、Fresh、Main、仕様例、実行例、
照合ツール、`spec/` や Lean の解説で参照するモジュールを残し、import の依存先も残した。
当時の `General*` 8,475 本のうち 126 本が残る。例えば
[GeneralNominalProgressObstruction](Yulang/GeneralNominalProgressObstruction.lean)
は [role 解決の停止性](../spec/06-roles.md) の反例を与える。

| 対象 | 退避前 | 現行 | 退避分 |
|---|---:|---:|---:|
| `lean/Yulang/*.lean` | 9,851 | 1,502 | 8,349 |
| 旧サイクルの個別監査 `lean/Audit/*.lean` | 3,431 | 0 | 3,431 |
| 直下の `B2Check` と `B2*Probe` | 4 | 0 | 4 |
| [Audit.lean](Audit.lean) の `#print axioms` | 10,306 | 9,578 | 728 |

退避したファイルは計 11,784 本。旧サイクルの個別監査は、そのサイクルの実装と照合するため
一式で保存した。直下の `Audit.lean` は現在も CI で実行する。
残した宣言の `#print axioms` と許可公理の検査は維持した。
`Yulang.lean` では退避対象への import と重複 32 件を取り除いた。
退避コミットで編集した Lean ソースはこの 2 ファイルだけで、Lake の既定ターゲットと CI は変えていない。
別のコミットで Rust との照合用の `RunDynamic.lean`、`RunConsumers.lean` に識別子の情報を追加した。

退避前の `lean/` の Git tree は `1140677fa6fbe8e4aae5fd9e86f5256e0074e025`。
退避前後を比較するときは [検証記録](../notes/verification/2026-12-16-proof-inventory/archive.md) を参照する。

## 有限ランク遷移の振舞い証明の旧名

有限ランクの遷移系を有限木で分類し、検査済みの有限グラフから実行する証明は、
現在の `SublistEnumeration`、`FiniteRankBehavior`、`FiniteBehavior*` にある。
分類は古典論理を使う非計算的な構成であり、グラフの実行に関する定理は
グラフが元の遷移系を表現するという仮定のもとで成り立つ。

旧名を参照する記録を読むには、改名前のコミット
`bf041db35e57b2b3b7268aab879cbb7beb8e352d` を使う。
`GeneralRebaseFiniteSlices268` は `SublistEnumeration`、
`FiniteRankBehavior269` と、末尾が `269` の `FiniteBehavior*` は
それぞれ末尾の番号を除いた名前に対応する。どの定理も改名先に同じ主張で残している。

```sh
rev=bf041db35e57b2b3b7268aab879cbb7beb8e352d
git show "$rev:lean/Yulang/FiniteBehaviorCheckedRun269.lean"
```
