# 永続 map と set の照合

2026-12-24。対象は [仕様 §8.5](../../../spec/08-errors-std.md)、
[一般の Fold と平衡木の設計](../../design/2026-12-24-ordered-collections.md)。
[map](../../../lib/std/data/map.yu) と [set](../../../lib/std/data/set.yu)
は通常の Yulang で実装した。以下は有限な入力の実行検査である。

## 公開 API

```yulang
use std::data::map::*
my before a b = a.0 < b.0
my a = from_list before [((2,"old"),"b"),((1,"first"),"a")]
my b = insert a (2,"new") "B"
say: get b (2,"search")
say: to_list a
say: to_list b
for (key,value) in b: say (key,value)
```

```yulang
use std::data::set::*
my before a b = a > b
my a = from_list before [2,1,3,2]
say: to_list (remove a 2)
say: a.fold 0: \total key -> total + key
```

[公開 API の回帰検査](../../../crates/yu-core/tests/script_rows/ordered.rs) では、
固定した擬似乱数列の 420 組を順に挿入し 157 キーを削除する。重複と存在しない
キーを含む。Rust の `BTreeMap` で独立に求めた両時点の全要素と件数を比較する。
別の入力で、左右の比較の順、回転や後継の選択で比較しないこと、比較中の中断と
二度の再開、同値なキー自体の置き換え、保存した `nil` と不在、組と可変長の列、
型と効果、`Fold` を経由する各種の走査を調べる。

## 平衡性と永続性

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
tmp=$(mktemp -d)
{
    sed '/^pub type/,$d' lib/std/data/map.yu
    cat notes/verification/2026-12-24-language-coverage/ordered-check.yu
} > "$tmp/avl.yu"
YULANG_CACHE=off "${CARGO_TARGET_DIR:-target}/release/yulang" run "$tmp/avl.yu"
```

公開型を宣言する前の補助関数と[検査用の本文](ordered-check.yu)を一つの
利用者スクリプトとして実行する。順位を残りの要素数で順に割った余りで
未選択の要素を選び、7 キーの全 5,040 通りの挿入順を作る。各完成木から
独立に 7 キーを一つずつ削除する。実行結果は次の通り。

```text
35280
(true, 13, 4096)
(true, 12, 2048)
(true, 13, 4096)
```

全 35,280 組で挿入後と削除後のキーの範囲、対応する値、左右の高さの差が
1 以下であること、高さと件数の漸化式、根の件数を満たした。次の 3 行は
昇順挿入後、偶数キーの全削除後、元の木を再読したときの
`(全節の検査, 高さ, 件数)`。任意の操作列での不変条件や実行時間の証明は含まない。

## 核と実装の範囲

`lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
Lean CI の実行例 24 本を実行した。`OrderedTree` の比較分岐の 3 補題に公理依存は
なく、回転と経路再構築は `propext`、走査は `propext` と `Quot.sound` に依存する。
これらの命題の量化範囲は設計の「核の範囲」を参照。
