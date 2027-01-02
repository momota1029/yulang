# 大きな入力を途中で止めたときの記録

[モデルとの照合](README.md) のほかに、深さ 32、64 の検査で何が起こるかを調べた。
2027-01-02、`4292adfe822cbec4fdfcc536f24c1fda25dd31c0`、
Linux x86-64、[再現スクリプト](reproduce.sh) と同じ dev 設定。
時間を比較するベンチマークは行っていない。以下は単発の診断で、上限時間は安全のためのもの。
同一の制限時間内で終わるかは負荷によって変わる。

## 入力と方法

`verify.py` のある場所で以下のように対象を作った。元の生成物と下の関数の出力は
n が 4 から 6、経路 2 種、注釈 2 種の 12 本でバイト一致した。

```sh
python3 -B - "$scratch" <<'PY'
from pathlib import Path
import sys
from verify import example
out = Path(sys.argv[1])
for n in (4, 5, 6):
    for path in (0, 1):
        for name, ann in (("", ""), ("check", ": int")):
            (out / f"{name}{path}{n}.yu").write_text(example(n, path, annotation=ann)[0])
PY
```

手元で再現する場合は `reproduce.sh` の各モードのリンク直後に同じ一時領域で生成する。
`ulimit -c 0`、通常の検査は `ulimit -v 1800000`、デバッガは `ulimit -v 3000000`。
入力が大きいので既定の検査からは外してある。実行画像を走らせない。

| 版 | 操作 | 結果 |
|---|---|---|
| 元の版 | 表示ありの `check_at`、先頭が check05.yu の列、上限 15 秒 | 最初の結果を出す前に 124 で打ち切り |
| 元の版 | 05.yu の宣言を生産側だけ、射影側だけ、最後の result を除いたもの、全文の順で別々に表示ありで検査、各 3 秒 | 前 3 件は Ok、最後は 124 |
| 元の版 | 生産側の宣言と `our result = pair5 1 true` だけ、両モード、上限 3 秒 | 124 |
| 走査内の共有 | `timeout 8 ./oracle {05,15,check05,check15,06,16,check06,check16}.yu` | 先頭 4 本が順に成功、成功、成功、型矛盾。次の出力前に 124 |
| 構築時の証拠 | 同じ順で `timeout 10` | 先頭 4 本は同じ。06、16、check06 も成功。最後の出力前に 124 |

両モードは [oracle.rs](oracle.rs) の順。単独の表示あり検査は
`Prelude::standard()` 後、各ファイルで `check_at(text, None, true)` を 1 度だけ呼んだ。
両試作の n ≥ 5 で成功した入力の公開型はともに無表示。
列の途中で止めたとき、残る各ファイルが単独で上限を超えるとは言えない。

## スタック一断面ずつ

最初の gdb 自体を中断する方法は有効なスタックを採れなかった。
そこで診断用に限り、Linux の `alarm(1)` を oracle.rs のモードごとの検査直前に入れ、
同じライブラリにリンクした。最初に中断した検査のスタックを読んだ。

```sh
sed '/for types in \[false, true\] {/a\            unsafe extern "C" {fn alarm(seconds: u32) -> u32;} unsafe {alarm(1);}' "$dir/oracle.rs" > probe.rs
python3 -B compare.py --link "$CARGO_TARGET_DIR/debug" "$scratch/probe"
DEBUGINFOD_URLS= timeout -k 2 8 gdb -nx -batch -ex 'set pagination off' \
  -ex 'set disable-randomization off' -ex 'handle SIGALRM stop print nopass' \
  -ex run -ex 'bt 500' --args "$scratch/probe" "$input"
```

- 元の版の 05.yu は `Driver::parameter → hidden_callback → protect_fields → Data::inert_product`。
  この版だけ `bt 300` で読んだ。
- 走査内の共有版の 06.yu は `Data::accepts_inert` の再帰からハッシュ表の検索に入ったところ。
- 構築時の証拠版の 06.yu は `apply::dag::Shape::wide` の再帰中だった。
  [実装](../../../crates/yu-core/src/effect/nominal/syntax/script/apply/dag.rs#L232-L263)
  は既に同じタプルを共有し、1 回の走査に残量を設ける。全体で何回走るかは別の問題になる。

これらは各経路の存在を示す。所要時間の割合、タイムアウトの唯一の原因、
型制約の求解時間、実用入力での短縮率は求めていない。
