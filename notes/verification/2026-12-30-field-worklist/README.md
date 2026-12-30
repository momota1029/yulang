# 名義型の項目を依存順に解決する費用

2026-12-30。対象は [初回検査の更新計画](../../design/2026-12-22-inference-cost.md)
の第 1 項と、第 2 項の予備調査。比較元は `ced55d4e80`、比較先は同じ版に
今回の `rows/` の変更だけを適用したもの。並行した実行系変更はどちらにも含めない。

## 観測の単位

`x.part.part.amount` を解決するとき、通常の経路では途中の受け手の型を得るために、
関数の制約グラフの複製を解く。次の項目を選ぶまでに同じグラフが大きくなる。
長さ D の一本道で各段に定数個のポートが増え、各段で解き直すと、
仮計算に渡すポートの延べ数は D の二乗に比例する。

今回の経路は、供給元が決まるのを待つ読取りをポート別に記録し、追加された
制約辺だけを索引に足す。各読取りが待機から出るのは高々 1 回。
同じ段に w 件なら、元の選択順を保つ整列には最大 O(w log w) を使う。
候補グラフの複製 1 回と最終検査は残る。途中で進めない場合や最終検査に
失敗した場合は候補を捨てて通常の経路に戻るため、その分の費用もあり得る。
型推論全体の計算量についての主張はしない。

[一時カウンタ](counters.py) は `solve_body` の通常の `g.probe()` の回数、
その直前のポートの延べ数、`finish_graph` の回数を数える。最後の数には
確定前の候補検査も含む。テスト用の比較だけに使う複製は除く。
「直接選択なし」はドットが残り、かつ `Declared::read` がどのドットにも
成功しなかった仮計算の回数。連鎖 2 例は関数 1 個、値は入れ子のリテラル。
この順序で同じ Prelude を使うので先頭の入力には共通の初期化が入る。

| 入力 | 仮計算 前→後 | 延べポート 前→後 | 直接選択なし 前→後 | 最終検査 前→後 |
|---|---:|---:|---:|---:|
| chain3 | 5→2 | 50→14 | 4→2 | 10→10 |
| chain12 | 12→0 | 468→0 | 11→0 | 2→2 |
| missing | 531→527 | 35,053→34,821 | 435→435 | 1,075→1,075 |
| stats | 111→111 | 7,037→7,037 | 91→91 | 212→212 |
| pcatools | 697→697 | 47,502→47,502 | 562→562 | 1,234→1,234 |

## 検査時間

[比較器](compare.py) は [既存の計時処理](../2026-12-30-layout-headers/probe.rs)
で `Prelude::inspect_at` を呼ぶ。毎回新しい検査を開始し、プロセス内で Prelude を共有する。
起動、ファイル読込み、プログラム実行を含めない。検査成功と公開型、警告、
`control_words()` の値を各組で照合する。入力は 32 関数の `.part` を 3、12、24 段に変え、
段数による解き直しの増加を見る。値の構築は構文上の入れ子を避けて段別に束縛する。
`single` は 12 段で 1 関数だけ。残りは標準ライブラリを読む対照例。

Linux / WSL、Core i7-12700、CPU 2、rustc 1.100.1、release、`syntax,pdf`、
mimalloc、`YUAMI_CACHE=off`。両版を交互に先行させ、入力ごとに第 0 組を予熱として除外し、
3 組の中央値と範囲を示す。変化率は各組で求めた後の集計値。

| 入力 | バイト | 前 ms | 後 ms | 組ごとの変化率 % |
|---|---:|---:|---:|---:|
| short | 1634 | 3.18 (2.11〜4.50) | 1.90 (1.64〜5.32) | -10.30 (-63.51〜67.18) |
| medium | 3512 | 5.76 (5.57〜7.89) | 2.80 (2.56〜4.04) | -49.75 (-55.52〜-48.87) |
| long | 6056 | 16.24 (13.51〜20.62) | 3.90 (3.83〜6.56) | -71.64 (-76.00〜-68.18) |
| single | 731 | 1.04 (1.01〜1.46) | 1.14 (1.06〜1.73) | 9.40 (5.42〜18.52) |
| stats | 36 | 51.07 (31.54〜52.35) | 36.74 (35.72〜46.22) | -11.72 (-30.05〜16.50) |
| missing | 32 | 207.06 (174.61〜212.61) | 181.88 (147.82〜224.84) | -12.16 (-15.34〜5.75) |
| pcatools | 1264 | 461.67 (415.32〜492.52) | 355.25 (342.24〜370.01) | -24.87 (-25.87〜-14.46) |

[最終比較の生データ](samples.csv)。32 関数では 12 段と 24 段で全組が短縮した。
3 段では変動が大きい。1 関数だけの `single` は 3 組とも遅く、中央値の差は
約 0.10 ms。この規模でも速くなるとは言えない。`pcatools` は全組で短縮したが、
仮計算回数と延べポート数は同じで、今回の解き直し削減による短縮とは判定できない。
`stats` と `missing` は変化の向きが揃わなかった。

[予備比較](pilot.csv) はビルドが並行し、各段で密な数値演算の有無を再検査した版。
対照例でも短縮が出たため、全コンテナ表の確認を開始時と確定前にまとめてから、
Rust のビルド終了後に最終比較を行った。両比較を合算していない。
測定用プロセスは予備・最終の計時各 2 と計数用テスト 4 の計 8。
計時は 7.49 秒と 5.06 秒、テスト実行は計 22.56 秒で、ビルドを除く合計は約 35 秒。
このうち 1 回は別ツリーのバイナリが再利用されて対象テスト 0 件となり、値を採用せず
計数用の関数名をバイナリ内で照合して取り直した。再現手順では出力先を版ごとに分ける。

## 正しさの検査

- 担当箇所の単体テスト 12 件、`editor_members`、`script_methods`、
  `script_nested_columns`、`script_text` の 162 件、`script_rows` のうち
  `fields`、`method_arguments`、`method_bodies`、`recursive_methods`、
  `result_members` に該当する 80 件が成功した。機能は `syntax` を指定した。
- 比較用の一時入力 120 本は、公開・非公開関数、匿名レコード、型引数、
  `any`、局所関数の捕捉、メソッド、分岐・添字・算術と上記の連鎖を含む。
  成功 84 本の実行結果、出力、公開型、警告と、拒否 36 本の診断のデバッグ表現が
  比較元と一致した。両方が誤る可能性はこの比較では検出できない。
- `lake build --wfail Yulang.RoleAtUse` と、`Audit.lean` の同名前空間に対する
  `#print axioms` を `lake env lean --trust=0` で検査した。
  `field_worklist` の依存公理は `propext` と `Quot.sound`。
  初期の所有者と各伝播が通常の解で成立するという前提を置く。
  Rust の実装についてこの前提の成立までは証明していない。

## 同梱の宣言を事前検査するための調査

`text/interfaces.rs` の独立して検査される 9 グループを `prepare` に通した。
文字列ビューなどを含む 14 表、関数 68 項目、メソッド 49 項目。117 項目中 116 に
`dispatch` があり、うち 23 に呼出先表の要素、要求表、共有状態のいずれかがあった。
同一のスキームを複数の表に載せている可能性があるため、定義の個数としては扱わない。
`std::float` は 12 メソッド全てに `dispatch` があり、上記 3 種の依存は見つからなかった。
公開型の表示だけでは呼出先を復元できるか判定できない。次の照合はこの小さなグループから始める。
統計ライブラリ全体はこの 9 グループに含まれない。保存や検査の省略はまだ行っていない。

## 再現

本変更を含むコミットのルートで行う。次の手順は検査対象の 2 ツリーを
`git archive` で一時ディレクトリに作る。カウンタは計時の後にそのコピーだけに加える。
過去の結果だけを再集計するには `python3 -B "$v/compare.py" "$v/samples.csv"` を使う。

```bash
set -eu
v="$PWD/notes/verification/2026-12-30-field-worklist"
link="$v/../2026-12-30-layout-headers/link.sh"
d=$(mktemp -d "$HOME/.cache/yu-fields.XXXXXXXX")
base=ced55d4e8027728f39ed9c66ae9ba046ce0f3704
rev=$(git log -1 --format=%H --diff-filter=A -- "$v/compare.py")
r=crates/yu-core/src/effect/nominal/syntax/script/rows
export CARGO_BUILD_JOBS=5 YUAMI_CACHE=off
for variant in base new; do
    tree="$d/$variant"
    export CARGO_TARGET_DIR="$d/$variant-release"
    mkdir "$tree"
    git archive "$base" | tar -xf - -C "$tree"
    if [ "$variant" = new ]; then
        git diff "$rev^" "$rev" -- "$r" | (cd "$tree" && git apply -)
    fi
    (cd "$tree" && cargo build --locked --release -p yu-core --lib --features syntax,pdf)
    cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$d/lib$variant.rlib"
    bash "$link" "$CARGO_TARGET_DIR" "$d/lib$variant.rlib" "$d/$variant-probe"
done
timeout 180 python3 -B "$v/compare.py" 2 "$d/base-probe" "$d/new-probe" > "$d/times.csv"
python3 -B "$v/compare.py" "$d/times.csv"

export CARGO_PROFILE_TEST_DEBUG=0
export YU_WAVE_CHECK=$(python3 -B "$v/counters.py" fixtures "$d/inputs")
for variant in base new; do
    tree="$d/$variant"
    export CARGO_TARGET_DIR="$d/$variant-check"
    python3 -B "$v/counters.py" instrument "$tree"
    (cd "$tree" && cargo test --locked -p yu-core --features syntax --lib -- \
        audit_graph_traffic_2026 audit_interface_traffic_2026 --test-threads=1 --nocapture) \
        > "$d/$variant.log" 2>&1
    python3 -B "$v/counters.py" summary "$d/$variant.log"
done
```
