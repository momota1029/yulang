# Rowan を使う通常ビルドの関数適用と推論グラフ（2026-12-27）

YuMark の 2 原稿でコンパイル本体の命令数は 2.16〜2.36%、メモリの要求回数は 3.11〜3.66% 減った。
既定設定のコンパイル時間の中央値は 2.50%、9.12% 短縮したが、大きなページを無効にすると格子路で 2.01% 延びた。
最大 RSS の中央値は 4.21%、7.44% 増えた。処理量の削減を採り、常駐メモリと実時間のばらつきを残る課題とした。

## 減らした処理

1. `715921cd47` を基準とし、`b0ca3367fd` で関数適用の構文の再走査と名前の検索を減らした。
   同一 `Driver` の `Chains` が持つ完全なオペランドだけを型推論とコード生成で共有する。
   `with` の末尾を落とした列などは登録しない。再利用時も引数とエフェクトを検査し、呼び出し時の環境で名前を引く。
   組み込み操作の解決済みの計画には従来の深さと位置の条件を残した。
   リストと括弧では先頭の子を取り直さず、識別子や子の数だけが必要な箇所では green tree を直接読む。
   環境の容量が 3 以下のときだけキーを直接比較する。大きな環境には名前用のランダム化ハッシュを維持した。
   追加費用は未登録時も行う構文表の検索と、ヒット時の `Rc` の参照数更新。キャッシュの生存期間は変わらない。
2. `a2346e3fd0` では推論グラフの `visit` と同じ訪問印を、関数の境界、矢印、コールバックの探索にも使った。
   内部番号 0〜63 を 1 語に入れ、以降は疎な集合を使う。入出力を区別する探索では
   `2 * port + polarity` をキーとするので、先頭 32 ポートの両方向が 1 語に収まる。
   作業スタックの先頭 4 件はインラインに置き、大きくなった場合も取り出す順序を変えない。
   訪問済みかどうかは引き続き期待定数時間で判定する。探索ごとに固定長のスタック領域を使い、
   小さな探索で作業表やスタック用のヒープ確保を省く。型の規則、構文、Lean の核には変更がない。

## コンパイル中の処理量

[花とグラフ](../../../examples/yumark_graphics/main.yu)（3,240 バイト）と
[格子路](../../../examples/yumark_paths/main.yu)（3,890 バイト）を標準ライブラリとともに処理した。
[3 版の測定値](profile.jsonl)で `syntax` は 1 段目、`after` は両段を含む。
変化率の基準は旧版。各条件 1 回。

| 原稿 | 対象 | 旧版 | 構文と名前 | ＋グラフ | 変化率 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | カーソルの確保 | 377,886 | 347,792 | 347,792 | −7.96% |
| 格子路 | カーソルの確保 | 374,752 | 348,573 | 348,573 | −6.99% |
| 花とグラフ | `Graph::propagate` | 44,187,551 | 44,227,873 | 35,475,617 | −19.72% |
| 格子路 | `Graph::propagate` | 48,464,329 | 48,477,759 | 39,250,941 | −19.01% |
| 花とグラフ | `Prelude::compile_body` | 1,218,812,267 | 1,201,043,221 | 1,190,006,000 | −2.36% |
| 格子路 | `Prelude::compile_body` | 1,352,014,398 | 1,334,903,929 | 1,322,786,521 | −2.16% |
| 花とグラフ | PDF 作成全体 | 1,514,794,328 | 1,501,448,902 | 1,486,186,866 | −1.89% |
| 格子路 | PDF 作成全体 | 1,850,014,513 | 1,844,875,668 | 1,823,713,935 | −1.42% |

カーソルは[専用の計測器](../2026-12-27-small-allocations/cursor.rs)で 64 バイトの要求のうち
glibc のバックトレースの先頭 10 フレームに `rowan::cursor::NodeData::new` があるものを数えた。
残りの行は `math_pdf --timings --flow` の Callgrind の命令数（Ir）。子の費用を含み、行同士は加算できない。
旧版の花とグラフの `Graph::propagate` では、内部番号をランダム化ハッシュ表に挿入する処理が
18,118 回、6,414,708 命令あった。2 段目では訪問印と作業スタックを一緒に変えたので、個別の寄与は分離していない。

## コンパイルと差分編集の時間

[比較器](../2026-12-27-rowan-comparison/compare.py)で旧版と最終版を交互に実行した。
[コンパイル](../2026-12-27-manuscript-compile/compile.rs)は標準環境を開いた後の `compile_with_math_literals` を測る。
HTML の実行、結果照合、PDF 出力は時間に含めない。
[編集](../2026-12-27-rowan-comparison/edit.rs)では 1,024 関数の入力（20,401 バイト）を毎回新しいセッションで検査した。
初回検査の後、`f512` の直前に `our extra y = false` と改行を挿入する。再解析は 59 バイト、再利用は 1,024 件、解いた関数は 1 件。

[全標本](times.jsonl)の各版 12 回の中央値（最小–最大）、単位は ms。変化率は丸める前の中央値同士の比較。
右端は同じ組の差（最終版から旧版を引いた値）の中央値と、最終版が速かった組数。
既定では `MIMALLOC_ALLOW_THP` を未設定にし、無効では 0 とした。OS はいずれも `madvise`。

| mimalloc の THP | 処理 | 旧版 | 最終版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 花とグラフ | 193.328 (162.611–251.419) | 188.504 (166.174–355.358) | −2.50% | −3.126 | 6/12 |
| 既定 | 格子路 | 229.071 (188.767–426.038) | 208.173 (176.203–284.033) | −9.12% | −23.597 | 8/12 |
| 既定 | 初回検査 | 10.101 (9.317–11.010) | 9.986 (9.194–10.856) | −1.13% | −0.157 | 8/12 |
| 既定 | 編集 | 0.463 (0.328–0.591) | 0.437 (0.331–0.535) | −5.50% | −0.008 | 6/12 |
| 無効 | 花とグラフ | 188.506 (178.068–214.410) | 183.716 (171.797–203.599) | −2.54% | −9.459 | 9/12 |
| 無効 | 格子路 | 200.592 (184.288–242.585) | 204.626 (188.911–233.753) | +2.01% | +4.007 | 4/12 |
| 無効 | 初回検査 | 10.585 (9.829–11.531) | 10.769 (10.235–11.347) | +1.74% | +0.048 | 6/12 |
| 無効 | 編集 | 0.511 (0.436–0.600) | 0.517 (0.460–0.687) | +1.19% | +0.003 | 5/12 |

既定の格子路では system CPU 時間の中央値が 45.141 ms から 25.951 ms に下がった。
経過時間の短縮率は最初の 6 組で 14.86%、順を逆にした追加の 6 組で 0.60% だった。
THP 無効の格子路は両回とも中央値が増えた（3.87%、1.73%）。花とグラフでも既定の最終版で最大 355 ms を要した。
この環境では一律の時間短縮は確認できない。

## メモリ

[測定値](memory.jsonl)は既定設定で原稿ごとに各版 3 プロセス、中央値（最小–最大）。
Rust のアロケータで成功した確保と再確保を合計した。累計は再確保後の要求量を含む。
最大 RSS は GNU time による準備と検査を含むプロセス全体の値。

| 原稿 | 対象 | 旧版 | 最終版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 要求回数 | 1,297,975 (1,297,875–1,298,045) | 1,250,468 (1,250,416–1,250,540) | −3.66% |
| 格子路 | 要求回数 | 1,433,226 (1,433,156–1,433,314) | 1,388,678 (1,388,521–1,388,792) | −3.11% |
| 花とグラフ | 累計バイト | 247,715,397 (247,708,625–247,720,395) | 244,988,094 (244,982,526–244,992,380) | −1.10% |
| 格子路 | 累計バイト | 295,075,894 (295,073,539–295,079,548) | 292,516,645 (292,514,935–292,517,283) | −0.87% |
| 花とグラフ | 最大 RSS (KiB) | 83,872 (83,872–90,484) | 87,404 (87,108–93,732) | +4.21% |
| 格子路 | 最大 RSS (KiB) | 97,904 (97,836–104,588) | 105,184 (101,664–111,636) | +7.44% |

最大 RSS は両原稿の 3 組すべてで増えた。一方、コンパイル中の生存量のピーク増分は
花とグラフで 51,372,197 → 51,290,917 バイト、格子路で 64,869,807 → 64,786,863 バイト。
終了時の生存量の増分は両版で同じだった。最大 RSS が増えた原因は未特定。
差分編集は各版 1 回で要求回数が 2,759 → 2,740、ピーク増分はともに 379,172 バイト。

## 照合と回帰検査

- 3 版で 143 入力の構文木のイベント 341,934 件、診断 87 件、回復 64 件を含む 13,134,431 バイトが一致した。
  型、実行結果、エラー位置を含む 8 ケースの記録、両原稿のコンパイル結果と HTML と PDF、編集の記録もバイト単位で一致した。
  時間測定時も毎回、結果を計測区間の外で旧版と照合した。
- 連続編集の受理 192 件と棄却 192 件で全体の再検査と比較し、失敗時の復元も検査した。
  `tools/census/yumark_graphics.py` で図形、ラベル、更新と回復を検査した。
- 最終版の `yu-core` は下記で 2,217 件成功、失敗 0、無視 15。
  関数を渡し替えたときの結果と出力順、同じポートが入出力を兼ねるときの訪問順を回帰テストに加えた。
  `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --offline --workspace --locked` も成功した。
  ワークスペース全体のテストと Lean のビルドは実施していない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
check_script() {
  cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast "$@" --test-threads=2
}
check_script --lib -- script::rows:: script::effects:: script::bindings:: \
  script::word_tests:: script::tree_tests:: identifier_readers_preserve_names
check_script --test script_rows --
check_script --test script_apply --test script_blocks --test script_bind --test script_handler_state \
  --test script_operation_callbacks --test script_resumed_hygiene --test script_escape --test script_order \
  --test script_nested_columns --test script_aliases --test script_errors --test junction \
  --test callbacks --test script_shape_diagnostics --test script_partial_annotations --test script_patterns \
  --test script_pairs --test script_ranked_fields --test script_reference_annotations --test script_stored_arrows \
  --test script_lists --test script_list_ports --test script_list_view --test script_poly \
  --test script_weak --test script_casts --test script_choice --test script_handlers \
  --test script_families --test script_modules --test yumark_chapters --test typeset \
  --test script_incremental --
```

## 再現手順

記録のコミットのルートで Bash、GNU time、Rust、Python 3、TeX Live、Valgrind と binutils を用いる。
実測機は Core i7-12700、WSL2（Linux 6.18.58.1 x86_64）、Rust 1.100.1、Python 3.14.4、
Valgrind 3.26.0。全版とも release、mimalloc、Rowan 0.15.17。
実測では旧版のコンパイル済み依存を複製して `yu-core` を消し、各版で再ビルドした。以下は空のビルド先を使う。
[前回のリンク手順](../2026-12-27-rowan-comparison/link.sh)の試作版への切り替えを外して使う。

```bash
set -eu -o pipefail
ulimit -s 65536
n=notes/verification/2026-12-27-rowan-comparison
a=notes/verification/2026-12-27-small-allocations
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
for version in before syntax after; do
  case $version in
    before) rev=715921cd47 ;;
    syntax) rev=b0ca3367fd ;;
    after) rev=a2346e3fd0 ;;
  esac
  git worktree add --detach "$w/$version" "$rev"
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" cargo build -j 5 \
    --release --locked -p yu-core --features syntax,pdf --example math_pdf)
  bash "$w/link.sh" "$w" "$version"
  "$w/positions-$version"
  for test in cst inspect series; do
    "$w/$test-$version" > "$w/$version.$test"
    cmp "$w/before.$test" "$w/$version.$test"
  done
  echo "$version" | "$w/edit-$version" "$w/edit-$version.report" > /dev/null
  cmp "$w/edit-before.report" "$w/edit-$version.report"
  dir="$w/target-$version/release/build"
  dep=()
  for d in "$dir"/*/*/out; do dep+=(-L "dependency=$d"); done
  for name in yu_core mimalloc libc; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    dep+=(--extern "$name=$file")
  done
  cursor="$w/cursors-$version"
  rustc --edition 2024 -C opt-level=3 --cfg cursors -C relocation-model=static \
    -C link-arg=-no-pie "$a/sizes.rs" "${dep[@]}" -o "$cursor"
  read -r start size < <(nm -SC "$cursor" | awk '/<rowan::cursor::NodeData>::new$/{print $1,$2}')
  for task in graphics paths; do
    src="examples/yumark_$task/main.yu"
    dest="$w/$task-$version"
    exe="$w/target-$version/release/examples/math_pdf"
    "$exe" --flow "$src" "$dest.pdf"
    "$exe" --html "$src" "$dest.html"
    echo "$version" | "$w/compile-$version" "$src" "$dest.report" > /dev/null
    for ext in pdf html report; do cmp "$w/$task-before.$ext" "$dest.$ext"; done
    time timeout 45 taskset -c 12 "$cursor" "$src" "$start" "$size" > "$dest.cursor"
    time timeout 90 taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$dest.cg" \
      "$exe" --timings --flow "$src" "$dest.cg.pdf"
    cmp "$w/$task-before.pdf" "$dest.cg.pdf"
    callgrind_annotate --inclusive=yes --auto=no "$dest.cg" > "$dest.cg-text"
  done
done
python3 -B tools/census/yumark_graphics.py "$w/target-after/release/examples/math_pdf"
for mode in memory default off; do
  time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "$mode" > "$w/$mode.jsonl"
done
```

各計測器の起動前に論理 CPU 8 と 9 の負荷が各 15% 以下、全体で 5.2 コア未満の状態が 4 秒続くのを待った
（CPU 8 でのメモリと時間の比較のみ）。時間測定は入力ごとに 2 プロセスを保持し、予熱 1 組と本測定 3 組で交互に版を先にした。
次に再起動して入力順と先に測る版を逆にした。初回は THP の設定で格子路の増減が逆転し、最大 RSS も増えたため、
次のように同じ計測器でメモリを 2 組追加し、時間測定を逆順で 1 回追加した。`trial` は測定回、`sample` 0 は予熱。

```bash
sed 's/for reverse in (False, True):/for reverse in (True, False):/' "$n/compare.py" > "$w/reverse.py"
cat > "$w/rss.py" <<'PY'
from reverse import memory, TemporaryDirectory, Path
import os, sys
os.environ.pop("MIMALLOC_ALLOW_THP", None)
with TemporaryDirectory() as tmp:
    for versions in (("after", "before"), ("before", "after")):
        for task in ("paths", "graphics"):
            for version in versions:
                memory(Path(sys.argv[1]), Path(tmp), task, version)
PY
time timeout 160 taskset -c 8 python3 -B "$w/rss.py" "$w" > "$w/rss-again.jsonl"
for mode in off default; do
  time timeout 160 taskset -c 8 python3 -B "$w/reverse.py" "$w" "$mode" > "$w/$mode-again.jsonl"
done
```

計測は承認された拡張枠のうち今回の上限 110 起動・600 秒に対し 94 起動・計 120.096 秒。
内訳はカーソル計数 6、Callgrind 6、Python 6、時間測定用 48、メモリ測定用 14 と GNU time 14。
ビルド、検査、負荷の低下待ちと集計は除外した。
