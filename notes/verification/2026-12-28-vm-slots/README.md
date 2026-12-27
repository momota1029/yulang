# 継続と関数呼び出しで複製するレジスタの削減

2026-12-28。PDF 出力で `Slot::clone` を直接数えると、格子路で 1,009,682 回、花とグラフで
168,332 回減った。格子路では継続の局所レジスタの全体保存が 52 回から 0 回になった。

| 指標 | 格子路（旧版 → 最終版） | 花とグラフ（旧版 → 最終版） |
| --- | ---: | ---: |
| `Slot::clone` の実行回数 | 1,052,984 → 43,302（−95.89%） | 210,948 → 42,616（−79.80%） |
| 局所レジスタを配列にした版の数 | 52 → 0 | 68 → 7 |
| その幅の合計 | 502,580 → 0 | 156,612 → 7,203 |
| `Runtime::execute` の命令数 | 125,612,180 → 19,935,109（−84.13%） | 35,352,376 → 17,792,913（−49.67%） |
| `Program::run_session` の命令数 | 320,988,260 → 215,860,864（−32.75%） | 146,342,744 → 131,610,799（−10.07%） |
| PDF 作成プロセス全体の命令数 | 1,719,370,192 → 1,617,440,299（−5.93%） | 1,387,134,080 → 1,374,734,766（−0.89%） |

## コンパイル済み原稿の実行時間

表は 6 組の中央値と範囲（最小–最大）、短縮率は中央値同士の比較。
同時に動いていた別のビルドの負荷が変化した。中間版と最終版の比較では旧版の曲線実行も
16.555 ms から 25.335 ms に変動したため、各回で同じ条件の旧版と比較する。
曲線単独の時間差は振れが大きく、安定した短縮率の判断は保留する。

| 処理 | 旧版 (ms) | 最終版 (ms) | 短縮率 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| 格子路、PDF 向け | 35.613（33.072–38.250） | 25.487（22.575–25.929） | 28.43% | 6/6 |
| 花とグラフ、PDF 向け | 15.146（13.157–16.314） | 12.366（11.020–17.342） | 18.36% | 5/6 |
| 格子路、HTML 向け | 8.150（6.756–9.865） | 6.640（6.334–10.522） | 18.53% | 5/6 |
| 花とグラフ、HTML 向け | 13.468（12.536–15.912） | 11.403（10.887–15.978） | 15.33% | 5/6 |
| 2,048 区間のリサージュ曲線と円弧 | 25.335（20.618–27.346） | 21.849（18.931–23.866） | 13.76% | 4/6 |

## 実行中のメモリ要求量

単位はバイト。累計は再確保時の新しい要求を含む。ピークは実行開始時から増えた生存バイト数の最大値。
プロセスの最大 RSS は測っていない。回数は再確保を除く確保の成功回数。

| 処理 | 累計（旧版 → 最終版） | ピーク（旧版 → 最終版） | 回数（旧版 → 最終版） |
| --- | ---: | ---: | ---: |
| 格子路、PDF 向け | 45,457,630 → 17,418,406 | 10,376,384 → 9,835,168 | 92,902 → 93,175 |
| 花とグラフ、PDF 向け | 26,317,584 → 19,404,872 | 12,967,911 → 8,856,911 | 89,755 → 89,796 |
| 格子路、HTML 向け | 7,853,851 → 7,863,691 | 6,119,576 → 6,119,576 | 23,662 → 23,662 |
| 花とグラフ、HTML 向け | 19,968,176 → 13,055,064 | 9,325,975 → 5,211,359 | 48,123 → 48,164 |
| 曲線と円弧 | 14,677,891 → 14,622,979 | 5,089,184 → 5,155,960 | 108,187 → 108,187 |

格子路の PDF 向けの累計は 61.68% 減ったが、確保回数は 273 回増えた。
HTML 向けでは格子路の累計が 9,840 バイト増えた。曲線単独のピークは 66,776 バイト増えた。

## 何を保存するか

[継続の局所レジスタ](../../../crates/yu-core/src/recursive/branch/vm/handlers/locals.rs)で、
捕捉してから最初に書き換えたときの元の値を、レジスタ番号をキーにして残す。
旧版の格子路では、9,665 個の範囲を捕捉した直後に、それと交わらない別の範囲を使う。
元の範囲には変更がなくても、52 回とも 9,665 個を保存してから同じ個数を復元した。
花とグラフでは同じ範囲への捕捉が続いた。旧版が保存した 68 個の配列からの復元は 0 回だった。
この内訳は開発用ビルドで捕捉直前の範囲、保存時の変更数、復元時の保存状態を出力して調べた。

- 違う範囲を使うとき、以前の範囲を一つまで保留できる。書込み時の最初の範囲判定には
  両方を含む区間を使う。どちらかに入り得るときだけ、実際にどの範囲に入るか調べる。
  保留中の範囲に書き込む前にその内容を確定するため、後から作った変更表の復元は保留中の値を壊さない。
  単一の書込みと一括転送の両方が対象になる。
- 同じ範囲を再び捕捉すると、直前までの変更表を残して、空の変更表を使い始める。
  新しい継続を捨てたときは、その変更表に古い変更表を重ねる。同じ番号があれば、古い値を優先する。
  その場所が両方の区間で変更されていても、最初の捕捉時の値が残る。
- 保留を含めて同時に扱う範囲は二つまで。各範囲の履歴は使用中の一つを含めて最大 32 個とし、
  古い継続だけを捨て続けても履歴が伸び続けないようにした。変更表の容量に 4 を加えた値が
  幅以上のときも、同じ範囲の履歴を増やす代わりに配列へ移す。どちらも実装上の上限と目安である。
- 順序が逆の復元、保留中の選択肢がある復元、サーバーの分岐では、必要な保存内容を先に確定する。
  現在の値から新しい順に変更を戻し、まだ所有者がいる版を保存する。変更が挟まらなければ配列を共有できる。
  遅延コールバック用に二つの範囲が必要な場合は従来どおり両方を最初に保存する。

幅を n、各区間で変更した位置の種類数を k とすると、通常の単一書込みは期待 O(1)、
最新の版の復元は O(k)。書込みごとに履歴をたどる処理はない。期限切れの版を取り除くときに
変更表を合成する費用が加わる。履歴をまとめて配列にする場合は最大 32 版分の O(n) の仕事が
一度に発生し得る。実行中に保存している値の寿命や、処理が一度に集中する点は旧版と異なる。

### 核とテスト

[DeferredRegisters.lean](../../../lean/Yulang/DeferredRegisters.lean) の `rewind_valid` は、
同じ範囲で、元の状態から中間状態までと中間状態から現在までの二つの変更表がそれぞれ
`Valid` を満たすとき、古い値を優先した合成も `Valid` を満たすことを示す。
`rewind_replay` は、合成した表の復元が、新しい表、古い表の順に復元した結果と一致することを示す。
二つとも監査で報告された公理は `propext` と `Quot.sound`。
別の範囲を保留中の書込みには既存の `parked_valid` を参照。
Rust のハッシュ表や所有権、全命令が書込みを記録することの形式証明は含まない。

[回帰テスト](../../../crates/yu-core/src/recursive/branch/vm/handlers/locals/tests.rs)では
離れた範囲の左右を交換し、部分的に重なる範囲や同じ範囲も含めて単一書込みと一括転送を比較した。
また四つの継続の空でない全 15 通りの残し方、再開順序の変更、履歴上限を二度超える捕捉、
選択肢の巻き戻し、二つの履歴を持った状態からの分岐を調べた。

### 関数呼び出しの保存と復元

中間版までの[曲線](../2026-12-27-render/polyline.yu)は、予熱を除く 6 組で全て遅くなった。
中央値は 16.555 → 16.955 ms（+2.42%）。実行順を入れ替えた後半 3 組も含む。
Callgrind の `Program::run_session` は 219,066,137 → 219,378,231 命令で、時間差の原因を一意には特定できない。
どちらの版でも `Body::restore` が 3,073 回あり、そこから `Slot::clone` が 39,949 回呼ばれていた。

最終版では[呼び出し時](../../../crates/yu-core/src/recursive/branch/vm/handlers/call.rs)に
選択肢と継続の書込み記録を先に作り、初期値を入れるときに元の値を呼び出し元の保存配列に移す。
検査済みの呼び出しの専有範囲は連続した一つの区間に限られる。引数がその区間内にあれば、保存した値を読む。
[復帰時](../../../crates/yu-core/src/recursive/branch/vm/handlers.rs)は計算結果を先に読み、
`Rc::get_mut` が成功したときだけ、レジスタと保存配列の内容を交換する。
ほかの継続が参照する保存配列には従来の復元を使う。どちらも範囲幅に比例する。
[ScriptCall.enter と replay](../../../lean/Fresh/ScriptCall.lean) に対応する値の扱いは同じで、
Rust の所有権移動や参照数をこれらの補題が扱うわけではない。
[専用のテスト](../../../crates/yu-core/src/recursive/branch/vm/handlers/call/tests.rs)で
共有中と最後の所有者の復帰、両側での選択肢の巻き戻しを検査した。
最終版の曲線の実行命令数は 211,896,719（旧版比 −3.27%）だった。

## 測定対象と読み方

比較の基準は `672a0f8821`（before）。`cd96a27b55`（after）は継続の保存まで、
`4aee058036`（final）は関数呼び出しの移動も含む。
[格子路](../../../examples/yumark_paths/main.yu)は 3,890 バイトの数式・定理を含む原稿、
[花とグラフ](../../../examples/yumark_graphics/main.yu)は 3,240 バイトの図を含む原稿。
[前回](../2026-12-28-product-inputs/)から組版用コードなどが変わったため、旧版から測り直した。

- [複製数と命令数](profile.jsonl)の `slot_clones` は `math_pdf --flow` の開発用ビルドで
  `Slot::clone` 本体にカウンターを入れ、各原稿を 1 回ずつ処理した結果。
  `windows` と `window_slots` は、変更表を確定して保存した版の数とその幅の合計。
  変更のない版が配列を共有することがあるため、幅の合計から複製数は求めていない。
- [Callgrind の集計](profile.py)は計数処理を含まない release 版を論理 CPU 12 で各 1 回実行した。
  Ir は呼び出し先を含む命令数。各行に重複がある。`callgrind_clones` は独立した関数呼び出しとして
  見える分で、`rc` と `restore` はそのうち `Rc<[Slot]>` の構築と `Locals::restore` からの分。
  新版ではインライン化のされ方も変わった。これらが 0 の場合も実際の複製がないとは限らない。
- [実行用プログラム](run.rs)は、コンパイルを済ませてから `run_with_print_options` を呼ぶ。
  PDF 向けは Latin Modern Math の計測表を渡す。文字列の再計測や追加の書体がない 2 本文書体の構成。
  HTML 向けは `--html` を渡す。実行時間は出力命令列を作るところまで。フォントの準備、コンパイル、
  後段の組版、PDF 圧縮やファイル書出しを含まない。PDF 作成全体の実時間の比較はしていない。
- [対比較](bench.py)は論理 CPU 8 に固定し、新旧の実行順を交互にした。
  [中間版との比較](after.jsonl)と[最終版との比較](final.jsonl)で、それぞれ旧版も実行した。
  各組の試行 0 が予熱、その後 3 組を計時した。単位は ns。曲線単独と最終版の全原稿は順序を反転してさらに予熱 1 組と
  本測定 3 組を追加し、計 6 組を集計した。要求量の比較は計時用とは別ビルドで各 1 回。
  毎回の命令列を計時外でバイト比較した。全 3 版で PDF、HTML が一致し、計数版と Callgrind の PDF も一致した。
- ユーザーの了承を得た拡張範囲内で、上限を 100 起動、計測 600 秒とした。
  判定したい点は全体コピーを避けた効果が履歴管理の費用を上回るか、関数呼び出し時の移動で
  曲線の遅れを改善できるか。HTML のみでは格子路の数式経路を代表できないため、PDF 向けの実行も調べた。
  予備調査 8、直接計数 6、Callgrind 9、対比較の子プロセス 52、親 7 で計 82 起動。合計 186.33 秒。
  出力のみの確認 12 起動を含めて 94 起動。ビルド・テスト・出力照合だけの起動は計測時間から除いた。

## 検証した範囲

最終版では次のコマンドを実行した。Cargo の dev、test プロファイルのデバッグ情報は無効にし、
テストは同時 2 件に制限した。呼び出しの単体テスト 2 件、そのほかの `recursive::branch` 179 件、
結合テスト 13 組 219 件が成功した。全 workspace のテスト、Lean の全ターゲットと監査全体は未実行。
workspace の `tex_symbols::letter`、例のビルドには未使用のコードに関する既存の警告がある。

```bash
set -eu -o pipefail
ulimit -s 65536
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=2 YULANG_CACHE=off
flags=(--locked --offline -j 2 -p yu-core --features syntax,pdf)
cargo test "${flags[@]}" --lib recursive::branch::vm::handlers::call:: -- --test-threads=2
cargo test "${flags[@]}" --lib recursive::branch:: -- --test-threads=2 --skip recursive::branch::vm::handlers::call::
groups=(script_choice script_handlers script_handler_state script_escape script_fair script_msplit
        script_queue script_resumed_hygiene script_operation_callbacks script_tail effect recursive recursive_case)
spec=()
for group in "${groups[@]}"; do spec+=(--test "$group"); done
cargo test "${flags[@]}" "${spec[@]}" -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --offline --workspace
cargo check --locked --offline --no-default-features -p yu-core
(
    cd lean
    LEAN_NUM_THREADS=3 lake build --wfail Yulang.DeferredRegisters
    { echo 'import Yulang.DeferredRegisters'; grep '^#print axioms Yulang.DeferredRegisters' Audit.lean; } |
        lake env lean --trust=0 --stdin
)
```

## 再現手順

対象はこの記録を含むコミット。計測は WSL2、Core i7-12700、Linux x86_64、Rust 1.100.1、
Python 3.14.4、Valgrind 3.26.0、mimalloc。Bash、GNU time、TeX Live を使う。
[リンク手順](link.sh)は既存の[要求量カウンター](../2026-12-27-inference-storage/count.rs)を取り出す。
実測時は旧版の release ビルド先を複製し、`cargo clean --release -p yu-core` を挟んで新版を作った。
実測した初回の HTML 向けと曲線の 3 組では、フォント用の分岐を加える前の計測プログラムを使用した。
下では各版を空のビルド先から作る。実行用のルートは旧版に固定する。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-vm-slots)
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for font in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$font")" "$w/fonts/$font"
done
cp "$d/run.rs" "$w/run.rs"
git worktree add --detach "$w/before" 672a0f8821
git worktree add --detach "$w/after" cd96a27b55
git worktree add --detach "$w/final" 4aee058036
cd "$w/before"
ln -s "$PWD/crates/yu-core/examples/math_pdf/measure.rs" "$w/measure.rs"
ln -s "$PWD/crates/yu-core/examples/math_pdf/measure" "$w/measure"
for version in before after final; do
    (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" \
        cargo build --release --locked -j 5 -p yu-core --features syntax,pdf --example math_pdf)
    bash "$d/link.sh" "$w" "$version"
    bash "$d/flow.sh" "$w" "$version"
done
for version in after final; do
    for mode in html flow reverse; do
        /usr/bin/time -f %e timeout 90 taskset -c 8 python3 -B "$d/bench.py" "$w" "$mode" "$version" \
            > "$w/$version-$mode.jsonl"
    done
    cat "$w/$version-"{html,flow,reverse}.jsonl > "$w/$version.jsonl"
    if [[ $version == final ]]; then
        /usr/bin/time -f %e timeout 90 taskset -c 8 python3 -B "$d/bench.py" "$w" balance final >> "$w/final.jsonl"
    fi
done
for version in before after final; do
    dest="$w/polyline-$version"
    echo 0 | /usr/bin/time -f %e timeout 90 taskset -c 12 valgrind --tool=callgrind \
        --callgrind-out-file="$dest.cg" "$w/run-$version" \
        notes/verification/2026-12-27-render/polyline.yu "$dest.cg.commands"
    cmp "$w/polyline-run-before.commands" "$dest.cg.commands"
    callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$dest.cg" > "$dest.cg-text"
    grep 'branch::Program>::run_session::<' "$dest.cg-text"
done
```

[計数用の処理](instrument.py)は、測定専用の別ツリーに追加する。
`syntax,pdf` を有効にして、元の derive と同じく各バリアントの中身を一度ずつ複製する。
カウンターは原稿ごとに新規プロセスで 0 から始める。

```bash
for version in before after final; do
    tree="$w/counter-$version"
    git worktree add --detach "$tree" "$(git -C "$w/$version" rev-parse HEAD)"
    (
        cd "$tree"
        python3 -B "$d/instrument.py"
        git diff --binary > "$w/$version.patch"
        CARGO_TARGET_DIR="$w/debug-$version" CARGO_PROFILE_DEV_DEBUG=0 \
            cargo build --locked -j 2 -p yu-core --features syntax,pdf --example math_pdf
        for task in paths graphics; do
            dest="$w/counter-$task-$version"
            /usr/bin/time -f %e -o "$dest.time" timeout 60 "$w/debug-$version/debug/examples/math_pdf" \
                --flow "examples/yumark_$task/main.yu" "$dest.pdf" 2> "$dest.txt"
            cmp "$w/$task-before.pdf" "$dest.pdf"
        done
        git apply -R "$w/$version.patch"
    )
    git worktree remove "$tree"
done
python3 -B "$d/profile.py" "$w" before after final > "$w/profile.jsonl"
cd "$d"
git worktree remove "$w/before"
git worktree remove "$w/after"
git worktree remove "$w/final"
```
