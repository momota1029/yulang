# 単項 role の追加引数と受け手の索引

2026-12-16。追加引数は `893ccbefa`、索引は `b4bc365ed`。
[統合設計 §6 の追補](../../../design/2026-12-15-unified-inference.md)に
証明の範囲と実装の対応を記した。

## 単項 role

```yulang
role Render 'a:
    our a.write: str -> str
struct tag {prefix:str}
impl tag: Render:
    our t.write s = t.prefix + s
our emit t = t.write
emit (tag {prefix:"ok:"}) "yes"
```

以前は `str -> str` で停止した。現在は
`emit: 'a -> str -> str where 'a: Render`、実行結果は `"ok:yes"`。
[回帰テスト](../../../../crates/yu-core/tests/script_rows/method_arguments.rs)には
追加引数が unit、list の場合、関連行と関連型、未使用の呼び出し、
複数の候補があるときの診断位置も含めた。

[linked_application](../../../../lean/Yulang/MethodArguments.lean) では
受け手だけを渡す段階と次の適用を分けた。追加引数には関数の型も渡せる。
[exact_candidates](../../../../lean/Yulang/ReceiverIndex.lean) は任意の可視実装列で
索引が候補列を保つことを示す。どちらも実装本体の実行結果を仮定しない。
`linked_application` と `exact_selection` が使用する公理は
`propext`、`Classical.choice`、`Quot.sound`。大項目の完了は今回 0 件。
宣言の解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応が残る。

Y2 の `yumark_value_model_poc.yu` にある
`our backend.handle_yumark: (() -> [Yumark] str) -> str` はまだ通らない。
Rust は受け手以外の引数を区別するようになったが、この callback に
許可以外の行が来たときと純粋な戻りの関係は未決。ほかの例で
自由な行変数を使う署名や、型変数と関連型の両方を取る構造体も未対応。

## 照合

[新規 21 件](ordinary.csv)の辞書は受け手だけで選ぶ。引数の整数 1 と受け手の
field 9 を区別し、純粋なときは 1、操作を送るときは 1 を送って応答 17 または
42 を返す。深さ 0、1、2、3、4、8、16 で Lean の実行と release CLI の
公開型全文・結果を比較した。debug CLI では入れ子 3 段の入力が構文解析で停止した。
[既存 66 件](../traversal/agreement.csv)、[構造体出力 42 件](../associated/nominal.csv)、
[受け手 20 件](../receivers/receivers.csv)も再実行し、CSV は各リンク先と一致した。
全 149 件での比較であり、全ソースの対応証明は残る。

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang -j4
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
cli="$PWD/../target/release/yulang"
for opt in --ordinary --nominal ''; do
  lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/QualifiedExecution.lean "$cli" $opt
done
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ClosedReceivers.lean "$cli"
```

監査は Yulang 101,667 宣言、SpecExamples 41 宣言を通過。
Lean CI の 13 本の実行例も通過。Rust 側では次の検査に成功した。
テストは 1,422 件。現行の全サンプルとブラウザ上の Wasm 実行は再計測していない。

```sh
cargo fmt --all --check
cargo xtask check-graph
cargo check --workspace --locked -j4
cargo clippy --locked -p yu-core --no-deps --all-features --all-targets -j4 -- -D warnings
cargo test --locked -p yu-core -p yu-playground --all-features -j4
```

## 受け手別の辞書検索

[計測器](../../../../tools/census/inference_time/receiver_lookup.rs) は n 種の
構造体、同じ role の n 個の実装、宣言と逆順の n 回の呼び出しを生成する。
全結果が降順であることと、出力トレースが空であることを検査する。
従来の一意性検査は成功時に各呼び出しで n 件の候補を確認する。
新しい表の構築は n 件、検索は平均定数時間。曖昧なら診断用に再走査する。

|実装数と呼び出し数|バイト|検査・生成の変更前 ms|変更後 ms|実行の中央値 µs 前 → 後|
|---:|---:|---:|---:|---:|
|128|12,774|5.38 (5.37–5.63)|5.42 (5.31–5.47)|31.7 → 29.7|
|512|51,942|20.89 (20.78–21.24)|20.94 (19.89–21.01)|109.8 → 104.7|
|2,048|211,758|100.99 (100.27–101.09)|87.34 (86.32–91.15)|565.9 → 505.6|

[前](lookup-old.csv)は `893ccbefa`、[後](lookup-new.csv)は `b4bc365ed`。
Linux x86-64、Core i7-12700、CPU 19、Rust 1.100.1、release。
各版 1 プロセス、各サイズで初回を除く 3 回の中央値と範囲。計測プロセスは
計 2 回、約 1.05 秒。小さい 2 サイズの差は測定範囲内。
2,048 件で `inspect_script` は 13.5% 短縮した。一般の Yumark 文書の
計算量や実行時間の改善までは判断できない。

各版を上記の release コマンドでビルドし、以下の `target` にはその版の
ビルド先の絶対パスを設定する。計測器はどちらも後の版から使用する。

```sh
PYTHONPATH=tools/census/inference_time python3 -B - "$target" <<'PY'
import sys
from pathlib import Path
from compile_probe import compile_probe
p = Path(sys.argv[1])
compile_probe(p, 'receiver_lookup.rs', p / 'lookup', ['yu_core'])
PY
timeout 65s taskset -c 19 "$target/lookup"
```

## 原文と固定集合

[Y2 原文](raw.csv)と[実行条件](raw.md)。runtime は 128 件中、型検査 102、
正常実行 91、標準出力一致 72、負例の診断一致 24/28。examples は 34 件中、
型検査と実行 27、標準出力一致 23。前回と成否・公開型・照合判定は同じ。
[固定 610 件](outcomes.csv)の成功は型検査 302、実行 286。ファイルごとの成否も
同一。初回診断の変化は `yumark_value_model_poc.yu` の原文と加工版が
`Unsupported(TypeExpression)` から `Unsupported(ParenthesizedTypeGroup)`、
`spec/06-roles__L56.yu` が `Unsupported(Pattern)` から
`Unsupported(TypeExpression)` の 3 件。いずれも追加引数の型を読む位置が変わった。

308 件の型検査失敗は Unknown 127、InconsistentTypes 57、Unsupported 51、
Syntax 45、Unhandled 5、Arity と BeforeInitialization が各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、
MissingImpl が各 2、Ambiguous と UnsatisfiedDerive が各 1。

[各失敗の理由と発生位置](reasons.csv)は固定集合の失敗 324 件とファイル名で
一対一に照合した。診断が先に止まった場所と、入力から確認できた理由を記した。
後続の問題や全診断の妥当性は未確認。次の切り分けは集計に加えていない。

- `fixture` 54 件は Y2 の置換記号が残った 27 件と加工版。対応する原文は
  Y2 の置換を行うと全 27 件が型検査に成功。実行は正常例 25 件と負例 2 件。
- `old-ref` 18 件は[旧参照の仕様差 9 件](../receivers/README.md)と加工版。
  `negative-match` と `negative-diff` は対応する原文の Y2 負例との一致判定を示す。
  `host` 16 件はホストの機能を許可しない実行で止まった 8 件と加工版。
- `spec` の構文エラーのうち共通の字下げがある 24 件について、
  Python の `textwrap.dedent` をかけた文字列を別に `yulang check --types -`
  に渡した。12 件で構文解析を通過し、うち 3 件が型検査も通過した。
  `spec-indent` に各結果を記載。`spec-name` は抜粋だけで解決できない名前。
- effect 回帰の 3 件で `for i in 0:` の 0 を `[0]` に置き換えて切り分けると
  `sub_return_callback_public_signature` と `sub_return_through_for_callback`
  は型検査に成功。`for_callback_residual_with_println` は後続の sub で止まった。
  [§3c.1](../../../../spec/03c-control.md) の走査には Fold が必要となる。

[固定集合の手順](../../../../tools/census/runs.md)での[交互計測](timing.csv)は
基準版 `301c0cfdf` と共通で型を表示できた 193 件で推論中央値の合計が
65.67 → 73.83 ms、108 件で増加。両言語で測れた 256 件では Y3 が推論
183.50 ms、実行 97.63 ms。保存済み Y2 は build_poly 67,720.80 ms、
実行 14,745.38 ms。測定区間が異なり、ビルドも並行したため参考値とする。
