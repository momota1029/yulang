# 同じライブラリの版を原稿ごとに選ぶ

[paper.yu](project/paper.yu) と [trial.yu](project/trial.yu) は
[shared.yu](project/shared.yu) の公開名を使う。補助ファイルには次の一行がある。

```yulang
pub use local/theme/colors::palette v1.9
```

`theme` の 1.9 系で最新の安定版を選び、`colors.yu` が公開する `palette` を再公開する。
ここでは 1.9.12 が `"blue"`、1.9.13 が `"red"` を返す。
初めに `paper.yu` だけを 1.9.12 に固定し、1.9.13 を追加して結果を比べる。

## 試し方

リポジトリのルートで CLI をビルドする。以下の例ではサブシェルの中だけで
`YULANG_LIB_DIR` を設定し、実行用キャッシュを無効にする。原稿のコピーとライブラリの
登録先は一時ディレクトリに置き、最後に削除する。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
(
set -eu
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R examples/realm-band-cache/. "$work/"
export YULANG_LIB_DIR="$work/lib" YULANG_CACHE=off
yu=${CARGO_TARGET_DIR:-target}/debug/yulang
"$yu" realm install "$work/blue"
"$yu" lock "$work/project/paper.yu"
"$yu" realm install "$work/red"
"$yu" run "$work/project/paper.yu"
"$yu" run "$work/project/trial.yu"
"$yu" run "$work/project/both.yu"
"$yu" lock --update "$work/project/paper.yu"
"$yu" run "$work/project/paper.yu"
cat "$work/project/yulang.lock"
)
```

| 実行した原稿 | 標準出力 | 版の決まり方 |
| --- | --- | --- |
| `paper.yu` | `blue` | 登録が 1.9.12 だけの時点で固定した。 |
| `trial.yu` | `trial red` | 固定していないため、1.9.13 を選ぶ。 |
| [both.yu](project/both.yu) | `blue` と `red` の 2 行 | 別名を付けて両方の版を明示した。 |
| 更新後の `paper.yu` | `red` | `lock --update` が 1.9.13 に更新した。 |

`lock` は型検査だけを行う。実行して正常終了したときに初めて固定するには
`run --lock` を使う。ロックにはプロジェクトからの相対パスをキーとして、
`paper.yu` から補助ファイル経由で参照した版と、配布単位全体のハッシュが残る。
`trial.yu` と `both.yu` の通常実行では、新しい記録は増えない。

登録済みのファイルを変更すると同じ版の照合に失敗する。変更を配布する場合は、
編集元の `realm.toml` で版を上げてから登録する。
版の選択、再公開、固定と更新の規則は [言語仕様 §2.4 と §2.6](../../spec/02-declarations.md) を参照。
