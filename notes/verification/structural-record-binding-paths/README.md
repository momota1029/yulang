# 構造タグのレコードパターンで同じ名前を二度束縛しない

```yulang
my a = (:s {a:1,b:2})
my b = case a:
    :s {a:x,..x} -> 1
    _ -> 0
say b
```

この例は `1` を表示するプログラムではない。フィールド `a` の値と入力レコード全体を同じ名前 `x` に束縛しており、[§3b.1、§3b.3](../../../spec/03b-patterns.md) により二つ目の `x` が静的エラーになる。入力タグが `:s` でなくても、同じ腕は不正である。`{a:x,..all}` ならば `x` は `1`、`all` は `{a:1,b:2}` の全体であり、`all.a` も読める。

通常の `case` の名前検査では、タグの内容にあるレコードの `..` の直後も一つのパターンとして調べ、その束縛を他のフィールドと同じ経路に含める。`.._` は名前を加えない。別々の腕や `|` の別々の選択肢で同じ名前を使うことは重複ではない。

標準の CLI とビルド済みの Playground を、同じ例と期待値で確認できる。

```sh
python3 notes/verification/structural-record-binding-paths/check.py /path/to/yuami
node notes/verification/structural-record-binding-paths/check-playground.mjs "$PWD"
```

CLI では型検査と実行を別々に試す。旧挙動を比較するには同じスクリプトに `--baseline` と修正前のバイナリを渡す。Playground では初回実行のほか、名前を重複させる編集と元に戻す編集も試す。どちらも日本語を含む原文上でエラーのバイト範囲を確認する。

[既存の Lean 検査](../../../lean/Yulang/PatternBindingChecks.lean)の `check_exact` は形式モデル上の名前検査と `NamesValid` の同値性を、`checked_path_nodup` は受理されたパターンの各経路に重複がないことを述べる。この修正は Rust 側がレコードの展開部分の名前を見落とす問題を扱う。Rust の構文木から Lean への対応定理を新たに証明したものではなく、パターン構文や実行時のレコード展開規則も変更しない。
