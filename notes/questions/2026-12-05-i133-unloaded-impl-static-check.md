# I-133 の質問: 未読込ファイルの `impl` をどこで静的検査するか

状態: 未決。I-133 では読み込んだ宣言の検査を先に直す。

[spec §6.2 L61](../../spec/06-roles.md#L61) は「足りない method、role にない method は検査で報告される。」と定める。[同 L71](../../spec/06-roles.md#L71) は未読込ファイルの `impl` を method 選択と role の解決から外す。この二箇所からは、entry を検査する時点で未読込ファイルの宣言も静的検査するかまでは決まらない。

entry に `Cool`、`acorn`、`indigo` があり、[監査の `release.yu` に相当するファイル](../design/supervisor-audit-2026-12-05-c649/fixtures/invalid-private-unary.yu)に次があるとする。entry にはこのファイルを読み込む `mod release;` がない。

```yulang
my impl Cool acorn:
    type note = indigo
    our x.warm u = "右の供給 🌙"
```

1. **読み込みまで遅らせる（推奨）**。entry の検査はその読み込み範囲で行う。このファイルを読み込むか、参照先が揃う検査単位で明示的に検査する時点で、不足した `cool` と未宣言の `warm` を報告する。
2. **別途、検査対象として渡した範囲を一括で検査する**。その範囲にこのファイルも含めるなら、entry から読み込まなくても宣言の診断を出す。この場合は検査対象の範囲と、未読込ファイルの role 名・型名がどの環境で解決されるかを決める。

どちらでも、entry の呼び出しでこの `impl` は候補にならない。未読込ファイルの診断をいつ、どの検査単位から出すかを決めたい。
