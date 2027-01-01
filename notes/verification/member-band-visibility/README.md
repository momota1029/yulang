# 暗黙に選ぶ role と member の可視性

`our role secret` の `pub` な member `readout` は、role 自体を見られない別の
band からは選べない。`x.readout` と書いた場所で、見えない role を除いてから
残りの候補を調べる。別の可視 role に `readout` が一つあればそれを使い、role が
候補にならなければ同名の record の field も使える。これに対し、同じ式を書いた
公開関数を定義元の band から提供している場合、その関数の呼び出しは定義元で選んだ
member を使う。[宣言の可視性](../../../spec/02-declarations.md)と
[method の解決](../../../spec/06-roles.md)を参照。

```sh
python3 notes/verification/member-band-visibility/check.py /path/to/yuami
python3 notes/verification/member-band-visibility/role-selection.py /path/to/yuami
node notes/verification/member-band-visibility/check-playground.mjs "$PWD"
```

最初の検査は `with:`、role member、標準の `fold` などの band 境界を扱う。
次の検査は二つのファイルを異なる band に置き、非公開 role がある場合と
宣言自体がない場合について、CLI の `check` と `run` の結果を比較する。
拒否時は出力された診断全文（位置があればそれも含む）、成功時は標準出力を比べ、
公開関数・公開 role・キャッシュを
使う編集も確かめる。最後の検査にはその checkout の Playground Wasm が必要である。
単一ソースを使うため、こちらでは同じ band の子 module から暗黙に使う場合と
編集後の再検査を扱う。異なる band を同じソースに見立ててはいない。

release CLI の比較では 156 個の check/run の対照をすべて満たす。
