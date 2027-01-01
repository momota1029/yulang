# 関数の `where` から見える role

`our role secret` を宣言した band が、その role を内部で使う関数 `inside` を
公開しているとする。[ops.yu に置くソース](../../../crates/yu-core/tests/fixtures/role-premise-library.yu)
では、`int` に対する実装が `7` を返す。別の band の次のプログラムも `7` を出力する。

```yuami
use realm/ops::inside as call
say: call 1
```

一方、次のプログラムでは、新しく書いた `where` が `Unknown("secret")` になる。
`pub` なメンバー `readout` を持っていても、role の名前自体は外の band から見えない。
`get` の本体を `8` に替えても、呼び出しを削っても、同じ前提を同じ位置で拒否する。

```yuami
use realm/ops::marker
our get(x: 'a) =
    where 'a: secret
    x.readout
say: get 1
```

この違いは「関数が定義元で解決した前提」と「呼び出し元が書いた新しい前提」の違いである。
外の band の見えない宣言がたまたま `Display` という名前でも、暗黙に開かれた標準の
`Display` は使える。算術 role では、見えない宣言を除いたときにも競合する可視メソッドが
あれば標準の候補には切り替えない。定義元で明示した前提が外で勝手に標準のものに変わるわけでもない。

## 確かめ方

リポジトリのルートで次を実行する。

```sh
python3 notes/verification/written-role-premises/check.py /path/to/yuami
node notes/verification/written-role-premises/check-playground.mjs "$PWD"
```

CLI 検査は一時ディレクトリに別々のファイルを置き、`check` と `run` の両方で
出力・診断・診断位置を確かめる。依存先だけの `pub → our → pub` の変更はキャッシュを
有効にしても検査する。後者のコマンドには、その checkout からビルドした Playground の
Wasm が必要である。Playground の入力は一つのソースなので、こちらでは同じ band の
子 module からの利用と、未知名への編集・復元を検査する。別 band の検査は CLI が担う。

[設計 §6](../../design/2026-12-15-unified-inference.md#6-健全性の目標と照合) の
`BindingClauses` は、role 番号が解決済みの核を扱う。この検査は関数の明示的な
前提が対象で、role の別名 import、band ごとの同名 role の区別、暗黙のメソッド選択
一般、ソースから Lean の核への対応を示すものではない。
