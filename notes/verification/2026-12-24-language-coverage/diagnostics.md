# コンパイラが受理できない式の案内

2026-12-24。構文の分類と UTF-8 のバイト範囲を維持し、コンパイルが失敗したときに
CLI・エディター・Playground で同じ案内を作る。計算や辞書選択の規則、Lean の
評価関係には変更がない。構文の分類だけから理由を断定できない場合は確認箇所を示す。

```yulang
struct point {x:int,y:int}
my p = point {x:1,y:2}
say p
```

この例は `54..55: Unsupported(FieldTail)`。呼び出した引数 `p` に印を付け、
`point` に `Display` の実装が見つからないことを示す。未使用の関数に
`pub f (x:point) = x.show` と書いても、既知の受け手に対する同じ検査で
`.show` に印を付ける。次を構造体宣言の直後に加えると `1` が出る。

```yulang
impl Display point:
    pub p.show = "%{p.x}"
```

## 再検査

- `cargo test --locked -p yu-core --features syntax --test cli_input --test editor --test editor_members`
  で 36 件成功。呼び出しと未使用の関数の検査、修正した入力、文字列への案内の区別を含む。
- `cargo test --locked -p yu-playground --lib` で 12 件成功。失敗した実行結果に
  `error.hint` があり、修正後の実行に前の案内が残らないことを確認する。
- `web/playground` の `npm run build` と `npm test` が Wasm の編集による再検査と
  初めからの検査の一致、日本語と絵文字に続くバイト範囲、ブラウザーでの表示を検査する。
