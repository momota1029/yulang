# band のルートから始める import

Status: Draft, 2026-12-24。対象は [§2.6](../../spec/02-declarations.md) の
`use band::inner::value`。固定版 Y2 の
`spec/2026-06-26-local-realm-band.md` の Entry Band Identity と Path Routes に対応する。

`use` の直後の修飾は構文木では `UseTree` に属する。`UsePath` だけを調べると、
`use inner::value` と `use band::inner::value` が同じ要求に見えてしまう。
前者の探索は現在のモジュールから、後者の探索はその band のルートから始める。
ファイルの `mod` とインラインの `mod` は band を変えない。
途中の名前が見つからなくても近くの同名のモジュールに切り替えない。
どちらの要求でも、選ばれた宣言の可視性、初期化の位置、再公開先は通常の規則で検査する。

[BandImports](../../lean/Yulang/BandImports.lean) は各モジュールのルートと
モジュールパスの探索関数を受け取る。`sameBand` は同じルートを持つ二つの場所からの
`band::` が一致すること、`missing` はパスがない場合の失敗、
`selected` は探索に成功したときに同一 band の公開表にある宣言を選ぶことを扱う。
ファイル発見、同一 band の判定、可視性の表を Rust が構築する過程は仮定に含まれる。
