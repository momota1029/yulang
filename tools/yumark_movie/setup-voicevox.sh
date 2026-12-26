#!/usr/bin/env bash
# Optional Linux x86_64 CPU environment for Yumark movie export.
set -eu
if [[ $# != 1 || -z $1 ]]; then
  echo "usage: $0 INSTALL_DIR" >&2
  exit 2
fi
test "$(uname -s)-$(uname -m)" = Linux-x86_64 || { echo "This installer is for Linux x86_64"; exit 1; }
for cmd in pdftoppm pdfinfo ffmpeg curl python3 sha256sum tar; do
  command -v "$cmd" >/dev/null || { echo "Missing $cmd"; exit 1; }
done
python3 -c 'import sys; sys.exit("Python 3.10+ required" if sys.version_info < (3, 10) else 0)'
mkdir -p -- "$1"
cd -- "$1"
python3 -m venv --without-pip .runtime
python3 -m pip --python .runtime/bin/python install --disable-pip-version-check \
  "https://github.com/VOICEVOX/voicevox_core/releases/download/0.17.2/voicevox_core-0.17.2-cp310-abi3-manylinux_2_34_x86_64.whl#sha256=5b0572eee618879a5f9783415e164e27fa7ba76754b6dd008c247644c9b4cb12" \
  'numpy>=2,<3' 'pillow>=11,<14' 'cairocffi==1.7.1'
.runtime/bin/python -c 'import cairocffi,voicevox_core,numpy,PIL'
mkdir -p .voicevox/models/vvms .voicevox/dict .voicevox/onnxruntime
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
grab() {
  curl --proto '=https' --proto-redir '=https' -fsSL --retry 2 --max-time 180 "$1" -o "$scratch/$2"
  printf '%s  %s\n' "$3" "$scratch/$2" | sha256sum -c -
}
if [ ! -f .voicevox/onnxruntime/lib/libvoicevox_onnxruntime.so.1.23.2 ]; then
  grab https://github.com/VOICEVOX/onnxruntime-builder/releases/download/voicevox_onnxruntime-1.23.2/voicevox_onnxruntime-linux-x64-1.23.2.tgz onnx.tgz 0860cfbd5a80201b1bf95cae13ca2db8dc01f32f5674cc8193146047a9212fdb
  tar -xzf "$scratch/onnx.tgz" --strip-components=1 -C .voicevox/onnxruntime
fi
if [ ! -f .voicevox/dict/open_jtalk_dic_utf_8-1.11/sys.dic ]; then
  grab https://github.com/r9y9/open_jtalk/releases/download/v1.11.1/open_jtalk_dic_utf_8-1.11.tar.gz dictionary.tgz fe6ba0e43542cef98339abdffd903e062008ea170b04e7e2a35da805902f382a
  tar -xzf "$scratch/dictionary.tgz" -C .voicevox/dict
fi
if [ ! -f .voicevox/models/vvms/0.vvm ]; then
  grab https://github.com/VOICEVOX/voicevox_vvm/releases/download/0.17.1/0.vvm 0.vvm ecd35374d4182cd883cba5040376f7f888cc6ba248b1c2f4cea07cdb34bb1318
  mv "$scratch/0.vvm" .voicevox/models/vvms/0.vvm
fi
grab https://raw.githubusercontent.com/VOICEVOX/voicevox_vvm/0.17.1/README.md README.md 5f22fc4a915a3fa07eff3422bfc36ee4ecdd7cdc8aa34b4970c4b9cf8c109354
mv "$scratch/README.md" .voicevox/models/README.md
printf 'Python: %s\nVOICEVOX: %s\n' "$PWD/.runtime/bin/python" "$PWD/.voicevox"
