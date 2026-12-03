#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .deps .lake
sha256sum --quiet -c vendor/SHA256SUMS
sha256sum --quiet -c <<< 'ddec1c4e8612e71373890ba8a1c53dacacfc274d6b64f914d9197686e932252b  lake-manifest.json'
[[ $(lean --githash) == 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]

# The upstream compatibility patch is pinned together with its source archive.
if [[ ! -d .deps/hilbert16 ]]; then
  staging_dir=$(mktemp -d .deps/prepare.XXXXXXXX)
  trap 'rm -rf -- "$staging_dir"' EXIT
  curl -fsSL --retry 3 'https://codeload.github.com/AscendFoam/hilbert16-power-lower-bound-lean/tar.gz/45c42d03ac134216ecc9f448831e73edfd129331' -o "$staging_dir/source.tar.gz"
  echo "e9e37086e345274ef5fc49d018b26a4df3a40495a3437743d4d706b72c442e65  $staging_dir/source.tar.gz" | sha256sum -c --quiet
  mkdir "$staging_dir/pinned"
  tar -xzf "$staging_dir/source.tar.gz" --strip-components=1 -C "$staging_dir/pinned"
  patch -s -p1 --directory="$staging_dir/pinned" < vendor/lean-4.36.patch
  mv -T "$staging_dir/pinned" .deps/hilbert16
fi
# Verify the exact patched Lean sources, including the Lake configuration.
source_digest=$(find .deps/hilbert16/lean -name .lake -prune -o -type f \( -name '*.lean' -o -name lean-toolchain \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
[[ "${source_digest%% *}" == e62129d95a18e809d936049f82b937659023c91a10a283f9ce2ba03b817abb74 ]]
lean --version
lake --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache" lake exe cache get Mathlib
fi
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
lake build SparseLienard
lake env lean -DwarningAsError=true Audit.lean
# Isolate each replay in a process. Every source module must also be
# imported by SparseLienard.lean for the axiom audit above.
lake env bash -euc '
  export LEAN_NUM_THREADS=1
  while IFS= read -r -d "" source; do
    module=${source%.lean}
    leanchecker --verbose "${module//\//.}"
  done < <(find SparseLienard -type f -name "*.lean" -print0 | LC_ALL=C sort -z)
'
# The root only imports modules. Elaborate it explicitly as a final check.
lake env lean -DwarningAsError=true SparseLienard.lean
