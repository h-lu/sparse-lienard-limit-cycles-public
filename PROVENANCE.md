# Sources and changes

The mathematical source is Haibo Lu, *Classical Liénard Systems with k Nonzero Terms and at Least 4k-17 Hyperbolic Limit Cycles*,
[archived preprint](https://doi.org/10.5281/zenodo.24802971).
The scope is Theorem 1.1, including equation (1.2). The
[frozen manuscript](https://github.com/h-lu/sparse-lienard-limit-cycles-public/blob/604f283a7bb5ab75711f6515ce12a416950fe45e/Sparse-Lienard-Final.pdf)
has SHA-256 74eb507e1226f3cf1d670c2afb9fe41f26450ae029244b612f27921364d37ff2. No manuscript files are included.

## Proof sources

[sources.tsv](sources.tsv) maps each original proof module to its prepared
and distributed file. Paths and commit IDs identify the public source. For an
unpatched file the first two SHA-256 columns agree. The prepared Git blob is
computed on the bytes used as input to the port. For AscendFoam that stage is
after patching. The last digest is of the Lean file in this repository.

- The 345 sparse files and two quartic files are the required subset of
  [sparse-lienard-limit-cycles-public at 604f283a7b](https://github.com/h-lu/sparse-lienard-limit-cycles-public/tree/604f283a7bb5ab75711f6515ce12a416950fe45e/formalization).
  The two planar return tools originate in Haibo Lu's
  [quartic development](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/73b99b9b0e9de810eb5eb2ce2385637cd2f86519/formalization).
  PlanarDynamics.FirstReturn was in the lean directory and SmoothFirstReturn
  in the companion directory.
- The 39 AscendFoam files come from
  [hilbert16-power-lower-bound-lean](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/tree/45c42d03ac134216ecc9f448831e73edfd129331).
  Original source archive SHA-256 is e9e37086e345274ef5fc49d018b26a4df3a40495a3437743d4d706b72c442e65.
  The [unchanged compatibility patch](third-party/original-vendor/lean-4.36.patch)
  has SHA-256 dae61328d9e693513bf9801713f06ecf25256202ba7917bd60cd21b5a3fa23d3. It touches six imported
  analysis modules and two upstream build files. The original full prepared
  Lean-tree digest, using the paths and ordering in the upstream consumer's
  check script, is e62129d95a18e809d936049f82b937659023c91a10a283f9ce2ba03b817abb74. This candidate includes only the 39
  imported modules and retains the upstream autoImplicit setting in its Lake library.
- The original [vendor provenance](third-party/original-vendor/PROVENANCE.md)
  and [vendor checksums](third-party/original-vendor/SHA256SUMS) are historical
  records with paths relative to the original formalization. Use sources.tsv
  to verify the current paths. One upstream supplier can appear in more than
  one paper's import graph.

## Port and license

Among files that already used the module system, only
[CubicalSigns.lean](SparseLienard/CubicalSigns.lean) changes. Its public
section exposes the definition of ConstantOnCell to the original unfold in
[ThreeMatches.lean](SparseLienard/ThreeMatches.lean).
Changed files carry a port notice. They use module headers, public imports
and public sections exposing definition bodies where needed.
The following formerly private helpers are public so that the original declaration types and reduction steps remain available. Each change is marked at its source location.

- SparseLienard.R48Valley.criticalWeight
- SparseLienard.power_regular

No original proof was replaced. Challenge,
Solution, this source index, the Lake project and the metadata are the new
packaging layer. All substantive proof dependencies other than the pinned
Mathlib stack are present as source.

The root [license](LICENSE) is Apache-2.0. The original formalization is distributed under Apache-2.0. The paper and its source are outside this code license.
The licenses of [AscendFoam](third-party/AscendFoam/LICENSE) and the
[quartic tools](third-party/original-vendor/quartic/LICENSE) are retained.
