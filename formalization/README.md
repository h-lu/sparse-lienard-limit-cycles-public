# Lean 4 formalization of the sparse Liénard main theorem

For the classical system

$$
\dot x=y-F(x),\qquad \dot y=-x,
$$

the formalization constructs, for every integer $k\ge 10$, a fixed support of
exactly $k$ nonzero terms with all exponents at least two and a nonempty open
set of real coefficient vectors on that support. For each vector in the set,
a single polynomial field has at least $4k-17$ distinct simultaneous
hyperbolic limit cycles. The stronger count is $16L+10+3j$ for
$k=4L+6+j$ with $L\ge1$ and $0\le j\le3$.

| Manuscript clause | Lean entry point |
| --- | --- |
| Exact support and no constant or linear term | [`general_support`](SparseLienard/Counts.lean) |
| Open real coefficient family, with the sharper residue-dependent count | [`general_classical_family`](SparseLienard/R48Valley/GeneralTheorem.lean) |
| Uniform all-$k$ bound and exact coefficient support | [`general_family_for_k` and `general_linear_bound`](SparseLienard/R48Valley/GeneralTheorem.lean) |
| Actual physical-time orbit images and nonunit multipliers | [`ClassicalHyperbolicOrbit`](SparseLienard/ClassicalRealization.lean) |
| Asymptotic lower slope at least four | [`asymptotic_bounds`](SparseLienard/R48Valley/Asymptotic.lean) |

The all-$k$ wrapper keeps $4k-17$ labels from the stronger family. This is a
lower bound for actual hyperbolic cycles, not a count of formal return-map
zeros. The main-theorem proof does not assert formal verification of the
separate degree-48 example in the manuscript archive.

## Replay

On x86-64 Linux, with Elan, Git, curl, patch and standard GNU utilities:

```sh
bash formalization/check.sh
```

Run this from the repository root. This uses [Lean 4.36.0](lean-toolchain),
[a locked Lake manifest](lake-manifest.json) and a checked,
[attributed dependency snapshot](vendor/PROVENANCE.md). The script verifies
hashes, builds the sources, runs [the axiom audit](Audit.lean), and replays the
421 project modules with `leanchecker`. The audit permits only Lean's
`propext`, `Classical.choice` and `Quot.sound` for the project theorems.
The initial build downloads the dependencies and their compiled Mathlib
cache.

## License

The original Lean formalization and accompanying CI files are licensed
under [Apache License 2.0](LICENSE). Vendored and downloaded dependencies
retain their respective licenses; see [upstream attribution](vendor/PROVENANCE.md).
This does not change the license of any manuscript or artifact under `paper/`.
