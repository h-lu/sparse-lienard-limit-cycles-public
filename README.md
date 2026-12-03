# Classical Liénard Systems with k Nonzero Terms and at Least 4k − 17 Hyperbolic Limit Cycles

Haibo Lu · Shanghai Institute of Technology · [ORCID](https://orcid.org/0000-0000-2717-5968)

[**Read the paper (PDF)**](paper/r62/Sparse-Lienard-R62-Final.pdf) · [LaTeX source](paper/r62/source/) · [Lean 4 proof](formalization/) · [Version v1.0.2](https://github.com/h-lu/sparse-lienard-limit-cycles-public/releases/tag/v1.0.2)

## Main result

Consider the classical Liénard system

$$
\dot x=y-F(x),\qquad \dot y=-x.
$$

For every integer $k\ge 10$, the paper constructs a fixed support of exactly
$k$ powers, all of degree at least two, and a nonempty open set of real
coefficients on that support. Each coefficient vector gives a single system
with at least $4k-17$ distinct hyperbolic limit cycles simultaneously.
More precisely, for $k=4L+6+j$ with $0\le j\le 3$, the construction gives
at least $16L+10+3j$ cycles. Here $k$ counts nonzero terms in $F$, not its degree.

The proof builds positive valleys at separated scales. Each four-term
block adds 16 sign changes across three comparisons: ordinary half-returns
and two kinds of incoming trajectories. An outer fold converts the incoming
comparisons into finite returns of the same system. Figure 1 shows how the
two half-orbits are matched. The current manuscript is self-contained and
focuses on the general theorem; the earlier standalone examples remain
in the [R48 archive](paper/r48/).

## Reproduce the results

| Task | Where to start |
| --- | --- |
| Build the paper | [LaTeX build instructions](paper/r62/source/README.md) |
| Check the published files | `(cd paper/r62 && sha256sum -c SHA256SUMS)` |
| Check the general theorem in Lean 4 | `bash formalization/check.sh` from the repository root; see the [theorem-to-code map](formalization/README.md) |
| Check on GitHub | [Actions → Lean proofs → Run workflow](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml) |

[![Lean proofs (manual run on main)](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml?query=branch%3Amain+event%3Aworkflow_dispatch)

The badge reports the latest **manual** run on `main`; no push, pull request,
or merge starts a Lean verification. The Lean project verifies the general
theorem, including the sharper $16L+10+3j$ count, not the archived finite examples.

## License and archives

The original Lean sources and CI workflow are under
[Apache License 2.0](formalization/LICENSE). Dependencies retain their own
licenses; see [third-party attribution](formalization/vendor/PROVENANCE.md).
This does not assign or change a license for the manuscripts or their materials.
Earlier versions: [R48](paper/r48/) and
[v1.0.1](https://github.com/h-lu/sparse-lienard-limit-cycles-public/tree/v1.0.1).
