# Classical Liénard Systems with k Nonzero Terms and at Least 4k − 17 Hyperbolic Limit Cycles

[![Lean proofs (latest manual run on main)](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml?query=branch%3Amain+event%3Aworkflow_dispatch)

**Formalization scope:** Theorem 1.1, the general sparse Liénard lower bound for actual hyperbolic periodic orbits, passed the historical exact proof-only preflight; the main branch manual CI is separate. [official run](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/runs/51924548397).

**Haibo Lu** · Shanghai Institute of Technology · [ORCID](https://orcid.org/0000-0000-2717-5968)

A preprint and Lean 4 formalization on **sparse Lienard systems**: how many hyperbolic limit cycles can a classical Liénard system have when the number of nonzero polynomial terms is fixed, but the degree is unrestricted?

[**Download the preprint (PDF)**](Sparse-Lienard-Final.pdf) · [LaTeX source](source/) · [Lean 4 proof](formalization/) · [Zenodo v1.0.2](https://doi.org/10.5281/zenodo.24802971)

## Main theorem

Consider the classical Liénard system

$$
\dot x=y-F(x),\qquad \dot y=-x.
$$

For every integer $k\ge 10$, there is a fixed support of exactly $k$ powers, all with exponent at least two, and a nonempty open set of real coefficients on that support. For every coefficient vector in this set, the resulting system has at least **$4k-17$ distinct hyperbolic limit cycles simultaneously**. Here $k$ counts nonzero terms of $F$, not its degree.

The construction adds four powers at a time to form a new positive valley in $F$. Each block adds sixteen strict sign changes across three return comparisons. Figure 1 in Section 2 shows how the two half-orbits are matched. The sharper bound is $16L+10+3j$ when $k=4L+6+j$, $L\ge1$ and $0\le j\le3$.

## Read, cite, or verify

| If you want to… | Start here |
| --- | --- |
| Read or cite the preprint | [Zenodo preprint and DOI](https://doi.org/10.5281/zenodo.24802971) |
| Build the paper | [LaTeX build instructions](source/README.md) |
| Find the Lean statement | [Theorem-to-code map](formalization/README.md) and [general all-$k$ theorem](formalization/SparseLienard/R48Valley/GeneralTheorem.lean) |
| Verify locally | Run `bash formalization/check.sh` from the repository root; see the [Lean audit instructions](formalization/README.md#replay). |
| Verify on GitHub | Open [Actions → Lean proofs](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml) and select **Run workflow**. |



Lean verifies the general theorem about actual hyperbolic periodic orbits, including the sharper count. GitHub verification is manual only. To check the integrity of the preprint and source, run `sha256sum -c SHA256SUMS`.

**Suggested citation:** Haibo Lu (2026), *Classical Liénard Systems with k Nonzero Terms and at Least 4k − 17 Hyperbolic Limit Cycles*, preprint, [v1.0.2](https://github.com/h-lu/sparse-lienard-limit-cycles-public/releases/tag/v1.0.2).

## License

The original Lean sources and CI workflow are under the [Apache License 2.0](formalization/LICENSE). Dependencies retain their own licenses; see [third-party attribution](formalization/vendor/PROVENANCE.md). The code license does not extend to the manuscript.

**Keywords:** classical Lienard system; sparse polynomial; planar polynomial vector field; hyperbolic limit cycles; half-return map; slow divergence integral; Lean 4 formalization.
