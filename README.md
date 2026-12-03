# Positive valleys and hyperbolic limit cycles in classical Liénard systems with a k-term primitive

[![Lean proofs (manual run on main)](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml?query=branch%3Amain+event%3Aworkflow_dispatch)

The badge reports the latest manually triggered Lean proof check on `main`. To run it, open **Actions → Lean proofs → Run workflow**. Pushes and pull requests do not run this check automatically.

Haibo Lu · Shanghai Institute of Technology · [ORCID](https://orcid.org/0009-0000-2717-5968)


## Lean 4 formalization and CI

The [Lean proof](formalization/) establishes the general main theorem for every
integer $k\ge10$: exactly $k$ nonzero terms, no linear term, and a nonempty
open coefficient set giving at least $4k-17$ distinct hyperbolic limit cycles
in one classical Liénard system for each coefficient vector. The sharper
$16L+10+3j$ count for $k=4L+6+j$ is also proved. See the
[theorem-to-code map and local replay instructions](formalization/README.md)
and the [GitHub Actions proof checks](https://github.com/h-lu/sparse-lienard-limit-cycles-public/actions/workflows/lean.yml).
The Lean formalization covers the general theorem; it does not certify the
separate degree-48 example.

## License

The original Lean sources and CI workflow are available under the
[Apache License 2.0](formalization/LICENSE). Third-party dependencies keep
their respective licenses ([attribution](formalization/vendor/PROVENANCE.md)).
No license change is made to the archived papers or their existing materials.

## Current manuscript: R48

[Paper (28 pages)](paper/r48/Sparse-Lienard-Positive-Valleys-R48.pdf) · [Portrait proof (2 pages)](paper/r48/Sparse-Lienard-R48-portrait-proof.pdf) · [Editable source and replay ZIP](paper/r48/r48-source.zip) · [Checksums](paper/r48/SHA256SUMS)

For each integer $k\ge 10$, this revision constructs classical Liénard systems with exactly $k$ nonzero terms in the primitive and at least $4k-17$ simultaneous hyperbolic limit cycles. It also gives a degree-48, 18-term example with at least 58 cycles. The separate supplement explains six ordinary cycles in a degree-26, seven-term example.

To replay the R48 certificate and rebuild both documents, see the [reproduction guide](paper/r48/source/README.md). The previous snapshot remains available under [v1.0.1](https://github.com/h-lu/sparse-lienard-limit-cycles-public/tree/v1.0.1).

<details>
<summary>Previous version: v1.0.1</summary>


[Main paper](paper/main.pdf) · [Electronic supplement](paper/low-term-supplement.pdf) · [Editable sources](paper/sparse-lienard-editable-source.zip) · [Numerical replay](paper/sparse-lienard-replay.zip)

## Main result

Consider the classical Liénard system

$$
\dot x=y-F(x), \qquad \dot y=-x.
$$

The paper counts the nonzero positive-integer powers in the collected primitive $F$. It does not impose a fixed degree cap. For each integer $k\ge10$, it gives a support with exactly $k$ powers and a nonempty open set of coefficients on that support such that one field has at least $4k-17$ distinct hyperbolic limit cycles. The result is a constructive lower bound.

The construction starts with a local minimum above zero in the reflected and rescaled even profile. The ordinary return and the trajectory entering from infinity sample different rising arcs. A suitable four-power block changes both return comparisons; matching the two halves at common finite launches gives sixteen additional guaranteed cycles. The paper distinguishes this term-count gain from comparisons at fixed degree, where the cost of the new exponents matters.

The electronic supplement treats small supports, including the cases $3\le k\le9$, and gives the finite construction and verification details. The article describes which conclusions follow analytically and which particular calculations are independently replayed.

## Files and verification

| File | Contents |
| --- | --- |
| [`main.pdf`](paper/main.pdf) | Main results, mechanism, proofs and comparisons |
| [`low-term-supplement.pdf`](paper/low-term-supplement.pdf) | Small-support constructions and auxiliary calculations |
| [Editable ZIP](paper/sparse-lienard-editable-source.zip) | Both LaTeX entries, shared source, bibliography, calculation inputs and instructions |
| [Replay ZIP](paper/sparse-lienard-replay.zip) | Standalone numerical and symbolic checks, with no LaTeX dependency |
| [`SHA256SUMS`](paper/SHA256SUMS) | Integrity hashes for the distributed PDFs, sources and archives |

From the repository root, verify the frozen files and run the standard suite:

~~~sh
(cd paper && sha256sum -c SHA256SUMS)
cd paper/source
python3 -B verify.py --certificates-only
~~~

Use a Python environment with the dependencies listed in [`requirements-numerical.txt`](paper/source/requirements-numerical.txt). The suite verifies 15 complete reference transcripts. For the two-document build, install the [full Python requirements](paper/source/requirements.txt), pdfLaTeX, BibTeX, latexmk and Poppler, then run the commands in the [editable build guide](paper/source/EDITABLE-README.txt). The [computation guide](paper/source/COMPUTATION-README.txt) maps checks and outputs to the results they support.

For citation or reproduction, use the frozen [`v1.0.1` snapshot](https://github.com/h-lu/sparse-lienard-limit-cycles-public/tree/v1.0.1). It contains the final manuscript and the matching supplement, source and replay materials.

</details>
