# Hyperbolic limit cycles in classical Liénard systems with a prescribed number of terms

The system is

$$
\dot x = y - F(x), \qquad \dot y = -x, \qquad F(0)=0.
$$

Consider x′ = y − F(x), y′ = −x. For every k ≥ 10, write k = 4L + 6 + j with L ≥ 1 and 0 ≤ j ≤ 3. There is a support of exactly k exponents, all at least two, and a nonempty open set of nonzero real coefficients on that support. Each vector gives at least 16L + 10 + 3j geometrically distinct hyperbolic limit cycles in one field. Among all k-term primitives with F(0) = 0 the isolated-cycle supremum dominates the hyperbolic supremum H(k), which is at least 4k − 14 − j ≥ 4k − 17. The lower limit of H(k)/k is at least 4.

The source is [Haibo Lu, *Classical Liénard Systems with k Nonzero Terms and at Least 4k-17 Hyperbolic Limit Cycles*](https://doi.org/10.5281/zenodo.24802971).
Theorem 1.1 of the main article, including the residue-dependent count, both finite supremum bounds and the hyperbolic liminf. No claim of sharpness, a prescribed polynomial degree or complete formalization of the article.

## Term count and geometric orbits

The exponents can spread arbitrarily far apart while the term count stays
fixed. A new valley in the even part of the primitive costs four powers and
adds sixteen to the guaranteed number of cycles. The proof compares return
heights on separated scales. A single perturbation regularizes a finite
collection of returns, and continuation gives an open family on a fixed
support. The block count is not a claim that no additional cycles exist.

The complete entry is `LienardTerms.theorem_1_1`. Its proof reads the
decomposition from `general_family_for_k` and takes the original untruncated
family from `general_realization` in
[GeneralTheorem.lean](SparseLienard/R48Valley/GeneralTheorem.lean).
[Counts.lean](SparseLienard/Counts.lean) supplies the support bounds, the
sharp finite inequality and the comparison of suprema.
[ClassicalRealization.lean](SparseLienard/ClassicalRealization.lean) expands
the open family in physical coordinates.
[Asymptotic.lean](SparseLienard/R48Valley/Asymptotic.lean) gives the
lower-limit clause.

A block count L and a residue j with 0 ≤ j ≤ 3 are uniquely determined
by k − 6 = 4L + j. Hence 16L + 10 + 3j equals 4k − 14 − j. The witness
support lies in the exponents at least two. The two suprema permit
exponent one as in the paper, and count exactly k nonzero terms. The
open set is open in the full real space of coefficients on the chosen
support and every coordinate is nonzero there.

## Reading the statement

[Challenge.lean](Challenge.lean) uses Mathlib and gives all definitions.
A label denotes the image of an entire, nonconstant solution with positive
period. Injectivity distinguishes images regardless of phase. Isolation
excludes other periodic orbit images contained in an open neighborhood.
For this field the divergence is −F′(x). Its integral around the orbit
is nonzero exactly when the exponential of that integral differs from one.
The connection to physical time and the exact field is visible in
[Field.lean](SparseLienard/Field.lean),
[ClassicalDivergence.lean](SparseLienard/ClassicalDivergence.lean) and
[ClassicalRealization.lean](SparseLienard/ClassicalRealization.lean).
Suprema take sizes of finite families in a single field, with infinity
allowed. Each family is simultaneous even when different parameter vectors
give different families.

## Building and comparing

With Lean 4.36.0 and the packages in lake-manifest.json, build both modules
and compare [Solution.lean](Solution.lean) with the Challenge. The standard
comparator command requires Linux with a working Bubblewrap installation.
Use an isolated working copy with the locked Mathlib dependencies available.

```sh
lake build Challenge Solution
lake comparator --config comparator.json
```

Only the compared Challenge statements have deliberate proof holes.
The proof development has no pending holes. The [configuration](comparator.json)
lists the complete targets and permits only propext, Quot.sound and
Classical.choice. The commands above cover compilation and Lean's comparison.
The registry conducts its own independent kernel checks and mechanical review.
See [PROVENANCE.md](PROVENANCE.md) for the exact sources, retained licenses
and changes, and [formalization.yaml](formalization.yaml) for scope and credit.
