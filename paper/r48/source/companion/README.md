# Finite certificate for the degree-48 theorem

Section 6 and Appendix A give an open set with at least 58 simultaneous hyperbolic limit cycles on the support

~~~text
5, 9, 10, 11, 20, 21, 22, 23, 30, 31, 32, 33, 40, 41, 42, 46, 47, 48
~~~

The profiles, input scales and inequalities below are explicit. The proof selects the physical preparation radius, its balance, the terminal radius, the three matched controls and a regular perturbation. The theorem establishes that degree 48 suffices.

Run the following commands from a copy of this directory. The first uses Python 3.10 or later and python-flint 0.9.0. The second repeats the fifteen rational enclosures using only the standard library. Each script can also run by path from another working directory.

~~~sh
python3 -B verify.py --bits 320
python3 -S -B rational_depths.py
~~~

1. At scale \(C=2^{256}\), the degree-10 seed with powers 5, 9 and 10 has two ordinary brackets. Minimum levels bracket the finite tail balance. Finite action errors and direct integrals give the signs at the three larger launches and the two negative incoming levels. [Seed bounds](seed.py)
2. The coupled first two valleys have degrees 32 and 31. Adding the isolated valley at radius \(2^{20}\) gives the full pair of degrees 42 and 41. Both pairs are evaluated at their own critical points, landing radii and strictly ordered heights. Every earlier valley contributes to the action offsets. The three lists have 12, 12 and 8 changes for two valleys, then 18, 18 and 12 on the final pair. The replay also checks the isolated outer block and the depth at which the degree-22 truncation has the opposite sign. [Rational coefficients and samples](data.py) · [Assembly and signs](valleys.py)
3. Complex-ball quadrature and real interval Simpson quadrature resolve each sign on the whole radial range. A separate integer calculation maps the final fifteen depth integrals to a compact interval, bounds them by rational subdivision and verifies that each bound contains the entire complex-ball enclosure. The two assemblies of the final polynomials are compared coefficient by coefficient. [Ball arithmetic](arithmetic.py) · [Rational integral proof](rational-check.md) · [Rational checker](rational_depths.py) · [Fifteen rational enclosures](rational-depths.txt)
4. Exact fractions determine the opposite signs on the terminal faces, the simple calibration root, the two flank comparisons and the trace on the exterior interval. For the one field at the physical match, the ordered count is 20 ordinary brackets, 34 transferred brackets, two flank brackets and two additional simple cycles. A regular change of the existing fifth-power coefficient gives hyperbolicity in all brackets. [Terminal inequalities](terminal.py) · [Support and ordered count](verify.py) · [320-bit output](replay-320.txt)

The seven-term degree-26 portrait has its own return certificate and coefficient construction.
