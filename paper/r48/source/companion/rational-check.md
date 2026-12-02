# A rational enclosure of the fifteen depth integrals

The final even and odd polynomials have degrees 42 and 41. In the three valley units of Appendix A.2, put \(e(x)=E(S_i x)/L_E\), \(q(x)=Q(S_i x)/L_Q\), and \(h=H/L_E\). All units are positive. The quantity enclosed is

\[
 I=\int_0^\infty \frac{h x q(x)}{[h+e(x)]^2}\,dx
   =\frac{H L_E}{S_i^2 L_Q}J(H).
\]

The program reconstructs the final coefficients from the first two valleys and the isolated floor and odd parameters. Its coefficient vector is checked against the direct formulas of Section 6.1. [Exact inputs](data.py) · [Rational implementation](rational_depths.py) · [Full replay](verify.py)

## Compact interval and panel bounds

Put \(t=x/(1+x)\) and \(d=42\). Incorporating the Jacobian gives \(I=\int_0^1 N/D\,dt\), with

\[
 D=\left[h(1-t)^d+\sum_i e_i t^i(1-t)^{d-i}\right]^2,\qquad
 N=h\sum_j q_j t^{j+1}(1-t)^{2d-j-3}.
\]

The denominator is positive on the entire closed interval, including \(t=1\) by the leading even coefficient. Multiply \(N\) by \([t+(1-t)]^2\) to express both polynomials in degree \(n=2d\). Use coefficients of \(t^i(1-t)^{n-i}\) with the binomial factors absorbed. A common positive scale makes them integers.

On a dyadic panel with local coordinate \(u\), choose a quadratic \(C(u)=c_0(1-u)^2+2c_1u(1-u)+c_2u^2\). The endpoint and midpoint values of \(N/D\) determine approximate dyadic controls. Any control error is included in the exact residual. If \(n_i,d_i\) are the local raw coefficient vectors, extended by zeros, the degree-\(n+2\) numerator and denominator coefficients of \(N/D-C\) are

\[
 a_i=n_i+2n_{i-1}+n_{i-2}-(c_0d_i+2c_1d_{i-1}+c_2d_{i-2}),\qquad
 b_i=d_i+2d_{i-1}+d_{i-2}.
\]

When every \(b_i>0\), the residual is a convex combination of \(a_i/b_i\). Its bounds hold at every point of the panel. Add the exact quadratic average \((c_0+c_1+c_2)/3\) to the extreme ratios and multiply by the panel width.

## Subdivision and comparison

For a raw vector \(v\), substituting \(u/2\) gives the left-child integer vector

\[
 v^L_j=2^{n-j}\sum_{i=0}^j\binom{n-i}{j-i}v_i .
\]

The common factor \(2^n\) cancels in the quotient. Reversing the entries before and after the same operation gives the right child. Panels with an unresolved denominator coefficient are subdivided first. The program then bisects the panel of greatest enclosure width until the total bounds have one strict sign and width less than \(1/25\) of the smaller endpoint magnitude. Only then does it compare the resulting sign with the specified test. All panel contributions are rounded outwards in units of \(2^{-96}\).

In the first row \(I=HJ(H)\). At \(H=0.057786\), 741 panels give \(-5.26403\cdot10^{-7}\le I\le-5.06186\cdot10^{-7}\). Every one of the fifteen rational intervals contains the complex-ball enclosure at the same depth. The real interval Simpson enclosure independently resolves its sign. [Fifteen outward enclosures and panel counts](rational-depths.txt) · [320-bit comparison](replay-320.txt)
