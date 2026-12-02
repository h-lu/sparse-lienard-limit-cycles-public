# Verification of the finite field

The field, coordinate scales and twelve ordinary test heights are given in [the field and return brackets](README.md). Let $s=2^{-880}$, $\epsilon=s^2$, $R=9/4$, $D=2^{29}$ and $P_\sigma(r)=P(\sigma r)$. All interval decisions in the sign, parameter and coordinate certificates use Arb outward enclosures. The ODE trajectory solver itself uses floating-point arithmetic.

## Reducing ordinary closure to finite differences

For every tested launch $h\le D$, $y$ decreases on the reflected positive half and $P_\sigma(R)>D$. The radial barrier and the finite-turn argument give a negative transverse lower hit. In particular the turn-parameter map to upper height is strictly increasing. The lower half-hits are analytic in $h$. Each strict sign change of their difference contains an isolated zero, hence a limit cycle. The same finite upper point is used on both halves.

Write $u=r^2/2$, $\phi_\sigma(u)=P_\sigma(r)$ and $T_h$ for the turn in $u$ on the half being considered. The lower-hit variational identity gives
$$
 \Gamma_\sigma(h)=\frac{b_\sigma(D)^2-b_\sigma(h)^2}{2}
 =\epsilon\int_{T_h}^{T_D}e^{-J_i(T)}\,dT>0,
 \qquad \epsilon J_i(T)=\int_0^T\phi'_\sigma\,dw_i .
$$
The inward ordinate $w_i$ lies between $l_T-sR$ and $l_T$, where $l_T(u)=\min_{[u,T]}\phi_\sigma$. The outward ordinate lies between the analogous maximum and that maximum plus $sR$. At the balanced reference $b_+(D)=b_-(D)$. Subtracting the two squared deficits and using negativity of the hits shows that $b_+(h)-b_-(h)$ has the sign of $\Gamma_+(h)-\Gamma_-(h)$.

For the variational identity, solve $\epsilon u_y=\phi_\sigma(u)-y$ from the turn $u(\phi_\sigma(T),T)=T$. At the turn $u_y=0$ and $u_T=1$. At a fixed ordinate, $\epsilon (u_T)_y=\phi_\sigma'(u)u_T$. Differentiating $u(b,T)=0$ at the lower hit gives $(b^2/2)'=\epsilon u_T(b,T)=\epsilon e^{-J_i}$. At the upper hit the corresponding squared-height derivative is also positive. For the envelope estimate, fix $u_0<T$ and the minimum $m=l_T(u_0)$. The inward leg stays below $m$ at $u_0$ and reaches $m$ by the turn. Until that first contact, $(m-w_i)^2$ has derivative at least $-2\epsilon$, by $w_i'=\epsilon/(\phi_\sigma-w_i)$ and $\phi_\sigma\ge m$. Hence $m-w_i(u_0)\le\sqrt{2\epsilon(T-u_0)}\le sR$. The same argument with signs reversed gives the outward bound.

Set $I(T)=\int_0^T\phi'_\sigma\,dl_T$. The sum $L=\sum_j j|a_j|R^{j-2}<4.358\times10^{10}$ for $P_\sigma=\sum a_jr^j$ bounds the supremum and the total variation of $\phi'_\sigma$. Integration by parts gives $|\epsilon J_i-I|\le3sRL$. Moving $T$ by $v$ moves the suffix minimum on the common interval by at most $L|v|$. A second integration by parts, including the added interval, gives $|I(T+v)-I(T)|\le4L^2|v|$. Each tested turn interval has length between $\epsilon$ and $R^2/2<3$. Integrate over that interval for the upper estimate and over a segment of length $\epsilon$ containing a minimizing turn for the lower estimate. Thus
$$
 \left|-\epsilon\log(\Gamma_\sigma/\epsilon)-\min_{[T_h,T_D]}I\right|
 \le 3sRL+4L^2\epsilon+\epsilon(|\log\epsilon|+\log3)
 <3.65\times10^{-254}.
$$
The bound applies separately to each half and every turn interval used below.

**Evaluating the minimum.** On each half let $\rho$ be the inner negative minimum, $p,c$ the outer crest and floor radii, and $a<p$ the first outer rising inverse of $P_\sigma(c)$. In increasing order of exponent, the seven derivative coefficients have three sign changes on the right and four on the reflected left. All coefficients have strict signs. Strict isolations exhaust these bounds. The extra left extremum is the small seed maximum before $\rho$. The reference turns exceed 2. Define $A_\sigma(r)=\int_0^r P_\sigma'(v)^2\,dv/v$ by termwise polynomial integration. Put $K=A_\sigma(a)-A_\sigma(\rho)$. At a test turn of radius $t$ on the first outer rise the least later cost is
$$
 \min\{A_\sigma(t)-A_\sigma(\rho),K\}.
$$
The cost increases up to the crest, retreats to $K$ through the descending branch, and then increases from $K$ on the exterior rise. At $t>c$ it is $K+A_\sigma(t)-A_\sigma(c)$. These formulas include the displacement of the floor and of its landing on **each** half.

At regular launch heights the maximum is at the turn and $P_\sigma(t)\in[h-sR,h]$. For the independent right-radius tests the maximum can also be the crest. The common height then lies between $\max(P_+(t),P_+(p))$ and that value plus $sR$ on the exterior branch. Inverting the resulting interval on the opposite half encloses its turn. For cycle 4 the right crest supplies this maximum while the left turn is past the lower left crest. All six prescribed-radius brackets give the same physical sign changes as the separate height tests and lie inside those height intervals. [448-bit endpoints](certificate.json) · [Sign and geometry verifier](certify.py)

## The exactly balanced coefficient

In seed units $X=Nr$, $W=N^{14}y$, let $q_\sigma(X)=N^{14}P_\sigma(X/N)$ and $m_\sigma$ be its global minimum. The reduced seed polynomial at $N=\infty$ is $X^{14}+\sigma(BX^{13}-\alpha X^7)$. The finite first-block polynomial is used in all extrema and return calculations here. For the reference return the envelope yields $N^{14}b_\sigma(D)\in[m_\sigma-RN/C,m_\sigma]$. The stationary-level balance of the two full polynomials is isolated first. Multiplication by $2^{198}$ and taking its floor give
$$
 n=2243833958224411588296011440029229668483548767826945762513150 .
$$
At $(n-1)2^{-198}$ the signed reference hit difference in seed units exceeds $1.37\times10^{-58}$. At $(n+2)2^{-198}$ it is below $-1.28\times10^{-58}$. These signs include the envelope error. Both endpoints are inside $\alpha_0\pm2^{-80}$ from the finite seed proof. At each fixed launch, increasing $\alpha$ strictly lowers the right profile and raises the reflected left profile. The lower-hit comparison gives strict decrease of $b_+-b_-$. Coercivity gives turns and both lower hits are transverse, so the gap is continuous. The two reference signs therefore define a unique real $\alpha$ inside the bracket. The reference mismatch is exactly zero for this parameter. [Reference bracket](parameter.py) · [Finite endpoint enclosures](certificate.json)

All twelve launch endpoints and twelve exported right-turn endpoints satisfy $|\epsilon\log(\Gamma_+/\Gamma_-)|>2^{-310}$. Each interval has opposite endpoint signs. At any tested launch $h<D$, $b_+(h)>b_+(D)=b_-(D)$, and $b_-(0^+)=0$, so $b_+(h)$ belongs to the range of the decreasing $b_-$ up to $D$. Thus $\Pi=b_-^{-1}\circ b_+$ exists, with displacement of the opposite sign to $b_+(h)-b_-(h)$. Analyticity in the launch gives an isolated zero in each sign bracket. Strictness and continuous parameter dependence preserve the endpoint signs in an open neighborhood of $\alpha$.

The polynomial defining $v$ has two variations in exponent order, changes sign between zero and one, and satisfies $f(3/2)<0<f(7/4)$. This isolates its unique root above one. The computed ball gives $1<B<2$ and $0<\alpha<6$ on the entire reference bracket. Even with an allowance of one spacing $2/M$ at 64 significand bits ($M=2^{64}$), $B+2/M<2$. The action and tail bounds use the algebraic $B$. Both negative reference hits in seed units satisfy $|N^{14}(b_++b_-)/2|>2$, as checked directly from their enclosures.

## Proposition S1. Decimal-grid exclusion

Fix all coefficients except $\alpha$ as in the balanced ordinary returns proposition, and let $\alpha_m$ balance the minimum levels $m_+(\alpha_m)=m_-(\alpha_m)$ of the two full seed profiles. Set $j=\lfloor10^{102}\alpha_m\rfloor$ and $a_0=j\,10^{-102}$, $a_1=(j+1)10^{-102}$. The exactly balanced finite-return coefficient belongs to $(a_0,a_1)$. At $\alpha=a_0$ the lower-hit difference is positive throughout all six valley launch windows. At $\alpha=a_1$ it is negative throughout those windows. Consequently each point of the $10^{-102}$ grid, including every shorter decimal, misses all six windows for these fixed remaining coefficients. [Exact endpoints and enclosures](seed_check.json)

**Proof.** The bound $RN/C\simeq5.47\times10^{-63}$ for the balanced ordinary returns gives the signs at the ends of its wider defining interval. To resolve the decimal neighbors, work in $X=Nr$, $W=N^{14}y$ with $q_\sigma(X)=N^{14}P_\sigma(X/N)$. Write $\rho_\sigma$ for the inner minimum radius in these units. On a preliminary interval contained in the defining bracket and covering $a_0,a_1$, polynomial division at the exact minimum gives
$$
 q_\sigma(X)-m_\sigma=(X-\rho_\sigma)^2 K_\sigma(X),\qquad K_\sigma(X)>1/4\quad(0\le X\le4).
$$
Here $q_\sigma'(\rho_\sigma)=0$. Subdivision verifies the quotient bound on both halves. On $4\le X\le N/2$ one has $q_\sigma(X)\ge X^{14}/4$, and on $N/2\le X\le RN$ one has $q_\sigma(X)\ge X^{14}/200$. All turns for the six windows and the launch $D$ occur between $4$ and $RN$ in these units.

Put $e=C^{-2}$, $\eta=e^{2/3}$. Start a comparison graph at the turn radius with ordinate $m_\sigma-\eta$ and integrate inwards. Its equation $dW/dX=eX/(q_\sigma-W)$ keeps it below $m_\sigma-\eta$, and uniqueness keeps it below the actual inward graph. On $[0,4]$ the loss divided by $e$ is at most $4\int_{\mathbb R}[(X-\rho_\sigma)^2/4+\eta]^{-1}\,dX=8\pi/\sqrt\eta$. Above $4$ it is bounded by $200/(12\cdot4^{12})<1$ since $m_\sigma<0$. The actual inward graph passes the minimum and reaches the axis below $m_\sigma$. Thus, uniformly at all these launches,
$$
 0\le m_\sigma-N^{14}b_\sigma(h)\le
 \Delta=\eta+e(8\pi/\sqrt\eta+1)<4.64\times10^{-102}.
$$
The errors on both halves lie in $[0,\Delta]$, so the signed hit difference in seed units lies in $m_+-m_-+[-\Delta,\Delta]$. The two preliminary binary endpoints of denominator $2^{332}$ give opposite reference signs. Isolating $\alpha_m$ yields the two adjacent decimal endpoints inside this preliminary bracket. At $a_0$ the lower endpoint of the resulting signed enclosure exceeds $4.25\times10^{-102}$. At $a_1$ its upper endpoint is below $-2.19\times10^{-101}$. This applies to $D$ as well, enclosing the reference zero. For every fixed launch the return exists for all $\alpha$ by the positive leading even term, and the signed difference strictly decreases with $\alpha$ by the finite-half comparison. The same signs hold for all $\alpha\le a_0$ and all $\alpha\ge a_1$, respectively. This proves the grid assertion. At the separately tested 18-decimal control the wider envelope already gives a positive difference near $1.6124\times10^{-17}$ in seed units throughout the six windows. [Quadratic barrier and decimal tests](seed_check.py)

## The polynomial used for the numerical portrait

Proposition S1 holds with all other coefficients fixed. The shooting calculation also rounds $B$ and the rational shape coefficients. Its stored significand has 64 bits, with ties rounded to even. The two endpoints of each input enclosure for $B$ and $\alpha$ round to the same value. In particular
$$
 \widehat B=17806469228537494165/2^{63},\qquad
 \widehat\alpha=12878975303105510195/2^{61}.
$$
The latter belongs to $10^{-102}\mathbb Z$ because its reduced denominator divides $10^{102}$. A separate calculation accounts for the simultaneous coefficient changes. It rounds $467/80,97/20,3959/3375,17/125$ by exact rational arithmetic. For powers 15 and 25 the coefficient interval covers both the exact product of the rounded inputs in the factored profile and the rounded product in its expanded coefficient list. All factors of $N$ are powers of two. The shooting program compares its stored parameters and expanded coefficients with these dyadic rationals in the recorded precision. [Rational input and interval check](rounded_field.py) · [Exact machine coefficients](rounded_field.json) · [Shooting implementation](shoot.py)

For each reflected polynomial in this coefficient box, the positive critical points are exhausted by three derivative sign brackets on the right and four on the left (Descartes' rule). In seed units $X=Nr$ the minimum is in $(0.97,1.03)$ on the right and $(1.60,1.72)$ on the left, after a left seed crest in $(0.9,1.4)$. The other crest and floor have radii $r\in(0.89,0.94)$ and $(0.98,1.02)$, respectively. The seed minimum has negative value $m_\sigma$ and the outer floor is positive. At $r=9/4$ the polynomial exceeds the largest launch; over $X\le4$ its upper envelope, including $4/C$ in seed units, stays below the smallest launch. Every launch in the six windows therefore turns between $4/N$ and $9/4$ and passes its global minimum on the inward leg. Each seed-scale lower hit lies in $[m_\sigma-(9/4)N/C,m_\sigma]$. Subtracting gives
$$
 -6.424\times10^{-18}<N^{14}(b_+-b_-)<-6.422\times10^{-18}
$$
uniformly in the six windows. Thus the real polynomial defined by the binary inputs has no closed return in those windows. The finite-trajectory error checks below compare the sampled branches with the exact balanced field.

## The inherited compact seed

The finite reference retunes the original $x^7$ coefficient. Its distance from the unprepared equal-minimum parameter is approximately $1.59\times10^{-27}$. The two seed brackets are checked on the entire defining interval $[(n-1)2^{-198},(n+2)2^{-198}]$. In this check the sharper enclosure of Proposition S1 is unnecessary. At $W=21,22,32768$ both turns have $X<4$ above the small seed crest. Up to $X=16$ the local action error is below one and an extra turn interval of length $e$ adds less than one unit of cost. Beyond 16 and up to $N/8$, the suffix action adds at least $2X^{26}$ over $[X/2,X]$, whereas the local action error is at most $300X^{13}/C$. For $X\ge N/8$, the least outer cost contains the rise through $r=1/8$ and exceeds $2^{-92}$ before the global action error. Converting to seed units multiplies that cost by $N^{26}$. The entire reference interval has length below $3N^2$ in the seed potential coordinate. These inequalities put each finite log deficit in its seed action enclosure enlarged by four, and give signs $+,+,-$ at the three launches. Equality of the two reference hits persists under the common change of units. At the small physical launch $1/(100C)$ in unit-restoring seed coordinates the odd part is negative throughout the traveled disk. In the disk of radius twice the launch, the magnitude of the primitive is at most $0.01$ times the polar radius. The radial growth rate is at most $0.01$ times that radius and the angular speed has magnitude at least $0.99$. Since $\exp(2\pi/99)<2$, the half-orbits stay in the disk. The odd part is negative there on the positive ray, and finite-half comparison gives the negative sign. This recovers the two separate ordinary seed brackets used in the result. [Same-field verifier](seed_check.py)

## Independent shooting and coordinate checks

For the finite geometry, each half starts at the midpoint of its own enclosed turning radius. The refined box for the seventh-power coefficient has width $10^{-102}$. Its endpoints and the turn endpoints are rounded to native extended precision for the integrations (64 significand bits in the recorded run). The signed closure tests use outward bounds valid at the exactly balanced coefficient. With $v=T-u$, let $g_o=w_o-\phi$, $g_i=\phi-w_i$. The equations are $dg_o/dv=\epsilon/g_o+\phi'$ and $dg_i/dv=\epsilon/g_i-\phi'$. A backward-Euler step in the reciprocal gap uses the evaluated polynomial increment and the positive quadratic root. The seed, intermediate radii and vicinity of the fourth turn have separate mesh coverage. The two half-orbits retain their own upper and lower hits. [Trajectory computation](shoot.py)

At $r_c=t/4$ on each upper leg, time is scaled by its launch $h$ and the tracked change is $Z=(y-y_c)h/\epsilon$. On each lower leg the integration starts at $X_c=3/4$ and tracks $Z=(W-W_c)/e$. Both time equations have the form $X'=v_c+fZ-Q(X)$, $Z'=-X$ in their respective units. DOP853 detects $X=0$ and Radau integrates the corresponding radial equation from the same cut. An independent complex-ball quadrature bounds the actual changes. On the upper segment the normalized ordinate is in $[1-sR/h,1]$ and the normalized profile magnitude is below $1/4$. On the lower segment $W\in[m_\sigma-RN/C,m_\sigma]$ and $q_\sigma-m_\sigma>1$. Inserting these bounds into the radial integral gives the stored value intervals. These three tests resolve a nonzero increment even when adding it to the intercept rounds back to the original intercept. [Finite section verification](sections.py)

For each stored radius the audit compares with the same fraction of the true enclosed turn radius. Taking suffix extrema over polynomial endpoints and certified critical points encloses the true ordinate within $sR$ on the appropriate side of its envelope. This checks all 274,509 pairs of sampled ordinates of orbits whose existence was independently certified. Monotonicity bounds interpolation between vertices. The lower-hit panel uses the local curvature bound for the constant minimum joined to the rising polynomial, which meet with zero derivative. Its vertex error is below $2.48\times10^{-16}$ in $W$ and its segment bound is below $0.013$ in $W$.

Panel (e) of the manuscript portrait (panel D of the full-size reference) uses the actual first right turn $t$ and $k=P'(t)$. Put $d=\epsilon t/k^2$, $v=kd$, $\xi=(x-t)/d$, $\eta=(y-P(t))/v$ and $\theta=k(t_{\rm time}-t_{\rm turn})$. Its finite equations are
$$
 \xi'=\eta-[P(t+d\xi)-P(t)]/v,\qquad \eta'=-1-d\xi/t.
$$
The code evaluates the polynomial difference in Taylor form and integrates from $(0,0)$ in both time directions. On $|\xi|\le12$ the finite forcing relative to the linear part is smaller than $2^{-1700}$ over the coefficient and turn boxes. For $-2.4\le\theta\le5$, comparison with $(1-\theta-e^{-\theta},-\theta)$ keeps the solution in the box and gives error below $2^{-1670}$. All chart vertices agree within $1.33\times10^{-12}$ in chart units. Relative centering permits the finite rounding to be resolved without determining the absolute turn to $10^{-527}$. [Coordinate and chart audit](audit.py)
