# Six ordinary valley cycles of a seven-term primitive

The finite system in this supplement has six disjoint ordinary-return brackets at the scale of one positive valley and two more at the seed scale. The portrait reconstructs the geometry of the six valley cycles from separate numerical half-trajectories. The sign certificates establish existence and isolation in the indicated intervals. The binary polynomial used for the drawing has a strictly negative lower-hit difference across all six windows. [Manuscript portrait](six_cycles_print.pdf) · [Full-size reference portrait](six_cycles.pdf) · [Reference PNG](six_cycles.png) · [Binary-polynomial certificate](rounded_field.json)

## Field

In dimensionless coordinates the field and its exact constants are

$$
\dot x=y-P(x),\qquad \dot y=-\epsilon x,\qquad
P(x)=E(x)+BQ(x)/N-\alpha x^7/N^7,
$$

$$
E=x^{14}-467x^{24}/80+97x^{26}/20,\qquad
Q=x^{13}-3959x^{15}/3375+17x^{25}/125,\qquad
N=2^{48},\quad C=2^{256},\quad\epsilon=(CN^{13})^{-2}=2^{-1760}.
$$

Take $B=14(v^7+1)/(13(v^6-1))$ with $v$ the unique root above one of $v^{20}-13(v^{14}+v^6)-12(v^{13}+v^7)+1=0$. The exact real $\alpha$ is the unique solution of $b_+(D)=b_-(D)$ in the certified bracket, where $D=2^{29}$ is a finite upper launch. The opposite reference signs, continuity and strict coefficient comparison select the solution. A separate quadratic estimate gives the adjacent-decimal enclosure of width $10^{-102}$ used in the geometric reconstruction. Proposition S1 gives the decimal-grid result and its proof. In $X=Nx$, $Y=CN^{14}y$ and time $t/(CN^{13})$, the system has unit restoring force and primitive $CN^{14}P(X/N)$. [Finite reference bracket](parameter.py) · [Decimal-grid proposition](PROOF.md#proposition-s1-decimal-grid-exclusion) · [Reference and coefficient enclosures](seed_check.json)

## Upper returns

Both halves start at $(0,h)$. Write $b_+(h)$ for the next lower hit forward on the right, $b_-(h)$ for its counterpart backward on the left, and $\mathcal D=b_+-b_-$. The forward upper return is $\Pi=b_-^{-1}\circ b_+$. Its displacement has the opposite sign to $\mathcal D$ because $b_-$ decreases. Each sign pair is written in order of increasing endpoint. The crossing and right-turn columns are rounded representatives of tighter enclosures.

| Cycle | Upper launch interval | Signs of $\mathcal D$ | Signs of $\Pi(h)-h$ | Upper crossing | Right turn |
| --- | --- | --- | --- | ---: | ---: |
| 1 | [0.00070, 0.00080] | −, + | +, − | 0.0007610948563 | 0.5998194853 |
| 2 | [0.0110, 0.0116] | +, − | −, + | 0.01124986632 | 0.7340173054 |
| 3 | [0.0122, 0.0128] | −, + | +, − | 0.01249999999999974614 | 0.7402279183 |
| 4 | [0.070, 0.085] | +, − | −, + | 0.07767987204724867249 | 1.0261052597 |
| 5 | [82 000, 140 000] | −, + | +, − | 97 256.75339 | 1.506720789 |
| 6 | [1 000 000, 3 000 000] | +, − | −, + | 1 864 921.079 | 1.675501580 |

Two further seed-scale brackets are $[1/(100C^2),21]$ and $[22,32768]$ in the variable $W=N^{14}h$. These two cycles lie outside the portrait. The squared lower-hit deficits at the six valley brackets, their equality at the common reference, and the same-field seed checks are given in the proof. [Finite proof](PROOF.md) · [Certified endpoint and turn enclosures](certificate.json) · [Seed checks](seed_check.py)

## Coordinates and accuracy

The manuscript portrait and the full-size reference use the same trajectory data. Panel (a) of the manuscript plots $\operatorname{arsinh}(1000y)$ with ticks labelled by $y$. Panels (b) and (c) use linear coordinates. The dashed line in (c) is $y=P(x)$. Open circles denote axis hits and filled circles denote turns throughout the manuscript figure. Panel (d) shows the six lower hits in $(Nx,N^{14}y)$. They overlap at this resolution. In panel (e) the origin is the actual first right turn, and $d=\epsilon t_1/P'(t_1)^2$ and $P'(t_1)d$ are the local radial and ordinate units, approximately $3.02\times10^{-527}$ and $5.28\times10^{-529}$. The corresponding charts in the full-size reference are its seed inset and panel D.

The geometric reconstruction uses the midpoint of the refined coefficient box and midpoints of the enclosed turns rounded to extended precision (64 significand bits in the recorded run). The upper and lower branches on each side are integrated from their own turn, with independent hits on the axis. The coordinate calculation compares all 274,509 sampled pairs of ordinates with finite-orbit bounds at corresponding fractions of the turn radius. Before graphics rounding, the vertical error at the vertices is below $2.4\times10^{-17}h$ and the segment bound in the original coordinates is $0.00145h$. In the relative turn chart the vertex error is below $1.33\times10^{-12}$ in chart units. The shooting calculation uses three radial resolutions and two independent section integrators. [Orbit meshes](orbit_legs.csv.gz) · [Relative turn mesh](turn_chart.csv) · [Shooting results](shooting.json) · [Section checks](section_audit.json) · [Coordinate enclosures](coordinate_audit.json)

## Reproduce the calculation

In a fresh copy of this directory run

```sh
bash replay.sh
sha256sum -c SHA256SUMS
```

The environment used for the archived byte comparison had Python 3.14.4, python-flint 0.9.0, NumPy 2.5.2, SciPy 1.18.0 and Matplotlib 3.11.1. Shooting requires a NumPy `longdouble` with at least 64 significand bits and minimum binary exponent at most −4096. The replay first constructs the 448-bit certificate, then encloses all twelve launch endpoints, twelve refined turning endpoints and seven first-block tests anew at 576 bits. It checks the finite reference bracket and the two seed brackets, recomputes the two meshes, verifies the shooting and coordinate bounds, and draws both vector portraits and the reference PNG. The independent rounding calculation reconstructs the recorded 64-bit significands exactly and encloses the signed gap for both factored and expanded coefficients. [Rounding proof](PROOF.md#the-polynomial-used-for-the-numerical-portrait) · [Rounding verifier](rounded_field.py)

To draw just the manuscript figure from the stored meshes, run `python3 -B draw_paper.py`. The drawing uses NumPy and Matplotlib. [Complete replay](replay.sh) · [Recorded output](replay.txt) · [Endpoint computation](certify.py) · [Shooting](shoot.py) · [Section integration](sections.py) · [Coordinate verification](audit.py) · [Manuscript drawing](draw_paper.py) · [Full-size reference drawing](draw.py)
