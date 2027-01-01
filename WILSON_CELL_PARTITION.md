# A partition estimate for conditional variances on the cover

29 December 2026 · Finite comparison and interacting control for review · [Region test](WILSON_CELL_RESPONSE.md) · [Scalar control](WILSON_CELL_CALIBRATION.md)

## 1. A padded form of the test

Keep $D$ and $U$ of the [local response](WILSON_CELL_RESPONSE.md#2-a-fixed-test-and-two-alternatives), and put
$$
       D^+=\{i\in\Lambda: |i|\le \sqrt{2n}+2\sqrt2\}.
$$
In the **variance** row we may pay for $V_U$ with costs $E_i$ for all $i\in D^+$. Use the larger patch $U^+$ built from $D^+$, its collar $Z^+$ and tests ignoring all balls there. The target $V_U$ still omits only $U$ given its full exterior. Take the reference large enough to fit $U^+$ and its collar as in §3 of the test. All conditional truncations there work given $Z^+$, and after summing translates the cost of each extra label is exactly the same as for the original labels. Nothing changes in the upper estimate for the squared local actions. Thus a common sum of nonnegative weights less than $S$ still suffices.

Write $q_e$ for identity minus one-link conditional expectation. Set $G_U=\sum_{e\in U} q_e$ with the exterior held fixed. Suppose its gap above the conditional constants is at least $\lambda>0$, uniformly over the pins. Then on the full measure, for every reading ignoring the balls,
$$
  \boxed{\displaystyle V_U(h)\le
   \left(1+\frac{1253376}{\lambda(a_P d)^2}\right)
                                  \sum_{i\in D^+} E_i(h).}          \tag{1}
$$
The proof also gives a version without the uniform gap.

## 2. Splitting the solution of a local equation

Solve $G_U\psi=h-\mathbb E[h\mid U^c]$ on each fiber with zero conditional mean. At finite mesh a positive uniform gap for this fixed set exists by comparison with product Haar, possibly very small. All identities below use the same law for the equation and the costs. Put $v_e=q_e\psi$, so that
$$
     \Big\|\sum_e v_e\Big\|^2=V_U(h),\qquad
     \sum_e\|v_e\|^2=\langle\psi,G_U\psi\rangle\le V_U(h)/\lambda.
$$
Index by $j$ the main regions $A_i$ and the balls. At the starting point $x$ of each link use normalized coordinates and put $f_j(x)$ equal to its Euclidean distance to the complement of region $j$, zero outside. Let $r=f/\|f\|_2$, $\rho_j=r_j^2$. By [the cover proof](WILSON_CELL_RESAMPLING.md#1-a-cover), $\|f\|_2\ge1/32$. At most sixteen main regions and one ball can have nonzero $f_j$ at any point by the coordinate radii and ball separation. For links in $U$ only main centers in $D^+$ can contribute since $U$ has radius at most $\sqrt{2n}+\sqrt2$.

Define $u_{jk}=\sum_{e\in U}r_j(x_e) r_k(x_e)v_e$. Then
$$
      \sum_j\|u_{jj}\|^2\le\sum_{j,k}\|u_{jk}\|^2
           =\sum_{e,e'}(r(x_e)\cdot r(x_{e'}))^2
                                          \Re\langle v_e,v_{e'}\rangle .
$$
Off a common plaquette the inner product is nonnegative. For links on a common plaquette, with $x=x_e,x'=x_{e'}$,
$$
   1-(r(x)\cdot r(x'))^2\le \|r(x)-r(x')\|^2
        \le 32^2\,34\,|x-x'|^2\le \frac{32^2\,68}{(a_P d)^2}.
$$
The middle step follows by expanding the squared distance of the unnormalized vectors, using the lower bounds on their lengths and a union of at most 34 supports. There are at most 18 other links in plaquettes at a link. Subtracting the total square and bounding twice the absolute pair product by the sum of squares therefore gives
$$
      \sum_j\|u_{jj}\|^2\le V_U(h)
                +\frac{1253376}{(a_Pd)^2}\langle\psi,G_U\psi\rangle .
$$
Now $u_{jj}$ has zero conditional mean given the exterior of region $j$ by the tower property on each summand. Also $\sum_j u_{jj}=\sum_e v_e$. Take the pairing with $h$. All ball terms vanish, and the main terms can replace $h$ by $Q_i h$. Cauchy–Schwarz proves (1). More precisely the proof gives
$$
      V_U(h)^2\le
           \left(V_U(h)+\frac{1253376}{(a_Pd)^2}
                     \langle\psi,G_U\psi\rangle\right)\sum_{i\in D^+}E_i(h).
$$
The inverse cost here is only for the actual source on the remaining variables.

## 3. A check for interacting Wilson fields

For the $SU(2)$ Wilson weight with $\beta$ multiplying the half trace, the single-link comparison gives
$$
          \lambda\ge 1-14\beta/3 \qquad (0\le\beta<3/14)
$$
uniformly in the patch and in the pins. Here is the deduction. In the notation of [the single-link proof](WILSON_LINK_RESOLVENT_COMPARISON.md#1-statement), the sum of squared individual diffusion generators on a smooth test is at least three times its gradient energy by the conditional tilted-spin gap. In the expansion of the square of the full diffusion generator, the mixed derivatives contribute nonnegative squares and the ordered mixed Hessians cost at most $14\beta$ times the energy by [the signed estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#3-a-signed-face-calculation). Thus the full diffusion has gap at least $3-14\beta$ above the constants, by compact ellipticity. Apply the lower bound $\mathcal L(\mathcal L+14\beta)^{-1}\preceq G_U$ there for positive $\beta$. At zero use product Haar directly.

For example $n=18$ gives radius six, and
$$
         |D^+|=14449,\qquad S\ge
           \sum_{i\in D}(19-|i|^2/2)=22507 .
$$
These counts use sums of four integer squares at most 76 and 36, respectively, keeping even sums only. The lower bound uses the stopped walk of [the profile proof](WILSON_CELL_RESPONSE.md#1-exit-times) since the squared exit radius is at least 38. Thus (1) passes the padded variance test whenever $\lambda(a_P d)^2\ge 2506752$, with
$$
                       K=3\cdot14449/2<22507 .
$$
This gives a control at every fixed $\beta<3/14$ on sufficiently fine grids, with all plaquette coefficients present for $\beta>0$. It uses no scaling hypothesis. It does **not** apply at the growing coefficients of the continuum problem.

[Checks](scripts/wilson_cell_response_checks.py) · [Data](data/wilson_cell_response_checks.json) · [Lean](UnifiedTheory/Audit/WilsonCellResponseBounds.lean)
