# A Wilson test using one balanced pair and the ordinary opposite cuts

31 December 2026 (New York) · Proof for review · [Slice mixtures](WILSON_SLICE_MIXTURES.md) · [Trace thresholds](WILSON_JOINT_SHIFT_MOMENTS.md) · [Moment assumptions](WILSON_SMALL_PLAQUETTE_SOURCES.md) · [Balanced weak step](WILSON_BALANCED_WEAK_STEP.md) · [Checks](scripts/check_wilson_interior_continuation.py) · [Record](data/wilson_interior_continuation.json)

## 1. The pair and the test

Take the standard four-dimensional periodic $SU(2)$ Wilson torus at bare half-trace coefficient $b\asymp\log N$, time $N$, spatial periods $2N$, $S=(2N)^3$, and $4\mid N$. Keep all electric sectors. Let $Q$ be the ordinary gauge-projected spatial transfer in Perron units, $z(t)=\mathrm{Tr}\,Q^t$, $Y(t)=\log z(t)$ and $m=N/2$. Write $dx$ for probability Haar on a slice. Use the ordinary single-slice marginal $\nu(dx)=\omega(x)\,dx$, where $\omega(x)=Q^N(x,x)/z(N)$, and put $v=\sqrt{\omega}$. Let $\rho$ be the ordinary pair law on two cuts $m$ ticks apart. The observable is
$$
        H(x,y)=\sqrt{\frac{d\rho}{d(\nu\otimes\nu)}(x,y)}
              =\frac{Q^m(x,y)}{\sqrt{z(N)}\,v(x)v(y)} .
$$
Both laws defining $H$ come from the same ordinary short ring.

Let $B_g$ be a **single** Wilson step with all three temporal coefficients $g$, the ordinary spatial half weights and the same Perron normalization as $Q$. Thus $B_b=Q$. Define $\pi_g$ by multiplying $B_g(x,y)\,dx\,dy$ by $f_g(x) f_g(y)$ so that both marginals are $\nu$. This is exactly the entropy optimizer for this one pair by the [two-variable scaling proof](WILSON_SLICE_MIXTURES.md#4-a-pair-inequality-and-the-thermal-entropy). Define the scalar
$$
     F(g)=\int H\,d\pi_g-\int H\,d(\nu\otimes\nu).
$$
The pair scaling is done separately from the ordinary ring. At zero the kernel is rank one so $\pi_0=\nu\otimes\nu$. In particular $F(0)=0$.

**Upper endpoint.** Assume $Y(N/4)=O(1)$, with constants allowed to depend on a fixed physical reference index throughout. Let $g=b-y$. Uniformly for $0\le y\le y_N$ we obtain
$$
 \boxed{\displaystyle
    F(b-y)=\frac{z(m)-\langle v,Q^m v\rangle_{dx}}{\sqrt{z(N)}}+o(1)
        \ \ge\sqrt{\frac{z(N)-1}{z(N)}}-o(1).}                    \tag{1}
$$
**Strongest range.** Using the finite diagonal Wilson transfer and the small transverse difference bound, [§§7–8](#7-stronger-endpoint-estimate-by-changing-the-spatial-half-weights) give $y_N=c_* b\sqrt{\log N/S}$ with an absolute $c_*>0$ and $O(N^{-1/24})$ error. This only uses the pressure input above beyond the finite Wilson estimates. Balancing allows a compensating spatial coefficient change.

Two alternative ranges follow by simpler entropy estimates.

* With the ordinary finite transfer and spatial crossing estimates alone beyond this pressure input, use $y_N=o(b\log N/S)$.
* If the [signed source assumption](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated) holds on one ordinary layer with exponent $0\le\gamma\le2$, use $y_N=o(b^{\gamma/2}\sqrt{\log N/S})$. One choice is $b^{\gamma/2}(\log N)^{1/4}/\sqrt S$. The source on one layer suffices. The proof of (1) needs no two-layer Gaussian approximation or opposite-slab assumption.

A single upper bound on $F$ at **any** point in the indicated final interval now suffices for a trace test. For each first-column allowance the conclusion is eventual $z(N)-1\le u$. The rates in the last column use the [joint shifted moment result](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications).

| Assumed mesh $\limsup F(b-y)$ | $u$ | Uniform gap lower bound for $c_i\ge4N$ |
|---|---|---|
| $.30598$ | $.10330$ | $.02726/N$ |
| $.30585$ | $.10320$ | $.08376/N$ |
| $.30151$ | $.10000$ | $.25705/N$ |
| $.29789$ | $.097382$ | $.41542/N$ |

Each displayed allowance $a$ satisfies $a^2(1+u)<u$. In particular, when a lower cutoff $g_*$ is available with $F(g_*)=o(1)$, it suffices to bound the signed change of $F$ between $g_*$ and $b-y$ by the same allowance in the mesh upper limit. Section 5 expresses that change using one marked pair. **The bound through the interior remains open.**

## 2. A bounded quantity controlling the unbounded observable

Write $P_g$ for the Markov operator of $\pi_g$ in $L^2(\nu)$. It is self-adjoint, positive in operator order by the transfer factorization, a contraction by conditional Jensen, and fixes the constants. The kernel $H$ on this space is unitarily equivalent to $Q^m/\sqrt{z(N)}$ via multiplication by $v$. Its Hilbert–Schmidt norm is one. Its operator square has kernel
$$
           J(x,y)=\frac{Q^N(x,y)}{z(N)v(x)v(y)},\qquad
                     J(x,x)=1,\qquad 0\le J(x,y)\le1 .
$$
Indeed the last inequality is Cauchy–Schwarz applied to the unit rows $H(x,\cdot)$ and $H(y,\cdot)$.

Let $q_i>0$ and $h_i$ be the positive eigenvalues and corresponding orthonormal eigenfunctions of $Q$. The functions $\phi_i=h_i/v$ are orthonormal in $L^2(\nu)$. Set $c_i=1-\langle\phi_i,P_g\phi_i\rangle_\nu\in[0,1]$. Trace identities on the positive spectrum give
$$
 \begin{aligned}
    d_g&=\mathbb E_{\pi_g}(1-J)=z(N)^{-1}\sum_i q_i^N c_i,\\
    \frac{z(m)}{\sqrt{z(N)}}-\mathbb E_{\pi_g}H
          &=z(N)^{-1/2}\sum_i q_i^m c_i
          \le z(N/4)^{2/3} z(N)^{-1/6}d_g^{1/3}.                 \tag{2}
 \end{aligned}
$$
For the last estimate use $m=(2/3)(N/4)+(1/3)N$ and Hölder. These trace formulas also follow by integrating the spectral expansions, dominated in absolute value by the geometric mean of the two kernel diagonals. In particular $0\le F(g)$ since $P_g$ dominates projection onto constants and $H$ is positive in operator order. Nothing here gives a sign for $F'(g)$.

Under $Y(N/4)=O(1)$ we only need $d_g=o(1)$ for (1). In fact the independent term of $F$ equals $\langle v,Q^m v\rangle/\sqrt{z(N)}\le1/\sqrt{z(N)}$. Also
$$
               z(m)-1=\sum_{i>0}q_i^m\ge\sqrt{z(N)-1},
$$
where index zero denotes the Perron eigenvalue. This proves the stated implication from (2).

For use at other strengths the diagonal of $H$ has a uniform moment,
$$
     \int H(x,x)^{3/2}\,d\nu(x)
                 \le z(N)^{-1/4}z(N/4).                           \tag{3}
$$
Use the same interpolation on the spectral sums at $x$, with weights $|h_i(x)|^2$. In particular the expectation of $H$ under any coupling of $\nu$ with itself is uniformly integrable by $H(x,y)\le\sqrt{H(x,x)H(y,y)}$.

## 3. Entropy of the marked pair relative to a one-step measure

Include the temporal links in the marked step whenever taking moments of the plaquette action. Let $R$ be the positive measure given by the ordinary Wilson step with factors $v(x)v(y)$ and normalization by the ordinary Perron root. Its endpoint law is $v(x)Q(x,y)v(y)\,dx\,dy$ and its total mass is at most one. Relative entropies to this subprobability use $D(P\Vert R)=\int\log(dP/dR)\,dP$. We have
$$
  \int (1-J)\,dR=\langle v,Qv\rangle-\frac{z(N+1)}{z(N)}
       \le 1-\frac{z(N+1)}{z(N)}=O(1/N).                          \tag{4}
$$
Indeed $\sum q_i^N(1-q_i)\le\sum q_i^N(-\log q_i)\le C z(N/2)/N$. Thus for a probability $P$ on this step, the entropy variational inequality at $s=\log N$ gives
$$
       (\log N)\,\mathbb E_P(1-J)
            \le D(P\Vert R)+\log\int e^{s(1-J)}\,dR
            \le D(P\Vert R)+C .                                   \tag{5}
$$
The bound follows from $e^{s u}\le1+(N-1)u$ for $0\le u\le1$ and (4).

Use $V=\sum_{f}(W_f-w)$ over the $3S$ temporal plaquettes of the step, with $w$ any common number. Lift $\pi_g$ using its actual conditional temporal links at $g$, calling the result $\Pi_g$. Its density relative to $R$ is $e^{-yV}$ multiplied by a factor at each end. Thus $\Pi_g$ minimizes $D(P\Vert R)+y\mathbb E_P V$ subject to the two prescribed marginals, by the relative entropy identity.

Let $\Pi_*$ be the actual one-step law on the unmodified time-$N$ ring, including its temporal links. It has the required two marginals. Its density relative to $R$ is $Q^{N-1}(x,y)/(z(N)v(x)v(y))$. The diagonal estimate for $Q^{N-1}$ and Jensen in $\nu$ yield
$$
   0\le D(\Pi_*\Vert R)\le Y(N-1)-Y(N)=O(1/N).                     \tag{6}
$$
The last step again uses $z(N/2)=O(1)$ and the scalar bound on $q^{N-1}(1-q)$. Comparing the optimizer to this trial law, then applying the entropy inequality to $-2yV$ at $\Pi_g$, gives
$$
     D(\Pi_g\Vert R)\le
       2D(\Pi_*\Vert R)+2y\,\mathbb E_{\Pi_*}V
                       +\log\int e^{-2yV}\,dR .                    \tag{7}
$$
At $b$ the optimizer and the ordinary one-step law can differ. Equation (6) also gives $D(\Pi_*\Vert\Pi_b)\le C/N$ by the relative entropy identity.

## 4. Controlling the exponential moment on the ordinary short ring

We reduce the last term of (7) to the same $N$-period lattice even when $m$ is even. Put $v_t=\sqrt{Q^t(x,x)/z(t)}$. For $r\ge1$ with $2r<N$, the pointwise bound
$$
             v\le \sqrt{z(N-2r)/z(N)}\ Q^r v_{N-2r}                \tag{8}
$$
follows from the triangle inequality for the vector with components $q_i^{(N-2r)/2}h_i$ integrated against the nonnegative kernel $Q^r$. After integration these components are $q_i^{N/2}h_i$. Truncate first to a finite set of indices and use the full diagonal as majorant.

Let $M_t$ be $Q$ with weight $e^{tV}$ inserted before integrating the temporal links. Apply (8) at the two ends with $r=N/4$ and $r'=N/4-1$ respectively. All scalar factors are bounded. By the Hilbert–Schmidt inequality and symmetry of $M_t$,
$$
 \begin{aligned}
  \int e^{tV}dR &\le C\|Q^r M_t Q^{r'}\|_2\\
         &= C\left[\operatorname{Tr}(M_t Q^{2r} M_t Q^{2r'})\right]^{1/2}
          \le C z(N)^{1/2}
                         \left(\mathbb E_{\Pi_*}e^{2tV}\right)^{1/2}.  \tag{9}
 \end{aligned}
$$
The two marked slots and the two intervening arcs have total time $2+2r+2r'=N$. The last inequality uses Cauchy–Schwarz on this ordinary ring and time translation. The two marks may be dependent.

For the first alternative range in §1 take $w=1$, so $V\le0$. The [one-tick crossing inequality (4)](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) applies with time as transfer axis on the ordinary lattice. Writing $d_e$ for the real four-dimensional quaternion chord of one temporal plaquette in the common frames, one has $-V=\sum_e |d_e|^2/2$ and
$$
  \mathbb E_{\Pi_*}\exp\Big(\sum_e a_e\cdot d_e\Big)
                \le\exp\Big(\sum_e|a_e|^2/(2b)\Big).
$$
Integrate independent standard four-dimensional Gaussian vectors multiplied by $\sqrt{4y}$ as $a_e$. This gives
$$
    \mathbb E_{\Pi_*} e^{-4yV}\le(1-4y/b)^{-6S}
                            \quad (0\le4y<b).
$$
For $y\le b/8$, (7)–(9) therefore give $D(\Pi_g\Vert R)\le C+C S y/b$.

For the second alternative range take the deterministic center $w$ of the assumed layer estimate
$$
          \log\mathbb E_{\Pi_*} e^{tV}
                 \le C+C S t^2/b^\gamma\qquad (|t|\le c_0).        \tag{10}
$$
It suffices to have [the signed source bound](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) with bounded reference curvature for $\gamma=0$, or [the small-source hypotheses](WILSON_SMALL_PLAQUETTE_SOURCES.md#3-arbitrary-weak-sources-on-the-two-rectangles) for $\gamma=2$. Jensen at $2y$ bounds the linear term of (7) and (9) uses (10) at $-4y$. Consequently $D(\Pi_g\Vert R)\le C+C S y^2/b^\gamma$ whenever $4y\le c_0$.

In these two alternative ranges of §1 the entropy is $o(\log N)$ uniformly. Apply (5) with $P=\Pi_g$, then (2), to prove (1).

## 5. The remaining signed change of one balanced pair

For each $g$, define the mean of the marked action given its first endpoint by $s_g(x)=\mathbb E_{\Pi_g}[V\mid x]$. Solve in $L^2(\nu)$
$$
                  (I+P_g)u_g=s_g .
$$
This has a unique solution since $P_g$ is positive in operator order. The residual $V-u_g(x)-u_g(y)$ has conditional mean zero given either endpoint, by exchange symmetry.

In fact the balancing functions are continuously differentiable in $g$ at the fixed mesh. Write them as exponentials of continuous potentials. The marginal equation in logs is a smooth map on the real continuous functions on the compact slice, with potential derivative $I+P_g$ at the solution. The operator $P_g$ is compact there by its continuous kernel, and it has no eigenvalue $-1$ by positivity in $L^2(\nu)$. The Fredholm alternative and the implicit function theorem give the assertion, using uniqueness of the balancing potential and one-sided derivatives at the boundaries. The fixed amplitude contributed by a change of center $w$ can be absorbed into the potentials. Differentiating the two marginal constraints gives the derivative $-u_g$ of each potential for the centered exponential convention. This proves the exact formula
$$
   F(b-y)-F(g_*)=
    \int_{g_*}^{b-y}
        \mathbb E_{\Pi_g}\left[
           H(x,y')\{V-u_g(x)-u_g(y')\}
                         \right]\,dg .                              \tag{11}
$$
Inside the expectation $y'$ is the second cut. The observable $H$ is taken from the ordinary opposite pair throughout. This identity removes every additive function of a single endpoint from the interaction score. It gives no estimate of its remaining covariance at intermediate $g$.

For each allowance in §1 use $g_*=0$ or a cutoff with $F(g_*)=o(1)$. An upper limit on the right of (11) at that allowance would yield the stated trace bound, hence the corresponding conditional physical mass bound by the [common-coefficient, sector, sampling and reconstruction argument](WILSON_JOINT_SHIFT_MOMENTS.md#5-certified-propagation-and-thresholds) at $N/D_{\rm mesh}\to P_*>0$ for every sufficiently large fixed reference, with refinement first. The upper-end comparison does not bound that interior integral or construct the continuum theory.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_interior_continuation.py | diff -u data/wilson_interior_continuation.json -
~~~

The replay verifies the four strict threshold comparisons with rational arithmetic. Small positive matrices with a latent action are used to test the balancing equation, the derivative by finite differences, the entropy trial, the diagonal interpolation and the two unequal ordinary arcs in the moment comparison. The additional checks cover the alternating grid, the endpoint factors and the powers in (12). These are numerical diagnostics for finite identities. They do not supply a Wilson measurement.

## 7. Stronger endpoint estimate by changing the spatial half weights

The marginal constraint allows the temporal coefficient change to be paired with an **opposite** spatial coefficient change. This removes the scalar susceptibility assumption entirely. Retain the setting of §1 including $Y(N/4)=O(1)$. Use the finite diagonal Wilson transfer and the [small transverse difference bound (1)](WILSON_SMALL_PLAQUETTE_SOURCES.md#1-a-finite-bound-from-a-different-extension-of-a-loop). For an absolute constant $c_*>0$, the stronger conclusion is
$$
 \boxed{
    0\le y\le c_* b\sqrt{\log N/S}
       \quad\Longrightarrow\quad
    d_{b-y}=O(N^{-1/8}),\qquad
    F(b-y)=\frac{z(m)-\langle v,Q^m v\rangle}{\sqrt{z(N)}}
                              +O(N^{-1/24}) .}                    \tag{12}
$$
In particular (1) holds on this larger interval. The argument uses neither (10) nor a slab comparison. The constants in the two error terms can depend on the physical reference index.

For a slice $x$, let $A(x)$ be the sum of its $3S$ spatial plaquette half-traces. On a step with cuts $x,x'$ and temporal links define
$$
        U=\sum_{\rm temporal} W_f-\tfrac12(A(x)+A(x')) .
$$
Let $L_t$ be the transfer $Q$ with $e^{tU}$ inserted before integrating the temporal links. This is exactly the transfer at temporal coefficient $b+t$ and spatial coefficient $b-t$, still divided by the **original** Perron root. The same identity holds with prices $1-W_f$ in the negative action because there are equally many faces of the two types. The density of $\Pi_{b-y}$ with respect to $R$ thus has the form
$$
           s(x)s(x') e^{-yU}                                     \tag{13}
$$
for a continuous positive $s$. The new spatial action is a product of two endpoint factors, absorbed exactly by balancing.

**Operator estimate.** There are absolute $C_0,c_0>0$ such that
$$
      \log\|L_t\|_{\rm op}\le Y(N)/N+C_0 S t^2/b^2
                                  \qquad (|t|\le c_0 b).           \tag{14}
$$
To see this take the cube of side $n=2N$ on precisely the spatial Hilbert space of §1. Denote by $S_{ij}$ the sum of half-traces of orientation $ij$ on that cube and put
$$
          D=(S_{01}-S_{12})+(S_{02}-S_{23})+(S_{03}-S_{31}).
$$
Here zero denotes time. Directly,
$$
 \mathrm{Tr}\, L_t^n=z(n)\,\mathbb E_{n^4}e^{tD}.
$$
For a difference of two orientations sharing one direction, use the [two changes of clock](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#2-comparing-uniform-orientations) with the small transverse bound in place of its all-strength version. The **only** final partition ratio required is
$$
   R_n=\frac{Z(n/2,2n,n,n)}{Z(n,n,n,n)} .
$$
For clarity, the following details check this use for $8\mid n$.

* For $S_{ik}-S_{jk}$ use the difference of the averages of the four incident faces at a vertex in each indicated plane. Its sum is unchanged. The reading is even under ordinary coordinate reflections and odd under interchanging $i,j$. By Hölder thin to the grid generated by $B(e_i+e_j),B(e_i-e_j)$ and $B$ times the other two axes, with $B=2$. All $2B^4$ translates give equal integrals, with the coefficient multiplied by $2B^4$.
* In $u=(x_i+x_j)/2,\ v'=(x_i-x_j)/2$ the original periods are $(n/2,n/2)$ and $(0,n)$. Use the [diagonal wall identity (A4)–(A5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights). There are $n/(2B)$ rows in $u$, an even number, centered at multiples of $B$. Their walls have integer $u$ and the reading extends only $1/2$ in $u$. Trace Hölder with the closing unitary replaces each row by its alternating repetitions with its adjoint. Indeed the even Schatten power is the trace of a power of the row times its adjoint. Reflection in $u$ negates the reading and keeps $v'$ fixed. This leaves the unshifted periods $(n/2,0),(0,n)$ in these coordinates, with signs $(-1)^{u/B}$.
* Separate the two orientations by Cauchy–Schwarz on the unnormalized integral, doubling strengths. For $ik$, read rows in $x_i$ with the closing shift $n/2$ in $x_j$. On row $x_i=j_0 B$, the marked positions in $x_j$ are $(j_0+2r)B$ modulo $2n$, with sign $(-1)^{j_0+r}$. A second trace Hölder repeats the chosen row and its reflection. The reading is even under this reflection, so the same alternating transverse pattern occurs in every repeated row. The closed row of width two contains the full support. A face touching an outer wall uses its slice variables inside the row kernel, which is legitimate since those variables are retained. For $jk$ read $x_j$ instead. Both results use ordinary periods $(n/2,2n,n,n)$ up to permutation.
* In each ordinary rectangle the alternating axis is absent from its marked orientation. Pair consecutive opposite signs there and telescope each difference in $2B$ unit steps. Each face occurs with bounded multiplicity after expanding the four incident faces. The coefficients for the transverse bound are at most $C|t|$, with square sum at most $C n^4t^2$. This gives log moment at most $\log R_n+C n^4 t^2/b^2$ for the original difference. All powers on the unnormalized final integrals add to one.

Hölder on the three pairs at strength $3t$ now gives this same bound with enlarged $C$ and reduced $c_0$ for $D$. By norm monotonicity of the ordinary transfer along the side of length $2n$,
$$
 z(n)R_n
    \le z(n)\frac{Z(n/2,n,n,n)^2}{Z(n,n,n,n)}
    =z(N)^2 .
$$
The operator $L_t$ is self-adjoint and $n$ is even, so $\|L_t\|_{\rm op}^n\le\operatorname{Tr}L_t^n$. Taking the $n$th root proves (14).

In particular $\int e^{tU}\,dR=\langle v,L_t v\rangle\le\|L_t\|_{\rm op}$. Also $\mathbb E_{\Pi_*}e^{tU}\le\|L_t\|_{\rm op} z(N-1)/z(N)$ by tracing against $Q^{N-1}$. Equation (7) holds with $U$ in place of $V$ by (13). Thus (6), Jensen at $2y$ and (14) give $D(\Pi_{b-y}\Vert R)\le C/N+C S y^2/b^2$ for $2y\le c_0b$. This proves (1) for $y_N=o(b\sqrt{\log N/S})$. We next obtain the fixed multiple and a power rate.

## 8. Controlling the two balancing factors

Fix $c_*$ with $C_0c_*^2\le1/32$. Throughout (12), (14) gives $\|L_y\|_{\rm op}\le C N^{1/32}$ and $\|L_{-2y}\|_{\rm op}\le C N^{1/8}$. Let $E=\{s>N^{5/32}\}$ and $a=\nu(E)$. Write $R_X$ for the first endpoint marginal. By (6) and Pinsker, $R_X(E)\ge a-C N^{-1/2}$, where one adds the missing mass of $R$ at a new point and gives that point zero mass in $\Pi_*$. By operator positivity of $Q$ and $R(1)\le1$,
$$
              R(E\times E)\ge R_X(E)^2 .
$$
Here the temporal links are unrestricted. If $a\ge 2C N^{-1/2}$ this yields $R(E\times E)\ge a^2/4$. By (13), Cauchy–Schwarz on that set and (14),
$$
 \begin{aligned}
      a &\ge \Pi_{b-y}(E\times E)
       \ge N^{5/16}\frac{R(E\times E)^2}
                    {\int_{E\times E} e^{yU}\,dR}\\
        &\ge N^{5/16}\frac{a^4/16}
                    {\|L_y\|_{\rm op}\|\mathbf 1_E v\|_2^2}
         \ge c N^{9/32}a^3 .
 \end{aligned}
$$
This gives $a=O(N^{-9/64})$ in both cases. On the complement of the two exceptional endpoint events use (13), (4) and $(1-J)^2\le1-J$ to obtain
$$
   d_{b-y}\le 2a+N^{5/16}
          \left(\int(1-J)^2\,dR\right)^{1/2}
          \left(\int e^{-2yU}\,dR\right)^{1/2}
         \le 2a+C N^{5/16-1/2+1/16}
         =O(N^{-1/8}).
$$
Equation (2) proves (12). The width still vanishes in lattice coupling units. Controlling the signed change (11) between the weak range and this final interval remains necessary for this route.
