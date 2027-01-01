# Amplifying a Wilson trace using all seven half-period shifts

29 December 2026 · Proof for review · [Magnetic sectors](WILSON_MAGNETIC_SHIFT.md) · [Directed arithmetic](scripts/wilson_half_shift_steps.py) · [Bounds](data/wilson_half_shift_steps.json) · [Independent tests](scripts/wilson_half_shift_models.py) · [Finite algebra](UnifiedTheory/Audit/WilsonHalfShiftBounds.lean)

## 1. One ordinary trace at one length

On the periodic four-dimensional isotropic Wilson lattice use one bare coefficient on every shape. For the spatial triple $c$ take the positive gauge-projected transfer $T_c$ including **all** sectors, Perron value $\ell_c$ and $Q_c=T_c/\ell_c$. Define
$$
  U_t(c)=\operatorname{Tr} Q_c^t-1,\qquad
  D_t(c)=\log(1+U_t(c)),\qquad
  F(t,c)=\frac{\log Z(t,c)}{t\prod c_i},\qquad
  F(\infty,c)=\frac{\log\ell_c}{\prod c_i}.
$$
All lengths and clocks are integers. Use any common scalar normalization per site. The argument works with a compact gauge group and a positive, reflection-invariant one-plaquette weight with nonnegative character coefficients, subject to the transfer properties specified in §2. In particular it applies to the fundamental $SU(2)$ Wilson weight $\exp(b\operatorname{Tr}U_p/2)$, $b>0$.

**Theorem.** Let $s_0\ge 4$ be even and $a_0\ge 2$, with $r_0=s_0/a_0$ as listed. Each row is a separate implication. The only numerical input is $U_{a_0}(s_0,s_0,s_0)\le u$. With $g=G/s_0$ one obtains
$$
 \boxed{\begin{aligned}
    U_t(c)&\le e^{-g t}
       &&(t\ge 2^{16}s_0,\ s_0\le c_i\le 2t),\\
    -\log\lambda_2(Q_c)&\ge g &&(c_i\ge s_0).
 \end{aligned}}                                                     \tag{1}
$$
The trace threshold $2^{16}s_0$ can be lowered using earlier rows of the [same record](data/wilson_half_shift_steps.json). If there is no second positive eigenvalue, take the gap to be infinite.

| $r_0$ | $u$ | $G$ |
|---:|---:|---:|
| $3/2$ | .008787 | 4.23619 |
| $3/2$ | .009706 | 4.05454 |
| $3/2$ | .01050 | 3.90839 |
| $3/2$ | .02000 | 2.56616 |
| $3/2$ | .03000 | 1.34316 |
| $3/2$ | .03150 | 1.12028 |
| $3/2$ | .03160 | 1.10429 |
| $3/2$ | .03200 | 1.03848 |
| $3/2$ | .03500 | .26703 |
| $3/2$ | .03520 | .07190 |
| $3/2$ | .035214 | .01963 |
| $8/5$ | .04780 | .12753 |
| $5/3$ | .05620 | .14106 |
| $7/4$ | .06540 | .13706 |
| $9/5$ | .07050 | .02632 |
| $2$ | .07000 | 1.73719 |
| $2$ | .08000 | 1.05626 |
| $2$ | .08690 | .11142 |
| $2$ | .08698 | .03290 |

For instance at $a_0=4$ and $s_0=6$, the [original six-cube input](WILSON_TILT_EDGE.md#1-result-and-dependencies) gives a proposed lattice gap at least **$.67575$ per step on $0<b\le1.020$**. This uses the earlier graph estimates, which require review. It replaces the pressure continuation after that input. With $u=.03520$ the gap would still be at least $.01198$. One can use the [periodic-limit argument](WILSON_INFINITE_TRANSFER.md) to pass to infinite-volume correlation bounds at fixed spacing.

For $r_0=2$ it suffices to have ordinary purity
$$
              Z(2a_0,c)/Z(a_0,c)^2\ge .85277,\qquad c=(2a_0)^3 .
$$
Indeed the largest thermal probability is at least the purity and thus above $1/2$. Merging the smaller atoms shows that purity is at most $(1+U_{a_0}^2)/(1+U_{a_0})^2$, decreasing up to $U_{a_0}=1$. At $.08698$ this upper bound is below $.85277$. This improves the threshold in the [earlier entropy test](WILSON_DELAYED_ENTROPY.md). The argument uses translations, spatial reflections and shifted partition functions in addition to rectangular spectra.

## 2. The half shifts and their absolute bounds

We recall the transfer properties being used. The unnormalized torus integral is $\operatorname{Tr} T_c^t$, positive and symmetric in the four lengths. Its density $F$ is nonincreasing in each length, by the power norm inequality. The function $tF(t,c)$ is convex on the integer clocks by Hölder. Also $F(\infty,c)$ is nonincreasing in every remaining length, by passage to the limit. Spatial translations and separate coordinate reflections preserve the time transfer. A spatial translation in the last identification of two time cuts gives the trace with this unitary inserted. For the Wilson integral this follows by gluing the open slabs and permuting the cut variables, preserving Haar measure and the gauge projection. Equivalent sets of period generators in $\mathbb Z^4$ give identical integrals. These facts require the same action and normalization on the shifted quotients. The strictly positive projected kernel has a unique invariant top vector. The argument only needs one top vector invariant under the translations to subtract. See [the transfer construction](WILSON_INFINITE_TRANSFER.md) and the [shifted closing formula](WILSON_SHIFTED_TRACE_LIMIT.md). No continuum-limit hypotheses of the latter are used here.

Let $s$ be even and $3/2\le r=s/a\le 2$. Fix $q\in\{1,2,3\}$ axes of length $2s$ in a spatial triple $c$. For each such axis $i$ let $c^-$ have that side replaced by $s$, all other sides unchanged. Assume a common bound $U_{2a}(c^-)\le w_-$, available by permutation symmetry. Denote
$$
       V=U_a(c),\qquad X=U_s(c),\qquad W=U_{2a}(c).
$$
For $J$ any subset of those $q$ axes, let $R_J$ translate by $s$ in every axis of $J$. Write $P_J=\operatorname{Tr}(Q_c^a R_J)-1$, so $P_\varnothing=V$.

**Claim.** For every nonempty $J$,
$$
        |P_J|\le (1+X)^{1/r}(1+w_-)-1 .                            \tag{2}
$$

Choose $i\in J$, list it first, and suppress the last two spectators. The period generators in this plane are $(a,s)$ and $(0,2s)$, with additional spectator shifts $s$ in $J\setminus\{i\}$ on the first generator. Twice the first minus the second gives $(2a,0)$ modulo spectator periods. Retaining the first generator gives an equivalent basis since the integer change has determinant of absolute value one. Reading along $i$ now gives time $s$ on the spatial triple $\tilde c=(2a,c_2,c_3)$ with closing shift by $a$ on the new first spatial axis and $s$ on the other shifted axes. Thus
$$
       1+P_J=C(1+\tilde P),\quad
       C=\frac{\ell_{\tilde c}^s}{\ell_c^a},\quad
       |\tilde P|\le U_s(\tilde c).
$$
The important sign is **$C\ge1$**. The two four-volumes are equal and $F(\infty,\tilde c)\ge F(\infty,c)$ since $2a\le 2s$. Hence
$$
 \begin{aligned}
       |P_J|&\le C-1+C U_s(\tilde c)\\
          &=\frac{Z(2a,c^-)}{\ell_c^a}-1
            =\frac{(1+X)^{1/r}(1+U_{2a}(c^-))}
                         {(1+U_{2s}(c^-))^{1/r}}-1 .
 \end{aligned}
$$
Here $Z(s,c)=Z(2s,c^-)$ and all traces in the last expression are ordinary. This proves (2), including a possible negative sign of the excited contribution. We also have $|P_J|\le V$ directly.

## 3. What the seven inequalities buy

Group the excited eigenvalues with momentum indices odd on precisely $A\subseteq\{1,\ldots,q\}$ among the chosen axes. Denote their sum at clock $a$ by $b_A$. For these same eigenvalues at time $2a$ one has
$$
             W\le\sum_A 2^{-|A|} b_A^2 .                           \tag{3}
$$
Indeed an odd momentum index on length $2s$ is neither 0 nor $s$ because $s$ is even. Independent reflections on the axes of $A$ give at least $2^{|A|}$ distinct momentum labels for each contributing eigenvalue. Reflections preserve the parity sector. Grouping equal eigenvalues and using positivity gives (3), with the vacuum subtraction only affecting the sector of weight one. Length six with index three illustrates why $s$ even is needed in this step.

The signs obey $P_J=\sum_A(-1)^{|J\cap A|}b_A$. Invert on the binary cube. The right side of (3) becomes
$$
      4^{-q}\sum_{J,K}P_J P_K
        \prod_{i=1}^q \left(1+\tfrac12(-1)^{\mathbf1_{i\in J\triangle K}}\right).
$$
Every coefficient is positive. Given $V\le v$ and $|P_J|\le p$ for $J\ne\varnothing$, replace the empty reading by $v$ and all others by $p$. Evaluating the inverse transform at these constant values gives
$$
 \begin{aligned}
           W&\le B_q(v,p),\\
  B_q(v,p)&=\frac{(v+(2^q-1)p)^2+
                         ((3/2)^q-1)(v-p)^2}{4^q}.                 \tag{4}
 \end{aligned}
$$
This polynomial has nonnegative coefficients. At $p=0$ its coefficient on $v^2$ is $(3/8)^q$. This is the gain from using products of the shifts as well as the single shifts. All identities are on integer periods.

## 4. Doubling a chosen set of sides

Suppose a spatial triple has $f$ eligible sides equal to $s$, others fixed. Form the $f+1$ corners $c_q$ by doubling $q$ of the eligible sides, $0\le q\le f$. The choice of which $q$ is immaterial. Start with an upper bound $u$ on $U_a(c_0)$. Denote upper bounds on $(V,X,W)$ for corner $q$ by $(v_q,x_q,w_q)$. Use
$$
              (v_0,x_0,w_0)=(u,u^r,u^2).
$$
These follow from the power bound on the list of excited eigenvalues. In general $X\le V$ and $X\le V^r$. Also
$$
          X\le V^{2-r} W^{r-1}                                      \tag{5}
$$
by Hölder, using just $X=W$ if $r=2$.

At a change $q-1\to q$, monotone pressure gives $Z(a,c_q)\le Z(a,c_{q-1})^2$. Substitute $Z(s,c_q)=Z(2s,c_{q-1})$ as above to get
$$
        1+V\le (1+v_{q-1})^2 (1+X)^{1/r}.
$$
Since $X\le V$, start at $v=(1+v_{q-1})^{2r/(r-1)}-1$ and $x=\min(v,v^r)$. Repeat the following in order, any positive number of times,
$$
 \begin{aligned}
 v &\gets \min(v,(1+v_{q-1})^2(1+x)^{1/r}-1),\\
 p &\gets \min(v,(1+w_{q-1})(1+x)^{1/r}-1),\\
 w &\gets B_q(v,p),\\
 x &\gets \min(x,v^{2-r}w^{r-1}).
 \end{aligned}                                                     \tag{6}
$$
Save the three bounds $v_q,x_q,w_q$ and continue to $q+1$. Each update is valid by itself. There is no claim of convergence to a particular solution of an implicit equation.

For example, with $r=3/2$ and $u=.009706$, the first three changes give these upper bounds after 96 updates.

| $q$ | $v_q$ | $p$ | $x_q$ | $w_q$ |
|---:|---:|---:|---:|---:|
| 1 | .020781926 | .001345635 | .001877553 | .000169629 |
| 2 | .044575136 | .002645487 | .003715455 | .000309693 |
| 3 | .096621230 | .005337214 | .007548411 | .000589710 |

## 5. Covering all intermediate lengths

Hold two spectators fixed. At clock $s$ and on a spatial side $s\le M\le 2s$,
$$
  D_s(M)\le \frac{M}{2s}D_s(2s)+
                      \left(2-\frac Ms\right)D_s(s)
            \le \max\{D_s(2s),2D_s(s)\}.                           \tag{7}
$$
To see this, let $A$ be the spectator area. Subtract and add $sMA F(s,2s)$ in $D_s(M)$. The term involving $F(\infty,M)$ is bounded using $F(\infty,M)\ge F(\infty,2s)$. For the other term use convexity of $M F(s,M)$ to obtain
$$
 sMA\,[F(s,M)-F(s,2s)]
   \le (2-M/s)s^2 A [F(s,s)-F(s,2s)]
   \le (2-M/s)D_s(s).
$$
The final inequality uses the axis exchange $F(s,2s)=F(2s,s)\ge F(\infty,s)$. Thus (7) works even when $M$ is odd and no half shift is available at the target.

Fix any target $c$ with sides at least $s_0$. At stage $n$ use $s=2^n s_0$ and clip every target side to its minimum with $s$. Let $f$ be the number at $s$, including ties. At that stage take $r=r_0$ for $f=3$ and $r=2$ otherwise. Store an upper bound for $U_{s/r}$ in each of the four classes. Start with only class 3 occupied. For each occupied class perform §4.

* If all $f$ eligible sides reach $2s$, the new clock is $2a$, with bound $w_f$. This includes $f=0$.
* If only $q<f$ reach $2s$, the new clock is $s$. Use (7) successively on the other $f-q$ axes. The new bound on $U_s$ is
$$
                \exp\left(\max_{q\le j\le f}
                       2^{f-j}\log(1+x_j)\right)-1.                \tag{8}
$$
A corner with $j$ doubled sides has $f-j$ uses of the second entry of (7). Take the maximum of all bounds entering the same new class. The clock for that class is the same regardless of which case produced the bound.

## 6. An explicit infinite tail

Write $K=65536$. At a recorded step $N$ the check is that for every class the bound $u_f$ at its own clock $a$ satisfies
$$
                     K u_f < e^{-G a/s_0}.                        \tag{9}
$$
Starting from here, keep the ratio $r$ for each chosen target fixed, including through any further clipping. We explain why (9) persists using only pressure monotonicity and powers.

At clock $a$ enlarge one spatial side from $s$ to any $k\in[s,ds]$, with $d=2$ or $4$. Using $Z(a,k)\le Z(a,s)^{k/s}$ and $Z(s,k)=Z(k,s)$ as in §4 gives
$$
       1+U_a(\mathrm{new})
        \le (1+U_a(\mathrm{old}))^{k/s}(1+U_s(\mathrm{new}))^{a/s}.
$$
Thus the cost in $D_a$ is at most a factor $3d$, since $r/(r-1)\le3$. After at most three changes the bound on $U_a$ is $(1+u_f)^{(3d)^3}-1$. For $d=2$ this is at most $256 u_f$, by $(3d)^3\exp((3d)^3/K)<256$. Squaring on doubling the time gives $U_{2a}\le K u_f^2$, proving (9) at the next stage.

Given $t\ge 2^Ns_0$, choose a stage $n\ge N$ with $s\le t<2s$. Any target sides still to be reached in (1) are at most $4s$. Apply the estimate for $d=4$ once, for which $(3d)^3\exp((3d)^3/K)<K$. Now $U_a(c)\le e^{-Ga/s_0}$. Raising to time $t\ge a$ by the power bound on the excited list proves (1). A fixed spatial triple is covered for all sufficiently large $t$. Its first excited term alone gives the claimed spectral bound.

## 7. Audit and scope

~~~sh
python3 -B scripts/wilson_half_shift_steps.py
python3 -B scripts/wilson_half_shift_models.py
~~~

The first script uses Arb, recomputing every row at 160 and 256 bits with outward bounds and checking (9). The integer fields for rates are rounded down in units of $10^{-8}$. Intermediate displays are rounded up. The [finite models](data/wilson_half_shift_models.json) check the half-shift transformation against Fourier determinants for massive Gaussian fields, exact product chain counts, the positive Fourier coefficients and reflection multiplicities. The [Lean checks](UnifiedTheory/Audit/WilsonHalfShiftBounds.lean) cover finite implications. The analytical proof and the earlier graph inputs still need independent review.

If $a_0,s_0$ grow in ticks with $s_0$ bounded in physical units, (1) supplies a positive physical rate independent of the cutoff. It requires the single-box input along that same family. The proof here supplies no such weak-coupling estimate and no field construction.

