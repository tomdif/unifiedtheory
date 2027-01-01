# An upper bound on Wilson pressure from two successive transfers

27 December 2026 (New York) · Proof for review · [Arb replay](scripts/wilson_nested_pressure.py) · [Record](data/wilson_nested_pressure.json) · [Finite Lean checks](UnifiedTheory/Audit/WilsonNestedPressure.lean)

## 1. The pressure difference

Let $\ell(a,b)$ be the top eigenvalue on $6^3$ of the gauge-projected Wilson transfer for $SU(2)$ with spatial exponent $a\tau$ and temporal exponent $b\tau$, $\tau=\operatorname{Tr}/2$. Normalize only the temporal faces by dividing each by $Z(b)=2I_1(b)/b$. Use
$$
 B=1.020,\quad R=1.02055,\quad A=1.28,\quad L=648,\qquad
 q=c_1(B),\quad c_j(t)=I_{j+1}(t)/I_1(t).
$$
For $B\le a,b\le R$ we get
$$
 \boxed{\displaystyle
 \log\ell(A,b)-\log\ell(a,b)
 \le L\log\frac{Z(A)}{Z(a)}+7.371806 .}                         \tag{1}
$$
The upper endpoint $A$ is used **only for a pressure estimate**. No spectral gap at $A$ is inferred. The unrounded comparison gives
$$
 \frac{\log\ell(A,b)-\log\ell(a,b)}{L(A-a)}-q
          \le .071994549 .                                      \tag{2}
$$
For (2) replace $a$ by $R$ in the divided upper bound using convexity of $\log Z$ and positivity of the extra term. The pressure argument does not use an estimate on an excited eigenvalue. [The application](WILSON_PRESSURE_RESPONSE.md) adds one excited-state energy cost to (2).

## 2. Normalize in the lower dimension first

Write $\mathcal Z_d(S)$ for the partition on the periodic box of side six in $d$ dimensions, all plaquettes divided by $Z(S)$, and $\mu$ for its normalized spatial probability. Use the integral operator $H_d(S,T)$ on $L^2(\mu)$ with [open gauge-projected kernel](WILSON_ALTERNATING_LINKS.md#1-scope-of-the-improvement) $D$ at electric coefficient $T$. It is positive, with uniform-electric term the projection onto constants. Moving $\mu^{1/2}$ to both sides of the kernel in Haar space gives
$$
 \ell(S,T)=Z(S)^L\mathcal Z_3(S)\|H_3(S,T)\|,\quad
 \mathcal Z_3(S)=\mathcal Z_2(S)^6\operatorname{Tr}H_2(S,S)^6.       \tag{3}
$$
The second identity follows by taking one of the three spatial directions as time. For that trace $\operatorname{Tr}H^6\le(\operatorname{Tr}H^2)^3$. The ordinary two-dimensional calculation gives
$$
 1\le\mathcal Z_2(S)=\sum_{j\ge0}c_j(S)^{36}
 \le 1+c_1(S)^{36}/[1-(S/6)^{36}]\qquad(S\le A).
$$
For instance, on a spatial circle the gauge-invariant basis consists of the characters of the total holonomy. One normalized time step has eigenvalues $c_j^6$ by convolution over the six links. For $j\ge2$, $I_{j+1}/I_j\le S/(2j+2)\le S/6$.

For a lower bound use the constant trial vector and keep only degree zero and the single fundamental squares in the feature expansion. The square features $\chi_1(U_p)$ are unit Haar vectors in distinct degree spaces. By [deleted-face reflection](WILSON_THERMAL_SLOPES.md#2-a-vacuum-pressure-estimate-with-a-deleted-face), equally in dimensions two and three, $\mathbb E_\mu\chi_1(U_p)\ge2q$ for spatial coefficient at least $B$. Consequently
$$
 \log\ell(a,b)-L\log Z(a)\ge
     6\log(1+36\cdot4q^6)+\log(1+648\cdot4q^6)>.624017064.       \tag{4}
$$
This uses $\operatorname{Tr}H_2^6\ge\|H_2\|^6$. For the upper bound $\ell(A,b)\le\ell(A,R)$ by monotonicity in the electric coefficient of every multiplier in the positive expansion.

For $d=2,3$ define
$$
 Y_0=\int D\,d\mu^{\otimes2},\qquad
 Y_1=\frac{\int D^2\,d\mu^{\otimes2}}{Y_0},\qquad
 \log\|H_d\|_{\rm HS}=\tfrac12(\log Y_0+\log Y_1).                  \tag{5}
$$
In particular $Y_1$ is an expectation under **one** open slab. For $Y_0$ the two slices are independent. We bound the log of each separately. The table gives upper bounds, with $\lambda$ the radial dilation of §3 and $s,t$ the final straight and turn prices.

| $d$ | $S$ | $T$ | Factor | $\lambda$ | $s$ | $t$ | Log upper bound |
|---:|---:|---:|---|---:|---:|---:|---:|
| 2 | 1.28 | 1.28 | $Y_0$ | 1.022 | .192208694 | .203656798 | .280436922 |
| 2 | 1.28 | 1.28 | $Y_1$ | 1.016 | .198310660 | .218888520 | .379808795 |
| 3 | 1.28 | 1.02055 | $Y_0$ | 1.012 | .173947291 | .187977798 | 5.270412528 |
| 3 | 1.28 | 1.02055 | $Y_1$ | 1.009 | .183027743 | .193942958 | 6.759759177 |

The logarithms use the full interval values before rounding the walk prices. Thus $\log\|H_2\|_{\rm HS}\le.330122858$ and $\log\|H_3\|_{\rm HS}\le6.015085852$. In (3) the two-dimensional log partition is at most $153219\cdot10^{-24}$. Using the unrounded values gives $\log\ell(A,R)-L\log Z(A)\le7.995823000$. Subtract (4).

## 3. Local prices on the slab

For clarity we specify all changes to the [link dilation](WILSON_LINK_DILATION.md#3-decoupling-all-active-links). Expand the observed $D$ in a real gauge-invariant Haar basis $\Psi_{k,i}$ of joint link degrees $k$. For $Y_1$ retain the other kernel in the density via temporal Haar links, and for $Y_0$ use no temporal interaction. Each degree term is nonnegative by the sum of squares in the open representation, or directly by independence for $Y_0$. Let $F$ be the occupied spatial links, $n_m$ the number of spatial faces meeting $m$ distinct members of $F$. Both copies of each member are active. Set $D_0=2(d-1)$. Thus $\sum m n_m=D_0|F|$.

Decouple the active variables by the Gaussian identity of the dilation, then replace each degree matrix integral by a direction matrix, a radial factor and the enlarged constant integral. The squared radial supremum is
$$
 D_j^*=\sup_{r\ge0}\left(\lambda I_{j+1}(r)/I_1(\lambda r)\right)^2.
$$
The two matched copies cost this **one** squared supremum. Bound the basis sum by $M_k=\sup_X\sum_i|\Psi_{k,i}(X)|^2$ by Cauchy–Schwarz. After taking this absolute bound, reintroduce the Haar links. For spatial faces let $(B_m,C_m)$ be the enlarged coefficient and log constant of [§3 of the dilation](WILSON_LINK_DILATION.md#3-decoupling-all-active-links) using base $S$, dilation $\lambda$ and split parameters $(2.27,2.78)$ at $m=3$, $(1,2.68)$ at $m=4$. On each active temporal face in $Y_1$ use $(T\lambda^2,T(\lambda^2-1))$.

To compute the costs $q_m$ including $C_m$, successively increase spatial coefficients of type at least $m$ from $B_{m-1}$ to $B_m$ for $m=1,\ldots,4$ with $B_0=S$. After stage two raise the active temporal ones from $T$ to $T\lambda^2$ in $Y_1$. Use four equal panels per increase and take the uniform mean upper bound at the coefficient caps of the right endpoint. A spatial cost includes every increase through its type. Denote the temporal cost including its constant by $q_T$ and take $q_T=0$ for $Y_0$.

Here are the mean bounds for this interpolation. Use the [one-link field argument, equations (3)–(5)](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field), allowing arbitrary coefficients from zero up to the two caps $x,y$ on a slab. For $Y_0$ put $y=0$ and omit the temporal target. After deleting the target, no other face contains two of its links. The bounds on field length $H$ and the expectation $D_*$ of $h c_1(h)$ are

| Target | Side | $H$ | $D_*$ |
|---|---|---|---|
| spatial | all | $(D_0-1)x+y$ | $(D_0-1)x m_s+y m_t$ |
| temporal | spatial | $D_0 x$ | $D_0 x m_s$ |
| temporal | temporal | $(D_0+1)y$ | $(D_0+1)y m_t$ |

Each spatial link sees only one slab. For example on a temporal target none of the remaining staples of the spatial sides is temporal. The link identity follows by conditional integration and the fact that every deleted law belongs to the same class.

For the coefficient cap $z$ of the target itself use
$$
 v_j=.07458(j+1)^2c_j(z)\big(c_j(H)/c_1(H)\big)^4,\quad
 V=\sum_{j=1}^{37}v_j,\quad W=\sum_{j=1}^{37}v_j s_j(z)+3\cdot39^3(z/4)^{38},
 \quad s_j(z)=j/z+I_{j+2}(z)/I_{j+1}(z).
$$
Starting at one, apply $m'=(c_1(z)+\langle W D_*\rangle)/(1+\langle V D_*\rangle)$ simultaneously 24 times, averaging the four sides. The verifier checks $H^2<40$ and the Bernstein inequality at that cutoff. For these enlarged caps the sign test needs care. In the expansion of $(\tau-m')e^{z\tau}$ the nonconstant signs require only $m'\le s_j(z)$. We check $m'<s_1(z)$ and $m'<1<2/z$ at **every** step, including the first. The tail estimate uses $z>1$ and the majorant ratio below $2/3$ as before. This justifies the means even at caps where $s_1(z)<1$.

## 4. A walk bound without a length cutoff

Put
$$
 E=\exp(q_T+2D_0 q_1),\qquad (f,g,h)=
 \big(\exp(2(q_m-mq_1))\big)_{m=2,3,4},\qquad
 W_0=E c_1(T)D_1^* .
$$
Here and below radial suprema may use the specified upper estimates consistently in all formulas. The degree term of §3 is at most
$$
               M_k f^{n_2}g^{n_3}h^{n_4}
                    \prod_{e\in F} E c_{k_e}(T)D_{k_e}^* .
$$
Use the [Haar pairing argument](WILSON_ALTERNATING_LINKS.md#4-passing-from-the-two-slices-to-walks) with its labelled strands. At a vertex receiving $2m$ ends the paired Haar factor is $1/(m+1)!$, and no two ends on the same incident link may be paired. The edge dimension and the labelling factorial together give $(j+1)!$. The circuit trace estimate is $4$ per word. Thus after taking out $W_0^{\sum k_e}$ and assigning the powers of two to vertices the remaining factors are
$$
 D(m)=2^m/(m+1)!,\qquad
 \frac{(j+1)!E c_j(T)D_j^*}{(2W_0)^j}\le K^{j-1}\quad (j\ge1).
$$

For $j\le6$ use [the unique radial maximum](WILSON_LINK_DILATION.md#5-radial-and-repeat-estimates), with derivative sign $I_{j+2}(r)/I_{j+1}(r)+j/r-\lambda c_1(\lambda r)$. Bisect 48 times on $[1,128]$, bounding the numerator at the right endpoint and the denominator at the left. Starting at $j=7$ use the shifted-contour bound
$$
 D_j^*\le x v^j,\qquad
 v=(\lambda-\sqrt{\lambda^2-1})^2,\qquad
 x=\lambda^2 v\left(\frac{I_0(y)}{I_1(y)}\right)^2,\quad
 y=\lambda\sqrt{63/(\lambda^2-1)}.
$$
It suffices to include the resulting bound at seven and impose $K>Tv/(4W_0)$, by $c_{j+1}(T)/c_j(T)\le T/(2j+4)$. The entry at one is the identity with the same chosen radial upper bound in $W_0$.

Take $F_*=f^{d-1}$ and $a_*\ge\max(1,\sqrt{g/f^{3/2}},(h/f^2)^{1/4})$. Since $f>1$, the face terms cost at most $F_*^{|F|}a_*^{2n_3+4n_4}$. The last exponent counts corners of the three- and four-side faces. Their number at a vertex using $z$ distinct links is no more than $c(z)$, the maximal number of perpendicular pairs. For $z=2,\ldots,2d$ these numbers are $(1,2,4)$ at $d=2$ and $(1,3,5,8,12)$ at $d=3$. Each pair of signed directions at one vertex determines the face. A vertex with one visit has no such corner if the walk goes straight.

Assign half of each link's log price to each end. For $m\ge2$, $2\le z\le\min(2d,2m)$ require
$$
 D(m)(K/F_*)^{m-z/2}a_*^{c(z)}\le p^m,\qquad p\ge1.
$$
The verifier takes the maximum root through 20 and checks $2K/(22F_*)<p$ for all higher orders by the ratio. A visit therefore costs at most $s=W_0 F_* p$ for a straight step and $t=W_0 F_*\max(p,a_*)$ for a turn. This includes intersections between different walks. Once this substitution has been made there are no residual restrictions on the list except cyclic nonreversal separately within each word.

Let $J$ be the matrix on directed bonds with transition prices $s,t$, zero on reversal. Both tests in each dimension have $s+2(d-1)t<1$. Root and orient the words, dividing by $2n$ for length $n$ even for periodic words, because the traversals were labelled. Divide the ordered list by the factorial of its size. As in the cited Haar count the link labellings are already included in the edge price. Exponentiating the sum over individual words gives
$$
        \log Y_i\le 2\sum_{n\ge1}\operatorname{Tr}J^n/n
                    =-2\log\det(I-J).                              \tag{6}
$$
All lengths, windings and repetitions are included.

## 5. The determinant calculation

For a Fourier character on the torus write $z_j$ for its phase in direction $j$ and $\lambda_j=z_j+z_j^{-1}$. In opposite pairs let $D$ be the diagonal matrix of the phases and their inverses, $P$ the reversal. The Fourier block of $I-J$ is, up to switching the order of the transition and phase matrices,
$$
           I-[(s-t)I-tP]D-t\mathbf1\mathbf1^\top D .
$$
Before the rank-one correction its blocks have determinant $d_j=1-(s-t)\lambda_j+s^2-2st$. The contraction of the adjugate with the two vectors from the correction is $\lambda_j-2s$. Thus (6) uses one factor
$$
         \left(\prod_j d_j\right)\left(1-t\sum_j
                                 \frac{\lambda_j-2s}{d_j}\right)
$$
for each tuple from the multiset $(2,1,-1,-2,-1,1)^d$. The determinant and individual denominators are checked positive in every case.

~~~sh
python3 -B scripts/wilson_nested_pressure.py
~~~

The verifier compares 160- and 256-bit calculations with outward integer rounding. The 16 Lean checks are finite algebraic steps, including the block identities. The representation theory, the integral comparison and its cited inputs require mathematical review. No continuum estimate follows from the four rows.

