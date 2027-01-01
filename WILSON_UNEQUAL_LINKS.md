# A four-dimensional Wilson heat-bath gap through 0.750

24 December 2026 AST · Proof for review · [Four-link replay](scripts/wilson_unequal_links.py) · [Integer rows](data/wilson_unequal_links.jsonl.gz) · [Geometry and moments](scripts/wilson_unequal_geometry.py) · [Rational bounds](data/wilson_unequal_geometry.json) · [Lean deductions](UnifiedTheory/Audit/WilsonUnequalLinks.lean)

## 1. Result

Let the links of a four-dimensional hypercubic lattice carry $SU(2)$ probability Haar measure with density proportional to
$$
  \prod_p \exp(b_p\operatorname{Re}U_{\partial p}),\qquad
  \operatorname{Re} U=\tfrac12\operatorname{Tr} U,\qquad
                0\le b_p\le B=\tfrac34.
$$
The plaquette coefficients may be different. Write $E_i$ for conditional expectation integrating the single link $i$, $Q_i=I-E_i$, and $H=\sum_i Q_i$. On tori with all periods at least 16 and on all finite free boxes,

* $H$ has gap at least **$0.012$ on all centered functions**, for rate one per link.
* The diffusion with Dirichlet form $\sum_i\mathbb E|\nabla_i F|^2$ on unit three-spheres has gap at least **$0.036$**.
* Local covariances decay along any coordinate at rate **$0.2075$** per lattice step. For homogeneous coefficients this bounds the physical energy gap from below on each indicated spatial torus and on the reflected cyclic space of the common periodic and free infinite-volume limit.

These are lattice units. The estimate gives neither a gap for unbounded bare coupling nor a construction of continuum Yang–Mills theory. Arbitrarily fixed exterior links are outside this proof.

The [one-square obstruction](WILSON_FOUR_LINKS.md) gives examples, for every $b\ge0.737$, where the conditional four-link gap falls below $5/6$. The method here allows those configurations. It assigns **a different lower bound to each of the four link components**. It also uses the variation in direction between conditional means of staples. This variation reduces the probability cost of having many strongly aligned fields, even for vectors concentrated on an unfavorable exterior.

## 2. A local inequality with four different coefficients

We use the link space of [the four-link argument §4](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate). In a finite volume set
$$
 \mathcal K=\bigoplus_i\operatorname{ran}Q_i,\quad dF=(Q_iF)_i,\quad
 (D v)_{ij}=P_{ij}(v_i-v_j)\quad (i<j),\quad A=dd^*+D^*D ,
$$
where $P_{ij}$ projects onto the intersection of the two ranges. Thus $d^*d=H$, $Dd=0$, $Ad=dH$. Use subscripts $p$ for the corresponding operators restricted to one square, with the exterior fixed. In particular $h=d_p^*d_p=\sum_{i\in p}Q_i$. Work with real functions throughout the inequalities, then apply them to real and imaginary parts.

Let $H_{p,j}$ denote the sum of the other five oriented three-edge paths at $j$, multiplied by their respective coefficients, in the quaternion convention giving the exterior field at $j$. Put
$$
 q_{p,j}=\frac{|H_{p,j}|^2}{(5B)^2},\qquad
 G=0.880,\quad s_0=0.114,\qquad
 m_{p,i}=G-\frac{s_0}3\sum_{j\in p,\ j\ne i}q_{p,j}.
$$
We claim
$$
               \boxed{\quad A_p\succeq\operatorname{diag}(m_{p,i}).\quad}       \tag{1}
$$
All fields and orientations are allowed. The four entries in (1) are constant in the conditional problem.

### Paying for the orthogonal complement

For a box of possible field lengths let $m_i$ use the **lower endpoints** in the four squares $q_{p,j}$, so $m_i\ge m_{p,i}$. Let $C$ bound the six maximal correlations of pairs conditional on the other two links, uniformly throughout this box. The bound below has $C\le C_*=0.185$. On the orthogonal complement of the closure of $\operatorname{ran}d_p$, [the projection argument](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate) gives
$$
                    A_p\ \succeq\ \eta I,\qquad
                    \eta=2(1-3C)/(1-C)>G .
$$
Set $z=(\min m_i+\max m_i)/2$ and
$$
             M_i=m_i+\frac{(m_i-z)^2}{\eta-m_i}.
$$
It suffices to show
$$
                 \|hF\|^2\ge\sum_i M_i\|Q_iF\|^2.                              \tag{2}
$$
Indeed (2) gives the diagonal form with coefficients $M_i$ on gradients and hence on their closure. Write $v=u+w$ in that subspace and its orthogonal complement. These reduce $A_p$ since $A_p d_p=d_p h$. In the cross term of the target form one may replace $m_i$ by $m_i-z$ because $\sum_i\langle u_i,w_i\rangle=0$. For each $i$, use
$$
 2(m_i-z)\langle u_i,w_i\rangle \le
       (M_i-m_i)\|u_i\|^2+(\eta-m_i)\|w_i\|^2 .
$$
This proves the reduction. Applying a different coefficient to each component without controlling the cross term would leave a gap here.

### A residual estimate for arbitrary functions

A failure of (2) has a real centered unit witness $F$. For a subset $I$ of the four indices write $F_I$ for the mean of $F$ conditional on the links in $I$. Put $x_i=\|F_i\|$, $g=\max_i M_i$, $\delta_i=g-M_i$, $\lambda=5/6$, $\tau=0.38$. Write $R$ for an upper bound on the maximal correlations of individual links when both remaining links are integrated out. Define
$$
       \ell_i=\lambda^2\left(\delta_i-\frac{1+3R}{\tau}\delta_i^2\right).
$$
The key estimate is
$$
 \sum_i\delta_i\|Q_iF\|^2
       \ge \sum_i\ell_i x_i^2-\tau\|(h-\lambda)F\|^2 .                        \tag{3}
$$
For $j\ne i$, $Q_j F_i=0$. Thus $\langle Q_i F,F_i\rangle=\langle hF,F_i\rangle$. Expand the nonnegative squared norm of $Q_iF-\lambda F_i$. This gives
$$
 \|Q_iF\|^2\ge\lambda^2 x_i^2+
                    2\lambda\langle(h-\lambda)F,F_i\rangle .
$$
Multiply by $\delta_i$ and sum. The norm squared of $\sum_i\delta_iF_i$ is at most $(1+3R)\sum_i\delta_i^2 x_i^2$ by the correlation bound and twice the product bounded by the sum of the squares. Young's inequality gives (3).

### The ten matrix tests

For distinct $i,j,k,l$, use the following **averages over all permutations**. No symmetry of the conditional law is assumed.
$$
\begin{array}{lll}
 a=\|F_i\|^2, & b=\|F_{ij}\|^2, & c=\|F_{ijk}\|^2,\\
 r=\langle F_i,F_j\rangle, & s=\langle F_{ik},F_{jk}\rangle,
     & t=\langle F_{ikl},F_{jkl}\rangle,\\
 d'=\langle F_i,F_{kl}\rangle, & e=\langle F_{ij},F_{kl}\rangle,
     & v=\langle F_i,F_{jkl}\rangle,\qquad w=\langle F_{ij},F_{ikl}\rangle .
\end{array}
$$
The code uses $d$ for $d'$ and $j$ for the homogenizing constant 1. Put $L=\tfrac14\sum_i\ell_i x_i^2$. Since $\langle F,hF\rangle=4(1-c)$ and $\|hF\|^2=4(4-7c+3t)$, substituting (3) into the strict reverse of (2) gives
$$
 g(1-c)-(4-7c+3t)-L+\tau\big[4-7c+3t-2\lambda(1-c)+\lambda^2/4\big]>0.          \tag{4}
$$
Here we are using (3) unconditionally. The strict inequality arises from failure of (2) alone. In particular **no eigenvector identities** are used for $c,t,v,w$.

Use the following nine positive semidefinite matrices along with (4) as a scalar test.

1. The first five tests are (L1) of the [companion argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/sharp/local.md). Their Gram and conditional correlation proofs are recalled in [the four-link proof §2](WILSON_FOUR_LINKS.md#2-four-links-and-the-extra-tests). Use the individual singleton norms as in [the exterior-field proof §2](WILSON_STAPLE_GAP.md#2-local-estimate-with-unequal-fields). In particular the three upper entries are $S_a=x^\top Kx/4$, $D_a=\sum_i D_i x_i^2/4$, $Q_a=\sum_i Q^{\rm corr}_i x_i^2/4$, with $K_{ii}=0$, $K_{ij}=R_{ij}/3$ and $D_i$ the row average of $D_{ij}$. The quantities $D_{ij}$ bound squared projection norms onto $kl$ and $Q^{\rm corr}_i$ onto $jkl$. The pair bound with one remaining link integrated is denoted by $T$.
2. Next take the Gram of $F$ and the means of its conditional expectations over all subsets of sizes one, two and three. Include the scalar $b-2s+e$ and half the Gram of $F_i-F_j,F_{ikl}-F_{jkl},F_{ik}+F_{il}-F_{jk}-F_{jl}$. These are the [arbitrary-vector tests](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/square.md). The scalar is one fourth of the averaged squared norm of $F_{ik}-F_{il}-F_{jk}+F_{jl}$.
3. Include the extra conditional matrix (3) of [the four-link proof](WILSON_FOUR_LINKS.md#2-four-links-and-the-extra-tests), obtained from $F_{ikl},F_i,F_{ik}+F_{il}$ given $kl$. Its proof only uses the correlation estimates and nested projections.

The [replay function arrays](scripts/wilson_unequal_links.py) spells out all ten matrices. Their dimensions are $1,4,3,2,2,4,1,3,3,1$.

### A finite certificate

Use the same [four hashed kernel files](scripts/wilson_four_links.py) and [bounds implementation](scripts/wilson_staple_gap.py) as in the exterior-field proof, now with $B=3/4$. Before tilting the four lengths are in $[0,3840/1024]$. The radial Gram bound on tilted pairs uses intervals of width $64/1024$ through $6B=4.5$. The maximum of the 2,628 tile-pair bounds is at most $0.18427198$. The conditional kernel estimates for one or two integrated links and the projection recursion are as in [the four-link proof §3](WILSON_FOUR_LINKS.md#3-the-lower-certificate). All pair and projection upper bounds are rounded up on a $10^{-8}$ grid. The new diagonal and residual corrections are exact rationals.

The [integer data](data/wilson_unequal_links.jsonl.gz) specify a depth-first tree of **134,298 boxes**, including **124,803 leaves**. Each internal vertex requests all bisections in the companion symmetric subdivision, sorting the children of equal intervals. Relabeling the four indices permutes the targets as well as the bounds. The pair and projection bounds do not depend on the orientations or the cyclic placement of the labels. At a leaf, sum the integer-vector quadratic forms of the ten matrices. This must give a nonnegative value. Write the resulting linear functional as
$$
 z_0+z_a a+\sum_{\xi}z_\xi \xi+z_S S_a+z_D D_a+z_Q Q_a+z_L L,\qquad
           \xi\in\{b,c,r,s,t,d',e,v,w\}.
$$
Since all $|\xi|\le1$, put $b_*=z_0+\sum_\xi |z_\xi|$. For each leaf the verifier requires $b_*<0$ and checks the four leading minors proving
$$
 P=-(b_*+z_a)I-z_S K-
          \operatorname{diag}(z_D D_i+z_Q Q^{\rm corr}_i+z_L\ell_i)\succ0.
$$
The sum is bounded above by $b_*(1-a)-x^\top P x/4<0$, including when $x=0$, since $a=x^\top x/4\le1$. This is a contradiction, proving (2) and (1).

## 3. Summation and the extra information in staple directions

For the moment use a torus. Write $K_i$ for the 19 links consisting of $i$ and its cofacial neighbors. For each $i$, abbreviate $v_i$ by $v$ and set
$$
 E=\|v\|^2,\quad s_e=\|Q_e v\|^2,\quad S=\sum_{e\notin K_i}s_e,\qquad
 Y=\frac1{18}\sum_{p\ni i}\sum_{j\in p\setminus\{i\}}\mathbb E[q_{p,j}|v|^2].
$$
Use $E(i),Y(i),S(i)$ when displaying the outer sum. Summing (1) counts each cofacial mixed term once and the diagonal identity six times. Noncofacial links have commuting updates. In the full operator they contribute exactly $S$ on that component, since $P_{ie}v=Q_e v$. Thus
$$
 \langle (v_i),A(v_i)\rangle
     \ge\sum_i\left[(6G-5)E(i)-z_0 Y(i)+S(i)\right],
                     \qquad z_0=6s_0=0.684.                                  \tag{5}
$$
We will prove, separately for each $i$,
$$
                 z_0 Y\le z_0(0.391653721) E+ S.                              \tag{6}
$$

### Single-link estimates

For a unit quaternion $X$ tilted by a real field $h$, define
$$
 m(r)=I_2(r)/I_1(r),\qquad \alpha(r^2)=m(r)/r,\qquad
 F(h)=\mathbb E_h X=\alpha(|h|^2)h.
$$
Here $r=|h|$, the values at zero are continuous, and this $F$ denotes a vector field. We use the following constants:
$$
 M=0.4782,\qquad a_0=0.1192,\qquad a_1=0.46,\qquad
 \theta=0.39,\qquad d_0=0.0426 .
$$
For $0\le r\le6B$,
$$
 \|\operatorname{Cov}_h X\|\le1/4,\qquad m(r)^2\le\min\{M,a_0+a_1(r/(6B))^2\}.
                                                                            \tag{7}
$$
For $0\le R_0\le5B$,
$$
 k(R_0)=\alpha((B+R_0)^2)-B^2/48>0,\qquad
 (1-M)R_0^2 k(R_0)^2 \ge\theta m(B+R_0)^2-d_0 .                             \tag{8}
$$

Here are details of the scalar verification. The [axial and transverse argument](WILSON_STAPLE_GAP.md#4-the-one-link-estimates) gives the covariance estimate since $(6B)^2<24$. By the Bessel power series,
$$
             \alpha(x)=\frac1{4+x/(6+x/(8+\cdots))}.
$$
Truncations ending at 16 and 18 are respectively upper and lower bounds. This follows by inserting the positive omitted term and keeping track of alternating signs. The fraction is decreasing and $1/96$-Lipschitz as a function of **squared length**. In fact the nested terms $u_j(x)=x/(j+u_{j+2}(x))$ in a finite truncation satisfy $0\le x u'_j\le u_j$ and $0\le u'_j\le1/j$, by differentiation starting from $x/j$. In particular the top denominator $4+u_6$ increases with derivative at most $1/6$. Taking reciprocals gives the assertion. The finite fractions converge on the required interval since a change in the next tail is attenuated by at most $x/j^2$ at each preceding step, and the true omitted term is bounded by $x/j$.

The mean $m$ is increasing by the variance identity. Evaluate the upper bound at $6B$ for $M$. For the affine bound put $r^2=(6B)^2 t$, use the upper fraction, clear positive denominators and verify positivity by Bernstein coefficients on 32 equal subintervals of $0\le t\le1$. For (8) put $R_0=5Bt$, using the lower fraction for $k$ and upper fraction on the right. The two polynomial checks use 16 and 64 subintervals. The [exact replay](scripts/wilson_unequal_geometry.py) records the least Bernstein coefficient in all three tests.

### Simultaneous conditioning

Take $n=5$ or $6$ distinct paths of length three around one link $f$. Let $X_a$ be the product along path $a$ multiplied by $\omega_a=b_{p_a}/B\in[0,1]$, oriented to agree with $f$. Write
$$
 q=\left|\frac1n\sum_a X_a\right|^2,\qquad
 u_e=|E_e U_e|^2,\qquad U'_e=\mathbb E[u_e |v|^2].
$$
Select one edge $e_a$ on each path outside the original $K_i$, with no two selected edges cofacial. Given the rest they are independent, and the paths have no common edges. Thus $X_a$ are conditionally independent and their conditional means $M_a$ obey $|M_a|^2=\omega_a^2 u_{e_a}$. These means are also the single-site means $E_{e_a} X_a$. Write a bar for this simultaneous conditioning. Expanding the square gives
$$
 \bar q=\frac{\sum_a\omega_a^2}{n^2}
       +\frac{n-1}{n^2}\sum_a\omega_a^2 u_{e_a}
       -\frac1{n^2}\sum_{a<b}|M_a-M_b|^2.                                   \tag{9}
$$
We retain the last sum. For the error in replacing $q$ by $\bar q$, use
$$
  V_n=\frac{n-1}{n^3}\big[(n-1)M+1/2\big],\qquad
  \mathbb E[q|v|^2]\le\mathbb E[\bar q|v|^2]
         +\frac{V_n}{x}E+(1+x)\sum_a s_{e_a}\qquad(x>0).                    \tag{10}
$$
Indeed $\operatorname{Var}(q\mid\text{rest})\le V_n$ by [the independent centered expansion](WILSON_STAPLE_GAP.md#5-a-simultaneous-update) with (7). For $D_v=\|v-\bar v\|^2$, the mixed term is at most $2\sqrt{V_n E D_v}$, the quadratic error at most $D_v$, and $D_v\le\sum_a s_{e_a}$ by the product variance inequality. This proves (10).

### Varying a second link on a path

For a pair of paths $a,b$ choose, where possible, one **additional** edge $g_a$ on path $a$ different from $e_a$, outside $K_i$, and sharing no face with any selected edge of a different path. Impose the same rule on $g_b$. Denote by $J\subseteq\{a,b\}$ the paths with such choices. We may skip a pair if $J$ is empty. Two additional edges may be cofacial.

Condition on everything except these one or two additional edges, in particular **holding all the original selected edges fixed**. For $a\in J$,
$$
                 M_a=\omega_a F(z+y),\quad |z|=b_{p_a}\le B,\quad
                 y=R_0 O U_{g_a},\quad 0\le R_0\le5B,                         \tag{11}
$$
with $z,R_0,O$ constant in this conditioning and $O$ orthogonal. To verify (11), use the unweighted path product as the integration variable for $e_a$. Left and right quaternion multiplication by unit quaternions and inversion are real orthogonal maps. The contribution of the face through $f$ becomes the field $b_{p_a} U_f$, independently of the other two path links, by the common orientation. Each of the other five faces at $e_a$ omits $g_a$ because two different links share at most one face. It omits $g_b$ by the choice rule. Thus their total field has fixed length $R_0$ before the change of variable. After transport it is a product of fixed quaternions and a single $U_{g_a}$ or its inverse, giving the stated expression, also when the field vanishes. In the absence of an additional link on path $b$, $M_b$ is constant under the new conditioning.

For any two values $y,y'$ with the same length $R_0$, write $a_1'=\alpha(|z+y|^2)$, $a_2'=\alpha(|z+y'|^2)$ and $D=y-y'$. Then
$$
 \begin{aligned}
 \langle F(z+y)-F(z+y'),D\rangle
    &=\tfrac12(a_1'+a_2')|D|^2+(a_1'-a_2')\langle z,D\rangle \\
    &\ge \alpha((B+R_0)^2)|D|^2-\langle z,D\rangle^2/48
      \ \ge k(R_0)|D|^2 .
 \end{aligned}                                                               \tag{12}
$$
The two squared arguments differ by $2\langle z,D\rangle$. This explains why the derivative bound costs only $B^2/48$. Cauchy–Schwarz and independent copies in the **marginal** of the extra link now give
$$
 \operatorname{Var}(M_a)\ge\omega_a^2 k(R_0)^2 R_0^2(1-M)
        \ge\theta\omega_a^2 m(B+R_0)^2-d_0.                                  \tag{13}
$$
Here vector variance is the trace. The marginal mean of the extra spin has squared norm at most $M$ by conditioning further on the other spin and using (7). The last expression in (13) is fixed under the current conditioning and is at least $\theta\omega_a^2 u_{e_a}-d_0$ pointwise.

Put $D_{ab}=|M_a-M_b|^2\le4M$. In this paragraph only, write $P$ for the expectation over the additional edges. Let $\rho=1-C_*$ if two of them are cofacial and $\rho=1$ otherwise. Their maximal correlation is bounded by $1-\rho$, so the variance of the difference is at least $\rho$ times the sum of the variances, by applying the scalar bound to components. This also covers one constant term. Consequently
$$
        P D_{ab}\ \ge\ \rho\sum_{j\in J}
                   \big(\theta\omega_j^2 u_{e_j}-d_0\big)                     \tag{14}
$$
pointwise. Also $\sum_{j\in J} Q_{g_j}\succeq \rho(I-P)$ by the two-projection estimate on the centered space, or directly for a single spin.

### Turning a conditional mean into a form bound

For $0\le D\le L_0$ a multiplication operator and $P$ conditional expectation, on each fiber with $u=PD$ and $t>0$ one has
$$
             D+t(I-P)\succeq \frac{t u}{t+L_0} I .                            \tag{15}
$$
In fact put $s=tu/(t+L_0)<t$. Convexity gives $1/(a+D)\le(a+L_0-D)/(a(a+L_0))$ for $a=t-s$. Thus $tP[(a+D)^{-1}]\le1$ since $s(t+L_0-s)\le tu$. Apply weighted Cauchy–Schwarz to $Pv$ to get $t|Pv|^2\le P[(a+D)|v|^2]$, proving (15).

With $L_0=4M$, combine (14) and (15) to obtain
$$
 \mathbb E[D_{ab}|v|^2]\ge
 \frac{t\rho}{t+4M}\sum_{j\in J}(\theta\omega_j^2 U'_{e_j}-d_0 E)
          -\frac{t}{\rho}\sum_{j\in J}s_{g_j}.                                \tag{16}
$$
This step uses the actual tilted measure. In particular, it allows $v$ to depend on the additional links, including links held fixed in (9).

## 4. The geometric calculation

Here is the complete recurrence for (6). The [geometry script](scripts/wilson_unequal_geometry.py) uses fractions. Orient the original $i$ from the origin along axis 0. Start with each of the 18 edges $f\in K_i\setminus\{i\}$ of weight $w=1/18$. For these edges $q$ uses the five paths excluding the one in the face shared with $i$. Thus the sum at this level is $Y$. Use three more levels, each treating all six paths around the selected edge fed to it. At those levels $m(6B\sqrt{q})^2=u_f$.

* Select the opposite parallel edge on each initial path. At subsequent levels select as in [the exterior proof §6](WILSON_STAPLE_GAP.md#6-three-further-rounds-and-the-geometry), choosing the first permissible list in the fixed ordering. At every level the original $K_i$ is excluded.
* For each pair of paths choose additional edges as in §3. Use an edge on each path where one exists. Among the resulting combinations minimize the indicator that the two additional edges are cofacial plus the number of additional edges on the infinite line containing $i$ (with the same axis). Average uniformly over ties. An absent edge contributes no term. Use $t=30,60,90,150$ on the four successive levels.
* For each path $a$ add the coefficients $t\rho/((t+4M)n^2)$ over the pairs for which $g_a$ was chosen, with the specified averaging. Call the sum $h_a$. For each occurrence add $wt/(\rho n^2)$ to a charge $o_{g_a}$ with the same averaging. The mean part of (9) after (16) gives the constant and new weights
$$
 w\left(\frac1n+d_0\sum_a h_a\right) E,\qquad
                  w'_a=w\left(\frac{n-1}{n^2}-\theta h_a\right).             \tag{17}
$$
Indeed $w'_a>0$ since $h_a\le(n-1)/n^2$. Only now do we drop $\omega_a^2$ from $w'_a\omega_a^2 U'_{e_a}$ by bounding it by 1. This is necessary for the result with independent plaquette coefficients.
* Add $a_0 w'_a E$ and send $a_1 w'_a$ to the next level at edge $e_a$, by (7). At the last level add $M w'_a E$ instead, with no new edge. Equal requests within a level are combined.

The table gives upper roundings to nine decimal places. Its last column is the sum of the $w'_a$ before the factor $a_1$. The direct column includes only the first term in (17).

| $n$ | Distinct inputs | Distinct selected edges | Total $w$ | Direct | Total $w'$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 18 | 78 | 1 | 0.229666542 | 0.528404904 |
| 6 | 78 | 256 | 0.243066256 | 0.045636442 | 0.155632547 |
| 6 | 256 | 662 | 0.071590972 | 0.014107034 | 0.039745292 |
| 6 | 662 | 1356 | 0.018282834 | 0.003597150 | 0.010200385 |

All used paths lie in the lifted coordinate range $[-5,6]^4$. The verifier checks the path incidence and the selection rule there. Periods at least 16 preserve all needed exclusions and cofacial relations. The constants from (17) and from bounding $u_f$ add to at most $0.384159894 E$.

### Distributing the remaining energy

There are 736 distinct input edges after combining all levels, 1,488 distinct selected edges and 2,144 distinct additional edges. For every edge $e$ put $p_e=\sum_{f:\ e\ \mathrm{selected}} w_f$, now including all levels. The maxima of $p_e,o_e,p_e+o_e$ are at most $0.113728055,0.883603764,0.892358653$ respectively. For each input $f$ take in (10)
$$
              x_f=\min_{e\ \mathrm{selected\ at}\ f}
                      \left(\frac{1/z_0-o_e}{p_e}-1\right)>0 .
$$
Indeed $z_0\left(o_e+\sum_{f:\ e\ \mathrm{selected}}w_f(1+x_f)\right)\le1$ for all $e$, including those only used as additional links. This is the budget $S$ in (5). The remaining constant is
$$
              \sum_f w_f V_{n(f)}/x_f\le0.007493828.
$$
With a single upward rounding of the total, the exact calculation gives $0.391653721$ in (6). This completes the proof of (6).

## 5. Gaps and reproducibility

By (5) and (6),
$$
          A\succeq \big(6G-5-z_0\cdot0.391653721\big) I
            =0.012108854836 I\succeq 0.012 I .
$$
Thus $H^2=d^* A d\succeq0.012 H$ and the strictly positive density implies that the kernel consists of constants. The [single-link diffusion comparison](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion) gives the factor of three. The [weighted inverse estimate](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate) applies since $3C_*(\cosh(0.2075)-1)<0.012$. For every free box one can omit all other plaquettes of a sufficiently large torus, leaving independent Haar spectators. Uniformity in the separate coefficients gives a common periodic and free limit by [cutting out a box by interpolation](WILSON_STAPLE_WALL.md#4-infinite-volume). For homogeneous coefficients the transfer and infinite-volume conclusions follow by [the slice and reflected-space argument](WILSON_STAPLE_GAP.md#7-physical-decay-and-replay).

The replay requires python-flint and the sibling kernel sources as in the [original four-link verifier](scripts/wilson_four_links.py). From this directory run

~~~sh
python3 -B scripts/wilson_unequal_links.py --bits 192
python3 -B scripts/wilson_unequal_links.py --bits 320
python3 -B scripts/wilson_unequal_geometry.py
~~~

The row file uses gzip with one JSON value per line. After the input tuple come the traversal entries, with null for an internal node and lists of integer rows for a leaf. The last line is the count and pair summary. The verifier reads one node at a time. The [optional search](scripts/wilson_unequal_propose.py) uses Clarabel to propose rows. No optimization package is used during replay. The [Lean file](UnifiedTheory/Audit/WilsonUnequalLinks.lean) covers algebraic and Hilbert space steps including the gradient correction, the radial difference estimate, the chord bound, link charges and final arithmetic. Its [axiom queries](scripts/CheckWilsonUnequalLinks.lean) are separate from the finite replay and the analytic proof.
