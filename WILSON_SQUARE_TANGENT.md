# Separating plaquette states in the complex Wilson transfer

24 December 2026 AST · Proof for review · [Excitation chart](WILSON_EXCITATION_FLOW.md) · [Green function comparison](WILSON_FISHER_SOURCE.md) · [Integer verifier](scripts/wilson_square_tangent.py) · [Interval replay](scripts/wilson_square_tangent_checks.py) · [Data](data/wilson_square_tangent.json) · [Lean deductions](UnifiedTheory/Audit/WilsonSquareTangent.lean)

## 1. Conclusions

On any periodic three-dimensional spatial lattice with sides at least six, take
$$
 T=\bigotimes_i K_i\ \cdot\ e^{sV},\qquad
 V=\sum_p X_p,\quad X_p=\tfrac12\operatorname{Tr}U_p .
$$
Use probability Haar on $SU(2)$ and the Gauss subspace. Each $K_i$ commutes with left and right translations, acts by one on constants, and has norm at most $\kappa$ on the orthogonal complement. The factors and $s$ can be complex. For
$$
             |s|\le0.096,\qquad \kappa\le 1/40
$$
there is a simple leading eigenvalue $\Lambda\ne0$ and the rest of the spectrum satisfies
$$
                 |\lambda/\Lambda|\le 1.69\,\kappa^4 .                  \tag{1}
$$
In particular in the isotropic Wilson model with coupling $z$ the log separation $\Gamma$ of the largest two moduli obeys
$$
              \Gamma(z)\ge4\log(3.5/|z|),\qquad 0<|z|\le0.096 .         \tag{2}
$$
This includes restriction to the electric-neutral space. In [the Fisher inequality](WILSON_FISHER_SOURCE.md#1-what-changes-in-the-spectral-test) we may use
$$
 \boxed{\displaystyle
  \Gamma(\psi(X))\ge 7\,G_\Omega(X,0)-
         \int_{D}G_{D}(X,w)\,d(2\mu-\sigma)_+(w),\qquad
 D=\Omega\setminus\overline{B(0,0.09595)},\quad X>0.09595 .}             \tag{3}
$$
The input needed at large coupling is an upper bound on the integral with room below the first term. This remains open. The coefficient seven concerns a source on an excised domain. The order at zero of the temporal suppression stays four.

We use one norm for existence of the leading ray and a different norm for changes of that ray. In each norm the four-link coordinates are kept separate. This avoids charging their tangent vectors the full factor from a moving exponential weight.

## 2. The exact four-link equation

Use the [finite-volume chart and spatial evolution](WILSON_EXCITATION_FLOW.md#2-coordinates-on-the-vacuum-chart). In brief, a vector with vacuum coefficient one is written $e^{\widehat c}\Omega_0$ with coefficients $c_S$ on exact nonempty link supports $S$. Creations multiply by disjoint union with tensor product, giving zero on overlap. Left and right creation families below arise from
$$
    \dot c=e^{i\phi}\sum_p[e^{-\widehat c}X_pe^{\widehat c}\Omega_0]_{\ne\varnothing},
       \qquad e^{i\phi}=s/|s|,\quad 0\le t\le |s| .                  \tag{4}
$$
The zero-length step is the identity in this equation. The scalar reconstructing the unnormalized vector is an exponential. We use $\Pi_S$ for the orthogonal projection to exact support $S$.

An occupied graph of a gauge-invariant coefficient has no vertex of degree one. It must contain a cycle. A cycle of length at most five lifts to a cycle in the infinite grid under our period condition, so it is an elementary square. Adding one edge to it forces an endpoint of degree one since it has no chord. Thus the only supports below six links are elementary squares $r$. Call these low and the rest high. All statements apply to the linearized chart as well.

Define $E_p=\langle\Omega_0,X_pc_p\rangle$ with inner product linear in its second argument. Treat squares as sets of links. The exact equation is
$$
 \begin{split}
 e^{-i\phi}\dot c_r={}&\Pi_r X_r(\Omega_0+c_r)
    -c_r\sum_{p:p\cap r\ne\emptyset} E_p\\
  &+\sum_{p\ne r}\Pi_rX_p\big(c_{p\cup r}
                     +\mathbf1_{p\cap r\ne\emptyset}c_{p\triangle r}\big).
 \end{split}                                                        \tag{5}
$$
Indeed the $r$ coefficient of the normalized vector is $c_r$ itself. The scalar logarithmic derivative is $e^{i\phi}\sum_p E_p$. For $X_p$ to give output $r$, the incoming support must be between $p\triangle r$ and $p\cup r$. Distinct squares meet in at most one link. At sizes six and seven only the single creation is possible. At size eight with disjoint squares the only additional term is $c_pc_r$, cancelling the scalar contribution from that $p$. A third square has at most two links in the union, so no other partition works. For the same reason each high support in (5) comes from at most one unordered pair, each square requiring at least three of its links to occur. At $p=r$ the only possible input supports are empty and $r$.

Let $u=u(t)>0$, $\omega=-(\log u)'$, and let $u_+$ be the starting weight. Define
$$
 \begin{split}
  C&=\max_r\|c_r\|,\qquad a_S=u^{|S|}\|c_S\|,\qquad
  R_x=\sum_{S\ni x,\ \mathrm{high}}a_S,\quad R=\max_xR_x,\\
  H_x&=\sum_{S\ni x,\ \mathrm{high}}|S|a_S,\qquad
  L=u_+^4\sum_r\|h_r\|,\qquad Y=\sum_{S\ \mathrm{high}}u^{|S|}\|h_S\|,
 \end{split}
$$
where $x$ is a link and $h$ an infinitesimal change of the starting coefficients evolved by the linearization of (4). All norm differential inequalities below use upper one-sided derivatives. We obtain
$$
 \begin{split}
 C'&\le F_C:=\tfrac12+C+\tfrac{13}2 C^2+
             \tfrac23 R\max(u^{-6},u^{-7},3u^{-8}/4),\\
 L'&\le A L+B Y,\quad A=1+13C,\qquad
                 B=u_+^4\max(u^{-6},u^{-8}).
 \end{split}                                                       \tag{6}
$$
For this use $\|X_p\Omega_0\|=1/2$, $\|X_p\|_{\rm op}\le1$, and $\|\Pi_r X_p\|\le1/2$ for $p\ne r$. The last estimate follows by taking the adjoint and averaging $X_p^2$ over a link missing from $r$. The neighborhood of $r$ has thirteen members including itself, giving the first two low-state costs in the linearization after summing over $r$. For fixed $r$, each high support on the right of (5) contributes to at least three of the four $R_x$ on $r$, or four for size eight. For the linearization summed over $r$, there are at most two orientations, each costing $1/2$.

## 3. Projection estimates for a single spatial multiplication

In (4) creations on sets missing $p$ commute through and cancel. Fix a disjoint family meeting $p$ on the right of $X_p$, occupying $k$ slots in $p$. Write $\xi$ for its vector. Every initially vacant slot in $p$ becomes excited. Write $Q_D$ for the output projection with exactly $D$ vacant in $p$, necessarily among the $k$ occupied slots. Put $d=|D|$. The charge for the change in size is $u^{4-k-d}$ in addition to the charges for all creations on both sides. A left creation can meet $p$ only within $D$. Outside $p$ it must avoid the right family, a constraint we can drop when summing positive bounds.

For $k<4$, $\|X_p\xi\|=\|\xi\|/2$. For an occupied slot $i$, write $P_i$ for its constant projection. We also have
$$
       \|P_i X_p\xi\|\le\nu_k\|\xi\|,\qquad
       \nu_1=\nu_2=\nu_3=1/4,\qquad \nu_4=1/2 .                    \tag{7}
$$
For $k<4$ condition on all links except $i$ and an incoming vacuum slot $j$. The map integrating $i$ and producing dependence on $j$ has kernel $X_p$ between the two Haar spheres. In unit quaternion coordinates it is $x^T O y$ for a fixed orthogonal $4\times4$ matrix $O$, by invariance of the norm under multiplication and conjugation. The four coordinate functions on each sphere are orthogonal with squared norm $1/4$, giving operator norm $1/4$. For $k=4$ use Cauchy–Schwarz at fixed other links.

For $\theta>1/4$,
$$
 \sum_D(1+\theta d)\|Q_D X_p\xi\|^2\le M_k(\theta)\|\xi\|^2,\qquad
 M_k(\theta)=
 \begin{cases}(4+k\theta)/16 & k<4,\\
                  (1+4\theta)^2/(16\theta)& k=4 .
 \end{cases}                                                       \tag{8}
$$
The left side is $\|X_p\xi\|^2+\theta\sum_i\|P_i X_p\xi\|^2$, with $i$ among the occupied slots. For $k=4$, set $m_0=M_4(\theta)$. The [Haar integral](WILSON_EXCITATION_FLOW.md#3-a-local-bound-for-spatial-multiplication) gives
$\mathbb E[X_p^2/(m_0-X_p^2)]=2m_0(1-\sqrt{1-1/m_0})-1=1/(4\theta)$.
Use weighted Cauchy–Schwarz in each $P_i$ and sum. For $k<4$ use (7).

## 4. Counting the two creation families

Set
$$
 c=u^4 C,\qquad a=3c,\qquad b=a+R,\qquad
 v=((1+b)/u)^2,\qquad m=(b/u)^2.
$$
Except for the single creation with support $p$, each slot has total low charge at most $a$, since there are three other squares there. The high charge is at most $R$. Left families excluding $p$ cost at most $(1+b)^d$, by assigning each member a distinct slot it occupies in $D$. If a particular slot of $D$ must be covered, assign it to the member covering it and use $b(1+b)^{d-1}$. A left creation on $p$ itself can appear only at $D=p$ and is then alone.

Define $f_0=g_0=0$ and for $1\le k\le4$ use
$$
 \begin{split}
 f_k&=u^{4-k}\min_{\theta}\sqrt{M_k(\theta)
           \sum_{d=0}^k {k\choose d}v^d/(1+\theta d)}
                   +\mathbf1_{k=4}C/2,\\
 g_k&=\nu_k u^{3-k}(1+v)^{(k-1)/2}.
 \end{split}                                                       \tag{9}
$$
Use $\theta\in\{1,2,3,4,6,10,20\}$ for $k<4$ and $\{0.6,0.8,1,1.3,1.5,2,3,4,6\}$ for $k=4$. The first bound, per product of right charges, follows by Cauchy–Schwarz from (8). The extra $C/2$ covers the left creation on $p$ itself by the vacuum projection of $X_p$, costing $1/2$, and $u^{-4}c=C$. The second bound is for a specified left member other than $p$, omitting its own charge. Choose one slot $i$ of that member in $p$. The sum is restricted to $D\ni i$ with at most $(1+b)^{d-1}$ in other left choices. Use (7) for the sum of squared norms on those patterns and ordinary Cauchy–Schwarz. We use these prices only for nonempty right families.

When the output must contain a specified $x\in p$, use $f^x=f$ except at $k=4$, where the sum under the square root in (9) is replaced by
$$
 \sum_{d=0}^3 {3\choose d}v^d
       \left(\frac1{1+\theta d}+\frac m{1+\theta(d+1)}\right).
$$
The second summand is for $x$ vacant after multiplication and covered on the left. The extra $C/2$ is unchanged.

For any vector $f$ of prices define
$$
 \begin{split}
 F_{i,0}&=f_i,\qquad
 F_{i,j}=\frac{4-i}{j}\left[
 a F_{i+1,j-1}+R\max_{1\le t\le5-i-j}\frac{F_{i+t,j-1}}{t}\right],
 \\
 \mathcal U(f)_i&=\sum_{j=0}^{4-i}F_{i,j}.
 \end{split}                                                       \tag{10}
$$
These sum upper bounds on additional right members excluding $p$, given $i$ slots occupied already. Mark one of $j$ additional members. A low one takes one slot. A high one takes $t$ slots with $j-1$ slots still needed. The sum of its charge times $t$ over possibilities is at most $(4-i)R$. Divide by $j$ for the mark and apply induction.

Write $U=\mathcal U(f)$, $G=\mathcal U(g)$, $Z=\mathcal U((0,0,0,0,1))_0$. The latter sums an upper bound on full right covers excluding $p$. Use the following bounds, all excluding the charge of a specified member when there is one,
$$
 \begin{split}
 W &= aG_1+R\max_{1\le i\le4}G_i+\tfrac12 C(1+b)^3,\\
 D_*&=\max_{1\le i\le4}(U_i+W)/i,\qquad Q=U_1+W-\tfrac12 C,\\
 I &=\mathcal U(f^x)_0+\tfrac12 Cb(1+b)^3,\qquad
 J=\tfrac12 u^{-4}((1+b)^4-1+Z).
 \end{split}                                                       \tag{11}
$$

* Fix a member other than $p$ on the left. Its chosen slot must first be covered on the right, by another low square, a high member, or $p$ itself. The first two give the two $G$ terms of $W$. The last has input $c_p$ and after multiplication is either full or empty on $p$ by gauge invariance. Only the empty case allows the left member, and at most three slots remain for other left choices. This gives the last term of $W$. For a specified member occupying $i$ slots, the right case costs $U_i$. Thus both cases together cost at most $iD_*$.
* For a specified low square different from $p$ with **high output required**, the right case costs $U_1$. In the last term of $W$, the absence of additional left creations gives only a low output. We can use $\tfrac12 C((1+b)^3-1)$ there, giving $Q$. This is an exclusion in the family sum before majorization.
* For $x\in p$ with high output containing $x$, an empty right family is impossible since it would give only a square. The right families other than the singleton $p$ are covered by $\mathcal U(f^x)_0$. For $c_p$ on the right only the vacuum component followed by other left creations covering $x$ can contribute, costing $\tfrac12 Cb(1+b)^3$. This proves the bound $I$.
* For a tangent member on $p$ itself with high output, its occurrence on the right requires vacuum projection and a nonempty family on the left excluding $p$. Its occurrence on the left requires a full cover on the right excluding the singleton $p$ because that case returns only a low output. The projection to vacuum on $p$ costs at most $1/2$ even for entangled right vectors. In either orientation the change in weight costs $u^{-4}$. This gives $J$.

These arguments apply to the derivative because differentiating a product of creations specifies one member with the same exact support and symmetry. We only use orthogonality for the different vacancy patterns of a fixed input before summing families.

## 5. High-support estimates and moving barriers

The remaining differential inequalities are
$$
 \begin{split}
 R_x'&\le 4D_*(H_x-R_x)-\omega H_x+F_R,\qquad F_R=4I+36cQ,\\
 Y'&\le(4D_*-\omega)\sum_{S\ \mathrm{high}}|S|u^{|S|}\|h_S\|+N L,
      \qquad N=(12Q+J)(u/u_+)^4 .
 \end{split}                                                       \tag{12}
$$
For the first, four $p$ contain $x$. Otherwise the output at $x$ requires a right or left member containing $x$. A high member $S\ni x$ costs at most $4(|S|-1)D_*$ times its charge after summing over $p$ missing $x$, since every other link is in four squares. A low one has nine neighboring $p$ missing $x$, with four possibilities for the low member. For the second inequality mark the differentiated member. A high one costs at most $4|S|D_*$, and a low one has twelve neighbors plus the case $p$ itself.

Start with $C,R\le10^{-6}$ and $L\le1,\ Y\le1/100$. Decrease $u$ linearly in each of 9000 segments from $u_+=1.04$ to $u_-=0.59$. Let the segment start at $u=h$ and end at $l=h-\Delta$ with $\Delta=1/20000$. Given current upper values $C_0,R_0,L_0,Y_0$, use boxes
$$
 C_b=C_0+2\Delta,\quad R_b=R_0+2\Delta,\quad
 L_b=L_0+12\Delta,\quad Y_b=Y_0+8\Delta .
$$
Compute upper values for $4D_*,F_C,F_R,A,B,N$ on this box at $C_b,R_b$, using $h$ for positive powers and $l$ for negative powers of $u$. In $Q$ use the increasing expression with $(1+b)^3-1$. Write $s_*$ for the upper value of $4D_*$. Round $\Delta/(hs_*)$ down to get the time $\tau$. Then $\omega\ge s_*$. Since $H_x\ge R_x$, (12) implies $R_x'\le F_R-s_*R_x$ with the upper $F_R$.

Increase the four barriers linearly with slopes strictly above the following respective bounds,
$$
            F_C,\qquad (F_R-s_*R_0)_+,\qquad
            A L_b+B Y_b,\qquad N L_b .                             \tag{13}
$$
For $R_x$ the slope comparison is required only when $R_x$ touches the barrier, where $R_x\ge R_0$. Each new endpoint must fit the box. This proves control on the segment by first contact, including a start on the boundary by strictness. The upper bounds at contact also hold for the left derivatives of the norms. The finite collection of support spaces may be infinite dimensional, but the chart vector field is a continuous polynomial built from bounded multilinear maps on each fixed volume. Bounded solutions extend, as in the [chart proof](WILSON_EXCITATION_FLOW.md#4-counting-families-and-keeping-the-chart-bounded).

## 6. Transfer and spectrum

The [integer verifier](scripts/wilson_square_tangent.py) rounds upper values up at denominator $10^{15}$, using integer square roots with upward correction. Time and the subtracted product $s_*R_0$ are rounded down. In (13) it rounds the increments up and adds one unit. The [record](data/wilson_square_tangent.json) gives total time $0.096215856646602$ and terminal upper values
$$
 (C_T,R_T,L_T,Y_T)=10^{-15}
     (91198466314159,\ 156259190342394,\ 1653254045542305,\ 671858479264602).
$$
Stop early at any time up to $0.096$. Since the barriers increase, these same upper bounds apply, and $u\ge u_-$. The [second verifier](scripts/wilson_square_tangent_checks.py) uses the generated nodes as proposals. It evaluates the prices again with 144-bit Arb balls, enumerating the vacancy subsets and using the actual terminal barriers in each segment. It tests the segment time, strict differential inequalities and scalar conclusions independently of the integer price computation.

In the kinetic step every exact support coefficient and every tangent coefficient receives $\bigotimes_{i\in S} K_i|_{1^\perp}$, of norm at most $\kappa^{|S|}$. Return to $u_+$ and put $q=u_+/u_-$. The bounds
$$
 \kappa^4 C_T<10^{-6},\qquad (\kappa q)^6 R_T<10^{-6},
 \qquad L_T<1.69,\qquad 100\kappa^2 q^6 Y_T<1.69
$$
show that the initial closed set on $C,R$ maps into its interior and the derivative in the norm $\max(L,100Y)$ at $u_+$ has norm at most $1.69\kappa^4<1$. At fixed volume this norm and the local norms are equivalent. On this complete convex set integrate the derivative along segments and apply the contraction mapping theorem. The fixed ray has a nonzero eigenvalue by scalar reconstruction. It is neutral by iteration from the vacuum. As in the [quotient argument](WILSON_EXCITATION_FLOW.md#5-turning-the-ball-estimate-into-a-spectral-bound), the derivative at the fixed point is similar to $T/\Lambda$ on the quotient by that ray. This proves (1), including simplicity and dominance.

## 7. Wilson normalization and the larger circle

For $r=0.096$, use the [Bessel bound](WILSON_FISHER_SOURCE.md#2-small-complex-couplings)
$$
   \kappa\le |z|A(r)/4,\qquad
   A(r)=\frac{1-r^2/8}{(1-r^2/12)(1-r^2/4)}.
$$
The two strict rational checks $rA(r)/4<1/40$ and $1.69(7A(r)/8)^4<1$ give (2). Use the same strip $\Omega$, deformation $\psi$ and measures as in the [Fisher comparison](WILSON_FISHER_SOURCE.md). For $r_0=0.09595$ and $t=3(3.1415)^2r_0/22$,
$$
   r_0+\frac{r_0^2}{2(100-r_0^2)}<r,\qquad
   (3.5/r)^4>(1/t+t/3)^7 .
$$
Hence on $|w|=r_0$ the image is in $|z|<r$ and
$\Gamma(\psi(w))\ge 7G_\Omega(w,0)$ by the same circle maximum and $\coth$ estimate. The [Riesz argument](WILSON_FISHER_SOURCE.md#3-from-3-to-1) on the exterior of this circle proves (3). The direct interval evaluation of $4\log(3.5/r)/\log\coth(3\pi^2 r_0/22)$ is between $7.00859$ and $7.00860$.

Run

~~~sh
python3 -B scripts/wilson_square_tangent.py --write
python3 -B scripts/wilson_square_tangent_checks.py
~~~

The [nineteen Lean checks](scripts/CheckWilsonSquareTangent.lean) include the scalar projection identities, first-contact estimates, return comparisons and the rational strip gain. They do not formalize the 9000 segments, the operator analysis or the Green function argument.
