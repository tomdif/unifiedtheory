# How close opposite-cut information is to the thermal pressure

26 December 2026 (New York) · Finite comparison and limiting consequence · [Gemini Route B MH2J §4](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2J_BE_RADIUS_Q4_CRUSH_Q3_BIANCHI_AND_322_PRESSURE.md#4-block-2b--exact-information-theoretic-sandwich--free-field-identity-for-openai-322-wilson_projected_pressure_densitymd) · [Earlier information bound](WILSON_BULK_TRACE.md#5-energy-counts-and-information-on-the-two-complete-cuts) · [Projection](WILSON_PROJECTION_AREA.md)

[Exact finite checks](scripts/wilson_antipodal_information.py) · [Point counts and entropy brackets](data/wilson_antipodal_information.json)

## 1. Two-sided estimates

Take an even thermal clock $u=2s$ in ticks, Perron-normalized self-adjoint positive semidefinite transfer $Q$ with nonnegative integral kernel and finite $z(u)=\operatorname{Tr}Q^u$. Write $Y=\log z$, $B(u)=2Y(u)-Y(2u)$. In the Wilson law the joint density of opposite complete cuts is $w(x,y)=M(x,y)^2$, with $M=Q^s/\sqrt{z(u)}$. The marginal $p$ is the diagonal of $L=M^2$. For $\alpha>0$ use the Rényi divergence $I_\alpha$ of $w$ relative to $p\otimes p$, including ordinary mutual information $I_1$ by continuity. This convention uses the actual marginals with no optimization over product laws. The formulas below apply directly to strictly positive continuous kernels on compact probability spaces and to finite matrices (discard zero marginals). In particular
$$
 \boxed{\displaystyle
   Y(u)\le I_{1/2}\le 3Y(u)-2Y(3u/2)\le3Y(u),\qquad
   Y(u)\le I_1\le Y(u)-uY'(u).}                                   \tag{1}
$$
Use an earlier finite trace for the Shannon entropy bound. The first upper bound is sharp, even with a nondegenerate top eigenvalue. Indeed if $a=\sqrt p$ then
$$
 e^{-I_{1/2}/2}=\langle a,Ma\rangle,\qquad
 \operatorname{Tr}M^3\le\langle a,Ma\rangle\le\|M\| .
$$
For the lower comparison on the affinity use $L(x,y)\le a(x)a(y)$ and nonnegativity of $M(x,y)$. This is the diagonal argument of [the positive-vector estimate](WILSON_THERMAL_DIAGONAL_VECTOR.md). The upper comparison is the one in MH2J. Equality in $Y\le I_{1/2}$ holds exactly when $a$ lies in the Perron space. Diagonal matrices give equality in the other comparison. Sending the smaller entry of a two-entry normalized diagonal matrix to zero makes $I_{1/2}/Y$ approach three. Finite examples with zeros in the kernel can be made strictly positive by adding a small positive constant and renormalizing.

More generally for $0<\alpha<1$,
$$
 \boxed{\displaystyle
  \min\{1,\alpha/(1-\alpha)\}\,Y(u)
    \le I_\alpha\le
           \frac{(2-\alpha)Y(u)-Y((2-\alpha)u)}{1-\alpha}.}          \tag{2}
$$
The right side is the order $2-\alpha$ entropy of the eigenvalue probabilities $\lambda_i^u/z(u)$. Nonintegral clocks in the bound are spectral powers only. Both constants multiplying $Y$ alone, after dropping the subtracted term, are best possible for general positive transfers. For $1<\alpha<2$ the same entropy upper formula holds when the earlier trace is finite.

For the lower bound use monotonicity in $\alpha$ above $1/2$. Below $1/2$ put $J=w/(p\otimes p)$ and apply Jensen to $\mathbb E_{p\otimes p}(\sqrt J)^{2\alpha}$ with the concave power $2\alpha$. This is at most $\exp(-\alpha Y)$.

For the upper bound, here are details for $0<\alpha<1$ complementing the earlier information bound. At fixed $y$ put $v_y(x)=\sqrt{w(x,y)/p(y)}$, a unit vector, and let $D_y$ multiply by $p(x)/v_y(x)^2$. The quadratic form order $L\le D_y$ follows from $|L(x,x')|\le\sqrt{p(x)p(x')}$ and
$$
             \left(\int |f|\sqrt p\right)^2
                       \le \int |f|^2 p/v_y^2 .
$$
For $0<\beta=1-\alpha<1$ use $L^\beta\le D_y^\beta$. This follows by integrating the resolvent order for $1-t(L+t)^{-1}$ and $1-t(D_y+t)^{-1}$ against $t^{\beta-1}dt$ and dividing by the positive scalar normalization. Testing on $v_y$ and averaging over $p(y)dy$, using $\int v_y\otimes v_y\,p(y)dy=L$, gives
$$
   \operatorname{Tr}L^{1+\beta}
      \le \int w(x,y)^{1-\beta}p(x)^\beta p(y)^\beta\,dx\,dy .
$$
Taking logarithms and dividing by $-\beta$ proves the result. For zeros in finite matrices use approximation. For $\alpha>1$ integrate the inverse resolvents as in (6) of the earlier information proof. The ordinary mutual information upper bound follows by passage to order one.

## 2. Why the factor two in the Shannon test is sharp even at small pressure

For arbitrary positive transfers the phase-space comparison in MH2J gives $B\le2I_1$. One two-state example shows $B\le I_1$ fails. We can settle the sharp universal factor, **including along sequences with $Y\downarrow0$**, by using an explicit family of finite incidence matrices. The examples here use clock $u=2$. They do not assume a local four-dimensional Wilson representation or positive entrywise roots of the transfer.

Let $q$ be an odd prime and $d$ a nonsquare in $\mathbb F_q$. Take the isotropic lines in dimension six for
$$
             x_1x_2+x_3x_4+x_5^2-d x_6^2 .
$$
Join distinct lines if they are orthogonal in the polarized form. Write $A$ for the symmetric adjacency matrix. We need four counts
$$
    N=(q+1)(q^3+1),\qquad k=q(q^2+1),\qquad
    \lambda=q-1,\qquad \mu=q^2+1,                                 \tag{3}
$$
respectively the number of lines, number of neighbors, common neighbors of adjacent lines and common neighbors of distinct nonadjacent lines.

Here is a direct verification. In dimension two the last summand has only the zero isotropic vector. Adding a hyperbolic pair to a space of dimension $n$ with $Z$ zeros gives $(q-1)q^n+q Z$ zeros, since the number of solutions of $xy=c$ is $q-1$ at nonzero $c$ and $2q-1$ at zero. Apply twice, remove zero and divide by $q-1$ to get $N$. There cannot be a totally isotropic three-space. In a basis extending one, the polarized Gram matrix would have blocks $0,C,C^\top,D$ with invertible $C$ and determinant $-(\det C)^2$, whereas the displayed form has polarized determinant $-4d$.

A nonorthogonal pair of isotropic lines spans a hyperbolic plane. Its orthogonal complement has dimension four and contains an isotropic line, as follows. In any nondegenerate space of dimension at least three, diagonalize and solve $a x^2+b y^2=-c$ on three nonzero coefficients. The sets $a x^2$ and $-c-b y^2$ have cardinality $(q+1)/2$ and intersect. Split off the resulting hyperbolic pair by choosing a dual vector and subtracting a multiple of the null vector to make that dual null as well. The last two-dimensional summand has to be anisotropic by the exclusion of an isotropic three-space. The preceding counting recurrence therefore gives $q^2+1$ isotropic lines in the four-dimensional complement. This proves $\mu$. The quotient of a single line's perpendicular space by that line has the same four-dimensional type by splitting off its hyperbolic partner. Each isotropic quotient line lifts to $q$ other lines in a plane through the original one, proving $k$. Adjacent lines span an isotropic plane, whose only common neighbors are the other $q-1$ lines in it. This proves (3).

With $J$ the all-ones matrix define
$$
               C=J-A+(q-1)I,\qquad Q=C/(q^4+q).
$$
The row sum of $C$ is $q^4+q$. Its diagonal is $q$, adjacent entries are zero and all other entries are one. On the constants' orthogonal complement the equation $A^2=(k-\mu)I+(\lambda-\mu)A+\mu J$ gives eigenvalues of $A$ in $\{q-1,-q^2-1\}$. Thus $Q$ is positive semidefinite with Perron value one and all other eigenvalues in $\{0,(q^2+q)/(q^4+q)\}$.

The squared row norm of $C$ is $S=q^4+q^2$, the marginal is uniform, and the conditional probabilities in the joint law are $C_{ij}^2/S$. Consequently
$$
 Y(2)=\log\frac{N S}{(q^4+q)^2},\qquad
 I_1=\log\frac{N}{S}+\frac{2q^2}{S}\log q,\qquad
 z(4)-1=\left(\frac{q^2+q}{q^4+q}\right)^2 (z(2)-1).
$$
In particular $Y(2)=1/q+O(q^{-2})$, $I_1=1/q+O(q^{-2}\log q)$, and $Y(4)=O(q^{-5})$. Hence
$$
                         B(2)/I_1\ \longrightarrow\ 2 .
$$
The [finite checks](scripts/wilson_antipodal_information.py) enumerate all 291,606 distinct unordered point pairs for $q=3,5$, and bracket the entropy ratios with rational remainders for eight primes. For example $1.99994873943504<B/I_1<1.99994873943505$ at $q=1{,}000{,}003$. The asymptotic assertion follows from the formulas above.

All inequalities are continuous under sufficiently small positive regularization of each finite matrix. One may first add $\epsilon(I+J)$ and divide by the new row sum, choosing $\epsilon\downarrow0$ at each $q$ to preserve these limits. This produces entrywise strictly positive, positive definite matrices.

## 3. Sharpness for the Rényi bounds

At clock two a diagonal transfer with probabilities $(1-\epsilon,\epsilon)$ gives equality in the entropy upper bound in (2). Dividing by $-\log(1-\epsilon)$ and letting $\epsilon\downarrow0$ gives $(2-\alpha)/(1-\alpha)$ for every fixed $\alpha<1$. The examples of §2 and $Y\le I_{1/2}\le I_\alpha\le I_1$ settle the lower constant for $1/2\le\alpha<1$.

For $0<\alpha<1/2$ fix $0<\delta<1$ and use a normalized matrix
$$
 M=\sqrt\delta\,J/n+\sqrt{(1-\delta)/(n-1)}\,(I-J/n).
$$
For $n>1/\delta$ it is entrywise positive, has Hilbert–Schmidt norm one and top eigenvalue $\sqrt\delta$. Take $Q=M/\sqrt\delta$ at clock two, so $Y=-\log\delta$. The marginal is uniform. Off the diagonal the likelihood ratio $n^2M_{ij}^2$ tends to $\delta$. The diagonal contributes at most $O(n^{\alpha-1})$ to its order-$\alpha$ moment under the product. Thus $I_\alpha/Y\to\alpha/(1-\alpha)$. This attains the other lower constant in the limit.

## 4. Implication for the pressure test

For every fixed order $0<\alpha<1$ equation (2) compares information and $Y$ within two universal positive factors. It survives division by $P^3$ and ordered upper limits at any fixed physical clock. Under the extra hypotheses of [the area comparison](WILSON_PROJECTION_AREA.md) this proves that each such information density, the fully projected log-ratio density and $u\,p_1(u)$ all have the **same upper and lower exponential rates** on any common sequence of clocks. For the Shannon case use convexity in (1) to get, for $u>h>0$,
$$
       I_1(u)\le Y(u)+(u/h)[Y(u-h)-Y(u)] .
$$
This suffices for equality of upper and lower rates on the whole even physical progression by taking $h=2$ and translating indices. The distinction about a sparse subsequence matters in this last use of an earlier clock.

In particular an exponential upper bound on any one of the Rényi densities would be sufficient for [the pressure criterion](WILSON_PROJECTED_PRESSURE_DENSITY.md) and hence, with its stated field inputs, [the selected-theory conclusion](WILSON_LOCAL_TO_SELECTED.md). No such bound is deduced here. The examples rule out an improvement using only positivity and arbitrary transfers. They leave open stronger comparisons that use the full long-clock geometry or the specifics of the Wilson measure.

