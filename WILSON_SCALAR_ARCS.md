# Which scalar modes can carry a separated correlation?

25 December 2026 AST · Proof for review · [Weighted inverse](WILSON_ARC_WEIGHT.md) · [Scalar flow](WILSON_SCALAR_FLOW.md) · [Application to proposed lifts](WILSON_LIFT_BUDGET.md)

## 1. A finite-volume estimate

Use a smooth strictly positive probability density on a finite product of compact connected link manifolds without boundary. In its weighted space let $H=d^*d$ on functions and $A=dd^*+d^*d$ on one-forms. Use the link decomposition and the off-diagonal bound (2) of the [scalar flow proof](WILSON_SCALAR_FLOW.md#2-a-weighted-resolvent-estimate-without-a-one-form-gap). In detail, assign distances $0\le r_i\le s$, with $r=0$ on one list and $r=s$ on another. Assume
$$
 \max_i\sum_{l\ne i}\|A_{il}\|[\cosh(m(r_i-r_l))-1]
                   \le J(\cosh m-1)\quad(m>0).                      \tag{1}
$$
Here $J>0$ and the blocks are operators on the weighted one-form spaces. On a periodic Wilson lattice in the unit sphere metric with plaquette coefficients of modulus at most $b$, take **$J=3b$** and $r_i$ the clipped time distance from the first list of link midpoints. The distance $s>0$ can be any lower bound on the time separation of the two lists, in either order around the circle. This follows by counting the twelve half-steps for a time link and the four half-steps and two full steps for a spatial link. Use periods at least four.

Take centered real $L^2$ functions $F,G$ of the respective lists. Write $M_t=H/(H+t)$ and $m=\operatorname{arcosh}(1+t/J)$. Then for $t>0$
$$
 \boxed{\displaystyle
  |\langle F,M_t G\rangle|\le\operatorname{sech}(ms)
      \sqrt{\langle F,M_t F\rangle\langle G,M_t G\rangle}.}           \tag{2}
$$
There are no factors for the area, the number of links or their gradient norms. The same argument works for an auxiliary local operator $A\ge0$ satisfying $A d=d H$ and (1) with $d$ supported on the given lists. In particular the proof works with heat bath residuals as in [the four-link application](WILSON_ARC_WEIGHT.md#3-applying-the-lemma). A positive one-form gap is unnecessary.

**Proof.** Set $W_i=e^{m r_i}$. Relative to $A\ge0$, the Hermitian part of $WAW^{-1}$ changes just the off-diagonal blocks by the multipliers in (1). Its lower bound is $-t$ by the row test. Thus $W(A+t)W^{-1}$ and its inverse have nonnegative real part. The weights preserve the operator domain since the diagonal part commutes with them and off-diagonal blocks are bounded. Inverse positivity follows by evaluating the original quadratic form at the inverse image. On $dF,dG$ the diagonal entries of the symmetric part of the inverse are the two diagonal terms in (2), since $d^*(A+t)^{-1}d=M_t$. The off-diagonal entry is $\cosh(ms)\langle F,M_tG\rangle$. Use the determinant. This argument first uses smooth functions. Approximation in the two marginal $L^2$ spaces suffices since $0\le M_t\le I$.

## 2. A low mode forced by one pair

Assume $\|F\|,\|G\|\le1$ and $|\langle F,G\rangle|\ge a>0$. Choose
$$
  t=J\left(\cosh\frac{\operatorname{arcosh}(2/a)}{s}-1\right),\qquad
  P=\mathbf1_{(0,4t/a]}(H).
$$
Then
$$
              \boxed{\ \|PF\|\,\|PG\|\ge a/4.\ }                   \tag{3}
$$
Indeed the term with $M_t$ costs at most $a/2$. In the complementary multiplier $t/(H+t)$ the high part costs at most $a/(4+a)$, and constants do not contribute. Thus $f=PF/\|PF\|$ has mean zero, unit variance, overlap at least $a/4$ with $F$, and
$$
                   \mathcal E(f)=\|df\|^2\le 4t/a.                 \tag{4}
$$
It belongs to every closed reducing subspace containing $F$, including its gauge and center symmetry sector in Wilson theory. When $s\ge1$, (4) is at most $4J(2/a-1)/(a s^2)$ by the power series. The projection keeps a nonzero overlap even when the ordinary spectral infimum comes from a completely different mechanism.

For a gap upper bound alone one can improve the constant. With unit vectors and $\lambda$ a lower bound on the positive spectrum seen by both, put $p=\langle F,M_tF\rangle$, $q=\langle G,M_tG\rangle$. By (2) and Cauchy–Schwarz,
$$
 |\langle F,G\rangle|\le \operatorname{sech}(ms)\sqrt{pq}+\sqrt{(1-p)(1-q)}
 \le 1-(1-\operatorname{sech}(ms))\frac{\lambda}{\lambda+t}.         \tag{5}
$$
The last step uses the two arithmetic means and $p,q\ge\lambda/(\lambda+t)$. For example at the [first arc crossing](WILSON_ARC_CALIBRATION.md#2-the-test-on-a-single-cube) the maximizing pair can be gauge invariant. Taking $ms=2$, $s=D$ gives $\lambda\le3b(\cosh(2/D)-1)/(1-2\operatorname{sech}2)$. Hence a gauge-invariant scalar mode of energy at most $13b/D^2$ exists for all sufficiently large $D$. This statement uses the first crossing only and is unconditional.

## 3. Exponential estimate with a scalar cutoff

For $Q>\lambda>0$ put
$$
   M=\operatorname{arcosh}(1+(Q-\lambda)/J),\quad
   \Phi(z)=(1+z/Q)\cosh(Ms\sqrt{z/Q}),\quad
   P_-=\mathbf1_{(0,\lambda)}(H).
$$
Then
$$
 \boxed{\displaystyle
 |\langle F,G\rangle|\le \|P_-F\|\,\|P_-G\|
     +\frac{1+2(1+\sqrt2)Q/(Q-\lambda)}{\Phi(\lambda)}
            \|F\|\,\|G\| .}                                        \tag{6}
$$
The fine spectral measure can also be retained as in (8) below. For a scalar gap $\lambda$ take $Q=2\lambda$ for an explicit exponential bound. As $\lambda/J\to0$ the choice $Q=\sqrt{\lambda J}$ gives exponent $(1+o(1))\sqrt{2\lambda/J}$ with bounded prefactor. This holds uniformly over the two lists and the functions. A spectral bound on only one of the two readings suffices.

**Proof.** On $z=Qe^{2i\theta}$, $|\theta|<\pi/2$, let $u=\cos\theta$, $v=\sin\theta$, $W_i=e^{u M r_i}$. Use the angular estimate in [§2 of the scalar flow proof](WILSON_SCALAR_FLOW.md#2-a-weighted-resolvent-estimate-without-a-one-form-gap) at zero slack. It requires $A\ge0$, (1), and the product metric formula for the off-diagonal blocks or its bounded block analogue. The operator
$$
                   e^{-i\theta} W(A-\lambda+z) W^{-1}
$$
has nonnegative real part. In fact compare with $u U A U^*$, $U_i=e^{-iv M r_i}$. At $x=M(r_i-r_l)$ the block difference apart from the shift has modulus multiplier at most $u(\cosh x-1)$, because
$$
       \cosh(ux)-i(v/u)\sinh(ux)-e^{-ivx}
$$
has zero initial value and derivative, and applying $\partial_x^2-u^2$ gives $e^{-ivx}$. The shift contributes $u(Q-\lambda)$, covering the row sum exactly. Invertibility follows from the unweighted spectrum.

Write $\nu_{FG}$ for the scalar spectral measure between $F,G$ and
$$
    h(z)=\langle dF,(A-\lambda+z)^{-1}dG\rangle
         =\int\frac{x}{x-\lambda+z}\,d\nu_{FG}(x).
$$
On the circle the scalar multiplier has modulus at most $1/u$, since the rotated denominator has real part $u(x+Q-\lambda)$. Therefore $|h(z)|\le\|F\|\|G\|/u$. Now take the Hermitian part of the inverse on $dF,dG$. The two diagonal entries are at most $\|F\|^2/u,\|G\|^2/u$. For real readings the two unweighted matrix elements agree by symmetry, without conjugation. With $w=e^{i\theta}h(z)$, $y=uMs$, the off-diagonal entry equals $(e^{-y}w+e^y\bar w)/2$ and has modulus at least $\sinh y\,|w|$. By the determinant,
$$
  |h(z)|\le \frac{\|F\|\|G\|}{u}\min(1,1/\sinh y)
          \le \frac{1+\sqrt2}{u} e^{-y}\|F\|\|G\| .                \tag{7}
$$
Use the switch at $\sinh y=1$. This also handles $y=0$ by continuity.

Integrate $\Phi(z) h(z)/(z-\lambda)$ on $|z|=Q$ with factor $1/(2\pi i)$. We have $|\Phi(z)|\le2u e^y$, so (7) gives
$$
 \left|\Phi(\lambda)\langle F,G\rangle-
      \int_{(0,\lambda+Q]}\Phi(\lambda-x)\,d\nu_{FG}(x)\right|
 \le\frac{2(1+\sqrt2)Q}{Q-\lambda}\|F\|\|G\| .                      \tag{8}
$$
Here the two residues for a fixed $x>0$ are at $\lambda$ and, if inside, $\lambda-x$. At $x=\lambda+Q$ the second is removable. Fubini follows from the same $1/u$ bound with the zero at $-Q$ and finiteness of the variation. On $[\lambda,\lambda+Q]$ the factor has modulus at most one, and below $\lambda$ at most $\Phi(\lambda)$. This proves (6), again extending by density. If the scalar space has additional zero modes, include them in $P_-$ and in the integral in (8). At $x=0$ the two terms on the left cancel identically.

## 4. Meaning for a pinned law

Both arguments use only the law on which $H$ acts. They can therefore be used in a fixed conditional law with frozen exterior and fixed pin values, with the **actual** mixed derivatives in (1). For interactions of range $R$ use position in units $R$, with $J$ the maximum absolute off-diagonal row sum. For longer interactions one can replace $J(\cosh m-1)$ by the actual row cost and choose $m$ or $M$ to fit the same shift. If a frozen region has small scalar eigenvalues, (6) allows a separate estimate of the projection of the interior reading on them. Simply conditioning on a good event can change the generator and domain. Equations (2) and (6) do not prove that good-event estimates suffice for the full law.
