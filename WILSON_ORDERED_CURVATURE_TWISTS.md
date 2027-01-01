# Ordered curvature tests on multiple Wilson crossings

27 December 2026 · Proof for review · [Midpoint substitutions](WILSON_MIDPOINT_JACOBIAN.md) · [Disjoint paths](WILSON_TIME_TRANSPORTED_CURVATURE.md)

## 1. Using earlier tested links

Work in the original Wilson probability with the independent auxiliary midpoints and the same time gauges and cost $C_{\rm time}$ as in [the product argument](WILSON_MIDPOINT_JACOBIAN.md#1-setting-and-trace-costs). On each of $k$ tested steps choose a deterministic order on the transverse links. For each slot use
$$
       F_i=\operatorname{Im}(Y_i X_i^{-1}),\qquad S_i=1-\operatorname{Re}(Y_i X_i^{-1}).
$$
Indices $i$ in sums include the step. Let $a_i$ be a finite measurable three-vector using only midpoint variables of **earlier links on this same step**. The coefficients can use midpoints whose curvatures were tested too, and the order can vary between steps. Then
$$
     \boxed{\displaystyle
         \mathbb E\exp\sum_i(a_i\cdot F_i-|a_i|^2/b)
                                  \le C_{\rm time}^{1/2}.}             \tag{1}
$$
For the gauge cost (2) of the product proof require simultaneous covariance of each $a_i$ by conjugation at the tail off the stated set $S$, as in [the transportation argument](WILSON_TIME_TRANSPORTED_CURVATURE.md). In particular the right side is one in stationary time. Ordering only within a step is used.

More generally for $q\ge1$, $\rho=q/(1+q)$,
$$
     \boxed{\displaystyle
        \mathbb E\exp\sum_i
         \left(a_i\cdot F_i-\frac{|a_i|^2}{2b\rho}(1+q S_i)\right)
                                  \le C_{\rm time}^{\rho}.}           \tag{2}
$$
We obtain (1) without the $S_i$ term for $q=1$. The next section derives both results by changing the Gaussian centers on two copies. Formula (2) allows a [near-Gaussian cost](#3-small-individual-weights) when individual weights are small compared with $b$.

## 2. Rotations and a second midpoint law

Use notation within one slot $a=|a_i|$, $u=a_i/a$ when $a>0$, scalar $f=u\cdot F_i$, $C=\operatorname{Re}(Y X^{-1})$, $S_i=1-C$. We can set the rotation to identity when $a=0$ or $a\ge2b\rho$, since in the latter case $a f-a^2/(2b\rho)\le0$. Otherwise choose $t\in[0,1]$ and set
$$
       c=1-t,\qquad s=\sqrt{t(2-t)},\qquad
                         a=2b\rho s(1+q t).
$$
Such $t$ exists uniquely by monotonicity on this interval. Define the unit quaternions $R_\pm=c\pm s u$. At zero rotation all choices give the same maps. In [the product bound (3)](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step) use $\Phi(Z)_i=R_- Z_i$, $\Psi(Z)_i=R_+ Z_i$. They are triangular, with each current rotation determined by earlier midpoint entries. Both preserve Lebesgue measure by iterated rotation. This replaces the two Gaussian centers $X,Y$ by $R_+ X,R_-Y$ in their factors. Write
$$
             M=(X+Y)/2,\qquad M'=(R_+X+R_-Y)/2 .
$$
Let $p_m$ denote the four-dimensional normal density at the midpoint with mean $m$ and covariance $I/(4b)$. The weight in this slot becomes
$$
            W_i=\exp(2bcs f-2bs^2 C)\,\frac{p_{M'}(Z_i)}{p_M(Z_i)} .
$$
Indeed the new relative holonomy has real part $(1-2s^2)C+2cs f$. Integrated step kernels have the required gauge symmetry whenever the coefficients have the stated covariance.

The second weight uses $M''=M-q(M'-M)$ and $V_i=p_{M''}(Z_i)/p_M(Z_i)$. For every fixed original field,
$$
                    \mathbb E[\prod_i V_i\mid\text{field}]=1,
$$
by integration from the last midpoint back on each step. The means of the second law may depend on the entire original field. The earlier-midpoint rule is what is needed here.

The centers satisfy $\rho M'+(1-\rho)M''=M$ and
$$
          |M'-M|^2=t-ct C-st f .
$$
For the second identity write $M'-M=-t M-s u(Y-X)/2$ and use $M\cdot u(Y-X)=-f$. The log of the weighted product is consequently
$$
 \begin{aligned}
 \log(W_i^\rho V_i^{1-\rho})
    &=2b\rho[cs f-s^2 C-(1+q)|M'-M|^2]\\
    &=a f-2b\rho t(2+q t)-2b\rho t(q c-1)S_i.                      \tag{3}
 \end{aligned}
$$
This is an identity when the rotation solves the stated equation. For skipped slots the comparison is directly with zero. For $q\ge1$,
$$
    (2-t)(1+q t)^2-(2+q t)
        =t[3q-1+2q(q-1)t-q^2 t^2]\ge0 .
$$
The bracket is concave with nonnegative endpoint values. Thus $2b\rho t(2+qt)\le a^2/(2b\rho)$ and $2b\rho t(qc-1)\le q a^2/(2b\rho)$. For $q=1$ the last coefficient is nonpositive. Use the resulting pointwise lower bounds in (3), multiply over all slots, and apply Hölder to $\prod W_i$ and $\prod V_i$ with weights $\rho$ and $1-\rho$. This proves (1) and (2).

## 3. Small individual weights

Suppose $|a_i|\le A_i$ for deterministic bounds with $\max A_i\le b/(4q)$ and $q\ge1$. Then
$$
      \boxed{\displaystyle
          \mathbb E\exp\sum_i a_i\cdot F_i
             \le C_{\rm time}^{\rho^2}
               \exp\left[(1+1/q)^2(1+2q/b)
                               \sum_i\frac{A_i^2}{2b}\right].}        \tag{4}
$$
Indeed apply (2) to $a_i/\rho$, enlarge the internal penalty to the one using $A_i/\rho$, and use Hölder again with weights $\rho,1-\rho$ to remove it. The deterministic part costs $\sum A_i^2/(2b\rho^2)$. For the other factor the exponential moment to estimate before raising to power $1-\rho$ has coefficients
$$
        b v_i S_i,\qquad v_i=\frac{q A_i^2}{2 b^2\rho^2(1-\rho)}
                    \le4q^2 A_i^2/b^2\le1/4 .
$$
All marked faces contain the clock axis and are distinct. The [common-axis Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) in the original law gives log moment at most $-\frac32\sum_i\log(1-v_i)\le2\sum_i v_i$. The same holds in stationary time by taking the time period to infinity. This gives (4).

For $A_i\le C_0\sqrt b$ and $b$ large one can take $q=\sqrt b/(4\max(1,C_0))$, giving the Gaussian exponent with multiplier $1+O_{C_0}(b^{-1/2})$. For unbounded coefficients (1) controls the compensated expression directly. Neither assertion takes coefficients adapted to earlier **time steps** or to the original endpoints $X,Y$ at will.
