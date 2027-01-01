# A conditional correlation bound on four consecutive cuts

27 December 2026 (New York) · Projection calculation for review · [Agreement on longer bridges](WILSON_BRIDGE_AGREEMENT.md) · [Physical rate](WILSON_SHARP_TIME_RATE.md)

## 1. The only numerical input

On an ordinary Wilson cube take the full fine spatial cuts $X_i$ at physical times $i\ell$ for a fixed integer $\ell>0$. Use the ordered mesh and volume limits, with a fixed finite number of cuts throughout. Only translation invariance and the circular Markov property are needed in this part. No ground-state normalization or agreement of histories at different spatial sizes is needed.

Consider four consecutive cuts
$$
               I=(X_0,X_3),\qquad X=X_1,\quad Y=X_2.
$$
Assume that for some $0<\rho<1/2$, every real $|A(X,I)|\le1$ satisfies
$$
 \boxed{\displaystyle
   \|\mathbb E[A\mid Y,I]-\mathbb E[A\mid I]\|_2^2
           \le \rho^2\|A-\mathbb E[A\mid I]\|_2^2+\epsilon ,
                    \qquad \overline{\lim}\ \epsilon=0 .}         \tag{1}
$$
Here $\overline{\lim}$ is the ordered upper limit. Impose this also in reverse order, automatic for a reflection-invariant chain. This is an **open** quantitative hypothesis on the Wilson law. The error is uniform over the bounded tests at each mesh. Equivalently one can use (2) of [the common-record calculation](WILSON_PREDICTION_DYNAMICS.md) with fraction $1-\rho^2>3/4$. Exceptional pins are allowed, as is a vanishing additive allowance on every bounded test. In a formulation using covariance suprema no exceptional-set selection is necessary.

Take an interval of $m\ge2$ interior cuts, with both endpoints retained. On its law define $P_i$ as conditional expectation given all cuts except the interior cut $i$ and $D_i=1-P_i$. For bounded real $f$, $|f|\le1$, write
$$
          u_i(f)=\|D_i f\|_2,\qquad
             P=m^{-1}\sum_{i=1}^m P_i .
$$
Here $P$ denotes the random single-site update, not the physical side of the cube. Let $J$ denote the adjacency matrix of the path on these $m$ sites. The following componentwise bound is finite:
$$
     \boxed{\displaystyle
          u(P f)\le \left[(1-1/m)I_m+(\rho/m)J\right]u(f)
                      +\frac{2\sqrt{\epsilon}}{m\rho}\mathbf1 .}         \tag{2}
$$
The linear coefficient matters. Replacing $\rho$ by a multiple of $\rho$ here would change the threshold.

## 2. The two neighboring projections

Let $i,j$ be neighbors and $Q$ condition on everything except these two sites. Given all the other sites the law of the pair depends only on the two endpoints adjacent to it and is just the conditional law of $X,Y$ in (1). Conditional on the two endpoints the remaining external sites are independent of the pair. Thus (1) applies to tests also depending on the external sites, without increasing the integrated error. For example generate those sites conditionally on the endpoints from an auxiliary independent uniform variable. For each fixed seed use (1) on a deterministic test, then integrate the seed. This does not condition the inequality on an arbitrary value of the pins.

Put $a=P_i f-Q f,\ b=P_j a$. By (1) on $P_i f$,
$$
       w=\|b\|_2^2\le \rho^2 v+\epsilon,\qquad v=\|a\|_2^2.
$$
We have $\langle a,P_i b\rangle=w$ and $\|D_j P_i f\|_2^2=v-w$. Consequently, for $v>0$,
$$
   \|D_i P_j P_i f\|_2^2=\|D_i b\|_2^2
        \le w-w^2/v\le \rho^2(v-w)+\epsilon .                      \tag{3}
$$
The last inequality follows by multiplying the bound on $w$ by $(v-w)/v$. The result is trivial for $v=0$.

Write $s=\|D_jP_i f\|_2$. Orthogonality gives
$$
      s^2=\langle D_j P_i f,D_j f\rangle
                        +\langle D_i P_j P_i f,D_i f\rangle
          \le s\,u_j(f)+\sqrt{\rho^2s^2+\epsilon}\ u_i(f).
$$
If $s\le \rho u_i(f)$ the following estimate is automatic. Otherwise divide by $s$ and use $u_i(f)/s<1/\rho$ to get
$$
              u_j(P_i f)\le u_j(f)+\rho u_i(f)+\sqrt\epsilon/\rho.
$$
We also have $u_i(P_i f)=0$. At nonneighbors the projections commute by conditional independence given the remaining cuts, so $u_j(P_i f)\le u_j(f)$. Averaging, by the triangle inequality, proves (2).

## 3. Inverting the path matrix

Put $B=(1-1/m)I_m+(\rho/m)J$. It has nonnegative entries and row sums at most $1-(1-2\rho)/m<1$. All iterates remain bounded by one. Thus for any fixed $m,T$,
$$
 \begin{aligned}
  u(P^T f)&\le B^T u(f)+o(1)\mathbf1,\\
  |\langle f-P^T f,g\rangle|
     &\le \frac1m\sum_{t=0}^{T-1}u(g)^\top u(P^t f)
        \le u(g)^\top(I_m-\rho J)^{-1}u(f)+o(1)
 \end{aligned}                                                     \tag{4}
$$
for $|g|\le1$. The superscript $T$ denotes power, $\top$ denotes transpose. The first error is at most $2\sqrt\epsilon/[\rho(1-2\rho)]$ uniformly in $T$, and the second is at most $T$ times that bound. We used the identity $1-P=m^{-1}\sum_i D_i$ and the projection property.

For $r=(1-\sqrt{1-4\rho^2})/(2\rho)\in(0,1)$ we have
$$
         0\le[(I_m-\rho J)^{-1}]_{ij}
                       \le\frac{r^{|i-j|}}{\sqrt{1-4\rho^2}} .
$$
Indeed each entry of each power of $J$ counts walks staying in the path and is bounded by the count on the integer line. The displayed line kernel solves the inverse equation by $r=\rho(1+r^2)$ off the origin and $1-2\rho r=\sqrt{1-4\rho^2}$ at the origin. The inverse on bounded sequences is unique by $2\rho<1$.

Taking the ordered limits in (4) and then $T\to\infty$ gives the rate for the part lost under the updates. One must still identify the part retained. A finite-mesh statement that the kernel of the update generator consists just of functions of the pins is insufficient, since the order of limits matters. The [next argument](WILSON_BRIDGE_AGREEMENT.md) supplies a separate qualitative test for precisely this step.

