# Direct decay from a message on a later Wilson slice

30 December 2026 (New York) · Conditional proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Three-slice defect](WILSON_THREE_SLICE_ENTROPY.md) · [Fixed resolution](WILSON_FIXED_RESOLUTION_ENTROPY.md) · [Spatial boxes](WILSON_SPATIAL_ENTROPY_BOXES.md)

## 1. One coefficient

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law with $s=Pd$ ticks on each side, $4\mid s$. Write $X_r$ for the complete spatial field at tick $r$, $h=ad$ for a fixed positive integer spacing $a$ in physical units, and $(L,A,B)=(X_0,X_h,X_{2h})$. The argument needs no divisibility of $P$ by $a$. Take $0<\lambda<1/2$. Consider
$$
 C_\lambda=\sup_{V\leftarrow(L,B)}
        [I(V;A\mid L)-\lambda I(V;B\mid L)],
 \qquad \rho=\frac{\lambda}{1-\lambda}.                           \tag{1}
$$
The finite message may use private randomness. In particular $I(V;A\mid L,B)=0$. By the chain rule
$$
 0\le C_\lambda\le {\cal D}_{\lambda,K}(L,A,B)
                         \qquad(K\ge1-\lambda),                     \tag{2}
$$
for the [full three-slice defect](WILSON_THREE_SLICE_ENTROPY.md#1-a-static-inequality-with-a-spatial-error-allowance). No comparison in the opposite direction is assumed.

Use the one-reference pressure, diagonal transfer and interpolation hypotheses of the [reflected increment estimate](WILSON_REFLECTED_INCREMENT.md#1-statement), and the continuum, copy, calendar, M20 and reconstruction inputs of the [local-to-selected argument](WILSON_LOCAL_TO_SELECTED.md#1-statement), all along the same ordered family. Take $a$ large enough for the trace bound $\limsup_d Y(h)\le C_a P^3$ in Perron units. Then
$$
 \boxed{\displaystyle
 \limsup_{P\to\infty}\limsup_{d\to\infty} P^{-3} C_\lambda=0
 \quad\Longrightarrow\quad
 m_{\rm selected}\ge m_\lambda
       :=\frac{1}{2a}\log\frac{1-\lambda}{\lambda}.}              \tag{3}
$$
The mass conclusion refers to the selected theory of those hypotheses. The estimate on the left is open. For example $\lambda=1/3$ would give $(\log 2)/(2a)$. In (3) one may use the infimum over **fixed finite** $K\ge 1-\lambda$ of the ordered upper limits for $\mathcal D_{\lambda,K}/P^3$. The infimum is taken after the limits, by (2). The rate does not deteriorate as $K$ grows.

## 2. Exact correction for a circle

Let $Q$ be the Perron-normalized transfer, $Y(r)=\log\operatorname{Tr}Q^r$ and $f(r)=\mathbb E\log Q^r(X_0,X_r)$ for $1\le r\le s$, including $X_s=X_0$. For positive $r,u$ with $r+u<s$ put
$$
 J(r,u)=I(X_0;X_r\mid X_{r+u})
         =f(r)-f(r+u)-f(s-u)+f(s),\qquad J_j=J(jh,h).             \tag{4}
$$
Indeed the joint cut density is the product of kernels along the cyclic gaps divided by the trace. In the conditional information ratio the complementary gap cancels. A single endpoint has diagonal density $Q^s(x,x)/\operatorname{Tr}Q^s$.

Take $j\ge2$ with $(j+1)h<s$ and the **actual later cut** $V=X_{(j+1)h}$. Given $L,B$, the inside and outside of the intervening arc are independent. Thus this message is allowed in (1), by increasing finite partitions of $V$. At fixed mesh the relevant informations are finite by strict positivity and compactness. Time reversal and translation give
$$
 \begin{aligned}
  I(V;A\mid L)&=J_j,\\
  I(V;B\mid L)&=J((j-1)h,2h)
                  =J_{j-1}+J_j-J(s-2h,h).
 \end{aligned}                                                      \tag{5}
$$
The last identity follows by inserting (4). In particular, the wrap correction has a favorable sign. Substitution in (1) gives
$$
 (1-\lambda)J_j\le\lambda J_{j-1}
                         +C_\lambda-\lambda J(s-2h,h).
$$
Consequently, at every allowed cutoff,
$$
 \boxed{\displaystyle
 J_j\le \rho^{j-1}Y(h)+\frac{C_\lambda}{1-2\lambda}.}             \tag{6}
$$
For the initial value, $f$ is convex on the integer interval and $0\le f(r)-f(s)\le Y(r)-Y(s)$ by the [transfer inequalities](WILSON_THREE_SLICE_LOOPS.md#4-going-from-a-middle-cut-to-its-thin-slab). Hence $f$ is nonincreasing and $J_1\le f(h)-f(s)\le Y(h)$. Subtract $C_\lambda/(1-2\lambda)$ before iterating. This proves (6).

In fact, for (3) it is enough that the **positive part** of the difference in (1) divided by $P^3$ vanish in the ordered upper limit for $V=X_{(j+1)h}$ separately at each fixed $j\ge2$. Use the maximum of the finitely many errors up to that $j$ in (6). This much smaller family of tests is meaningful on the original cuts. The spatial localization below uses the larger defect so that changes of the records can be controlled.

## 3. Spectral consequence and a finite error

For $r+2u+1\le s$, the difference $J(r,u+1)-J(r,u)$ is
$$
 [f(r+u)-f(r+u+1)]-[f(s-u-1)-f(s-u)]\ge0
$$
by convexity. Thus $J(jh,d)\le J_j$ for $(j+2)h\le s$. For fixed $j$ use $q=ja$ in the reflected increment estimate. Its condition $q\le P/8$ holds eventually. For $0<u<v$, real positive-time readings bounded by one in a fixed physical box of radius $w$ and their reflected measures $\nu_F$, let $\varepsilon=\limsup_P\limsup_d C_\lambda/P^3$. We obtain
$$
 \limsup_P\limsup_d\sup_F\nu_F([u,v])
 \le C_{u,w} e^{jav}
          \left(C_a\rho^{j-1}
                         +\frac{\varepsilon}{1-2\lambda}\right)^{1/2}. \tag{7}
$$
The finite-period remainder in that estimate vanishes at fixed $j$. When $\varepsilon=0$ take $j\to\infty$. Since $\sqrt\rho=e^{-a m_\lambda}$, every band with $v<m_\lambda$ disappears. Apply the local-to-selected argument to these signed energy differences. This proves (3).

For $0<\varepsilon<1$, take $j=1+\lceil\log(1/\varepsilon)/\log(1/\rho)\rceil$. Equation (7) gives, for each $v<m_\lambda$,
$$
 \limsup_P\limsup_d\sup_F\nu_F([u,v])
      \le C_{u,v,w,a,\lambda}\,\varepsilon^{(1-v/m_\lambda)/2}.      \tag{8}
$$
A small positive error permits positive spectral weight. A sequence of upper bounds tending to zero at the same $\lambda$ is enough.

## 4. Calibration

For the [pinned Gaussian calculation](WILSON_THREE_SLICE_GAUSSIAN.md#2-the-optimal-coefficients) at mass $\mu>0$, let $t=e^{-a\mu}$ and $w=t^2/(1+t^2)$. At each fixed period and sufficiently fine mesh the conditional squared correlations are bounded by $w$. For any $w<\lambda<1/2$, choose $K\ge\lambda(1-\lambda)/(\lambda-w)$. Then $K w\le\lambda(\lambda+K-1)$, so the full Gaussian defect vanishes. The rate in (3) tends to $\mu$ as $\lambda\downarrow w$, since $(1-w)/w=t^{-2}$. This checks the rate with a single coefficient. It supplies no contraction for an interacting Wilson law.

The [finite checks](scripts/wilson_spatial_entropy.py) compute the conditional informations from four-cut joint arrays and compare them to (4)–(6). The [Lean file](UnifiedTheory/Audit/WilsonSpatialEntropyBounds.lean) checks the scalar recurrence, the floor subtraction and selected bounds used in the linked spatial arguments. Neither check establishes the analytic hypotheses or (3)'s premise.
