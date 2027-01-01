# An additive gauge field with fast conditional updates and a slow ball response

30 December 2026 (New York) · Analytic control for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Wilson network estimate](WILSON_CONNECTED_LINK_CHAINS.md) · [Ball test](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies)

## 1. What the example tests

The [earlier sign example](WILSON_SHRINKING_BALL.md#6-why-equal-mean-energies-alone-do-not-prove-the-test) has a conditional two-link gap of order $d^{-2}$. The Wilson pair and network estimates exclude that explanation for a large response. Here every induced free graph of maximum degree three has conditional one-link update gap at least $3/8$, at **all** exterior values. Every cofacial pair has maximal conditional correlation $1/6+o(1)$. The readings are invariant under additive vertex gauge changes.

Even these properties, together with equal averaged energies and the local Gram symmetries, allow failure of the full analogue of [test (7)](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies). In the uniform example the zero-slack test with $\sigma=0$, $\alpha>0$ fails. Slightly alternating plaquette weights give failure also for any allowed fixed $\sigma$.

This is an **additive quadratic gauge model**. It has compactified flat directions, a real curl and no non-Abelian color transport. In particular the alternating weights are chosen data, not fluctuations derived from the Wilson action. The example does not disprove any $SU(2)$ estimate. Its purpose is to isolate a logical limitation of local conditional gaps.

## 2. The field and its conditional updates

Use an even periodic four-dimensional torus with $n=(P d)^4$ sites at fixed large physical period $P$, and $N=4n$ positive links. Let $C$ be the oriented plaquette curl, $X\mapsto CX$ on real link arrays. Take $d$ through powers of two and fix any dyadic $0<r\le1$. Put $t=r d^{-3}$ and use the state space and probability
$$
      \mathbb R^N/\Gamma,\qquad
      \Gamma=(2\pi d^4)(\ker C\cap\mathbb Z^N),\qquad
      d\mu\ \propto\ e^{-X^\top M X/2}\,dX,\qquad
                         M=C^\top W C/6 .                           \tag{1}
$$
Here $W$ is diagonal in faces and strictly positive. The period is independent of $r$. We have $td^4=rd$ integral eventually for each fixed dyadic $r$. The integer kernel spans the real kernel by rational row reduction. Thus the measure is uniform on a finite-volume torus of flat coordinates and Gaussian on its orthogonal complement. It is invariant under all site gradients. Both $MX$ and the curls are well-defined on the quotient.

To omit links in a set, project to the remaining coordinates modulo the projected lattice. This projection is well-defined, and the projected lattice is discrete since it lies in a scaled integer lattice. A fiber consists of translates along the omitted coordinate space modulo its intersection with $\Gamma$. Conditional measure there is the restriction of (1) with translation-invariant volume. This follows by ordinary linear disintegration on the covering space, or by choosing fundamental domains first in the exterior and then in the kernel of the projection. In particular a positive definite restricted precision gives an ordinary Gaussian conditional with arbitrary shifted mean. For one link with $M_{ii}=1$ the resampling increment is a real normal of mean $-(MX)_i$ and variance one. Noncofacial updates commute.

Choose a distinguished direction $\mu$ and independent signs $\eta_\nu=\pm1$ for $\nu\ne\mu$. Write $s_\nu(x)=\eta_\nu(-1)^{x_\nu}$. For $0\le\delta\le1/4$ use face weights indexed at the positive base point $x$,
$$
 W_{\mu\nu}(x)=1+\delta s_\nu(x),\qquad
 W_{\nu\lambda}(x)=1-\tfrac\delta2(s_\nu(x)+s_\lambda(x))
                       \quad(\nu,\lambda\ne\mu,\ \nu\ne\lambda).    \tag{2}
$$
The order of the two axes does not matter. Each link has incident weight exactly six. In direction $\mu$ opposite signs cancel. In direction $\nu\ne\mu$ the two $\mu\nu$ faces contribute excess $2\delta s_\nu$, canceled by the two other pairs, each contributing $-\delta s_\nu$. Hence $M_{ii}=1$ everywhere. Distinct cofacial entries of $M$ have absolute value $W_p/6$ from their unique shared face. Other off-diagonal entries vanish.

Use the independent product over all $4\cdot 2^3$ choices of $\mu,\eta$ as **one** law. One link update resamples that link in every copy. A passive uniform seed selects the copy to read. This makes translations and signed coordinate permutations preserve the averaged Gram entries without changing the law during any comparison. At $\delta=0$ one may simply take one field and use the seed to choose its direction.

On an induced graph of maximum degree three each restricted precision is positive definite by diagonal dominance. The pair conditional correlation for one copy is $|M_{ij}|$, by the two-dimensional Gaussian precision formula and the Hermite expansion. For the product take the largest such correlation, since the conditional expectation is a tensor product with unit constant singular values. Therefore [the projection estimate (5)](WILSON_CONNECTED_LINK_CHAINS.md#2-from-intervals-to-the-graph) gives a gap at least
$$
                     1-3(1+\delta)/6\ \ge\ 3/8 .                    \tag{3}
$$
No separation of junctions or typical exterior is needed here.

## 3. An invariant bounded reading

In the chosen copy set
$$
         h=\sin Y,\qquad Y=t\sum_x X_{x,\mu}\pmod {2\pi}.
$$
The sum of each gradient telescopes, and the lattice in (1) changes $Y$ only by integer multiples of $2\pi$. Adding a constant flat field in direction $\mu$ shows $Y$ is uniform and independent of $MX$. All residuals outside direction $\mu$ are zero. Within that direction,
$$
 \begin{split}
    P_i e^{iY}&=e^{-t^2/2}\exp(iY-it(MX)_i),\\
    G_{ij}:=\langle Q_i h,Q_j h\rangle
      &=\tfrac12(1-2e^{-t^2}+e^{-2t^2+t^2 M_{ij}}),\\
    g:=G_{ii}&=(1-e^{-t^2})/2,\qquad
                     G_{ij}=g M_{ij}+O(t^4).
 \end{split}                                                        \tag{4}
$$
Indeed the covariance of $MX$ is $M$ on the Gaussian complement and averaging the common uniform phase gives the factor $1/2$. The error is uniform in the indices, including the diagonal. For distinct noncofacial links in this direction $G_{ij}=(1-e^{-t^2})^2/2$. The passive mean gives $d^6\overline{\|Q_i h\|^2}=d^6g/4\le1/8$ at every link. Transverse translations flip signs in (2), and axis reflections reverse the relevant positive faces with the corresponding shift of their base point. These act by permutations of the copies and possibly negation of $h$, preserving the averaged Gram entries.

The ambient generator $L=d^2\sum Q_i$ also satisfies $\|Lh\|^2=O_P(1)$ since the constant $\mu$-field is in $\ker M$ and the total error in $d^4\sum G_{ij}$ is $O(d^4 n^2 t^4)$. Thus the example already concerns bounded-energy ambient readings. We use the analogue of the test with ambient conditionals, without any Wilson collar comparison.

## 4. A lower bound on the response

Put $\ell=(\log b)/b$, $R=\lfloor c d\sqrt\ell\rfloor$ with $\log d\asymp b$. In this example $b$ only specifies scales. Write $p_x=(R^2-|x|^2)_+$ and $a_i=(p_x+p_{x+e_\mu})/2$ on $\mu$ links, and use the analogous profile on other directions. Let $A=\sum_i a_i Q_i$, $w_0=\langle h,Ah\rangle$, $X_0=\|Ah\|^2$, $D_0=\langle h,A(1+A)^{-1}h\rangle$. Write $U=\sum_{i\parallel\mu}a_i=\sum_x p_x$. Then
$$
                 U=(\pi^2/6) R^6+O(R^5),\qquad
            w_0=gU\sim(\pi^2/12)r^2 c^6\ell^3 .                    \tag{5}
$$

We use a variational inequality valid for **any** such one-link residuals. For arbitrary $u_i$ in the range of $Q_i$, zero if $a_i=0$,
$$
      D_0\ \ge\ 2\sum_i\langle h,u_i\rangle
              -\sum_{a_i>0}\frac{\|u_i\|^2}{a_i}
                               -\Big\|\sum_i u_i\Big\|^2.          \tag{6}
$$
Indeed $D_0$ is the minimum of $\|h-f\|^2+\sum_i a_i\|Q_i f\|^2$. Complete a square against $u_i$ in each summand and minimize the remaining quadratic in $f$. No domain issue occurs on the finite lattice.

Use $u_i=q_i Q_i h/2$ in the distinguished direction only, with
$$
 q_{x,\mu}=a_{x,\mu}-\delta\,{\bf1}_{|x|\le R-3}
                                 \sum_{\nu\ne\mu} s_\nu(x)x_\nu .
$$
This vanishes at zero rate. In the interior $a_{x,\mu}\ge R$ for large $R$, so $\sum(q_i-a_i)^2/a_i=O(R^5)$ on the positive rates. Also $\sum|q_i|=O(U)$. Equations (4) and (6) yield
$$
     \frac{4D_0}{w_0}\ge 3-\frac{q^\top M q}U
                                -O(R^{-1}+t^2 U).                  \tag{7}
$$
Here $q$ is zero in the other directions. The coefficient 3 follows by $4q_i-q_i^2/a_i=3a_i+2(q_i-a_i)-(q_i-a_i)^2/a_i$ and $\sum|q_i-a_i|=O(R^5)$. The error from all Gram entries is bounded by $C t^4 U^2/w_0$.

For any array $v$ supported on direction $\mu$,
$$
      v^\top M v=\frac16\sum_{x,\nu\ne\mu}
                 (1+\delta s_\nu(x))(v_{x+e_\nu,\mu}-v_{x,\mu})^2 .
$$
On transverse edges with both ends inside $|x|\le R-3$ $\Delta_\nu a=-(2x_\nu+1)$ and $\Delta_\nu q=(1-\delta s_\nu(x))\Delta_\nu a$. Averaging over signs leaves the coefficient $1-\delta^2$ on $(\Delta_\nu a)^2$. The remaining boundary region of bounded width contributes $O(R^5)$ as there are $O(R^3)$ edges with differences $O(R)$. With no correction the unweighted sum of transverse squared differences divided by six is $U+O(R^5)$. Indeed $\sum_x\sum_{\nu\ne\mu}(2x_\nu+1)^2/6$ inside the ball equals $\frac12\sum_{|x|<R}|x|^2+O(R^5)$ by symmetry and boundary errors. The integral of $|x|^2/2$ over the four-ball equals the integral of $R^2-|x|^2$ there. Thus
$$
 \boxed{\displaystyle
  \frac{4\bar D_0}{\bar w_0}\ge 2+\delta^2-O(R^{-1}+r^2\ell^3),
   \qquad
  \frac{\bar X_0}{\bar w_0}=1+O(R^{-1}+r^2\ell^3).}                  \tag{8}
$$
The second estimate uses (4) directly with the uncorrected array of rates. All constants here may depend on the fixed physical radius coefficient and period, uniformly in $0<r\le1$.

## 5. Fixed patch variance and the full deficit

There is a constant $c_1>0$ independent of $r,d,\delta$ for large $d$ such that
$$
                   V_0=\|(1-P_F)h\|^2\ge c_1 r^2 .                 \tag{9}
$$
Indeed take a fixed smooth nonnegative nonzero bump $\phi$ supported in the physical unit ball, and set $z_{x,\mu}=\phi(x/d)$ in the chosen copy, zero elsewhere. Its support lies in $F$. Averaging on $F$ removes at least as much variance as conditioning along the line of translates by $z$. Along that line the conditional coordinate is Gaussian of variance $1/(z^\top Mz)$. To see the disintegration on the quotient, decompose the covering space as the line and the hyperplane $z^\top M X=0$, which contains $\Gamma$ since $M\Gamma=0$. We have $0<z^\top Mz\le C d^2$ by transverse differences, and $\sum z_i\ge c_2 d^4$. The phase variance along the line before reducing modulo $2\pi$ is thus $t^2(\sum z_i)^2/(z^\top Mz)\ge c_3 r^2$. By the independent uniform flat phase the mean conditional variance of the sine is half of one minus the exponential of the negative phase variance. This proves (9).

Consider the expression on the left of [the proposed estimate (7)](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies) before taking the supremum, averaged over the seed. Use the same geometric credits as there. The directional term satisfies $\bar T_0=\tau\bar X_0$ with $\tau=O(R^{-2})$ since just one direction acts in each reading. Every included mixed pair commutes, hence $\|Q_iQ_jh\|^2=G_{ij}$ for pairs in direction $\mu$ and zero otherwise. By (4) this is $O(t^4)$. In the notation of that test $a_{ij}/S$ is bounded absolutely, $\sum_i p_{0i}=O(R^4)$ and $|F|=O(d^4)$. Consequently
$$
  \bar j_{<,0}+\bar j_{>,0}\le C R^8d^4 t^4=O(r^4\ell^4).
$$
Use $Y_0=X_0-3w_0+4D_0$. Dividing the deficit by $\bar w_0$, (5), (8) and (9) give the lower bound
$$
     \theta\delta^2-\sigma\ell+c_4\alpha\ell
                            -C(r^2\ell+R^{-1})                     \tag{10}
$$
for a fixed $c_4>0$. The constants are independent of $r$ and of the allowed $\theta,\gamma$. The bound uses $0<\theta\le1$, $0\le\gamma<1$.

* With $\delta=0,\sigma=0$ and any $\alpha>0$, choose a fixed sufficiently small dyadic $r>0$. The result is at least a positive constant times $\ell$, so the unnormalized deficit is at least a fixed positive multiple of $\ell^4$. All scalar pair correlations in absolute value are exactly $1/6$ on cofacial pairs.
* For any prescribed $\theta$ with $\ell/\theta\to0$ take $\delta=(\ell/\theta)^{1/4}$ eventually. Then $\delta\to0$ and $\theta\delta^2/\ell\to\infty$. This defeats any fixed $\sigma$, even when $\alpha=0$. This second construction is a family adapted to the chosen $\theta$.

Thus for the additive model the additional information in the network gaps cannot supply the required upper estimate. The uniform case uses a genuine patch variance term. The alternating case uses an improvement in the variational response from the alternating part of the trial.

## 6. The compressed resolvent also needs new information

Use the uniform case $\delta=0$ on one fixed family of tori as in (1). Write $e=\langle h,Lh\rangle$ and $u=\|Lh\|^2$. For each fixed dyadic $r>0$ and sufficiently fine mesh, (4) and the exact cancellation of the constant field by $M$ give
$$
    e=d^2 n g\longrightarrow P^4 r^2/2,\qquad
    u\le C d^4 n^2 t^4\le C P^8 r^4 .
$$
The same family works for every such $r$ by the period choice in §2. For $J=(1+L)^{-1}$,
$$
     \|(1-J)h\|^2\le u,\qquad
                   \langle h,J(1-J)h\rangle\ge e-2u .
$$
Use $x/(1+x)^2\ge x-2x^2$ for $x\ge0$. For any free set $S$ of maximum degree at most three, (3) gives $\|(1-P_S)h\|^2\le(8/3)e/d^2$. The same applies to $Jh$ with no larger energy. Hence replacing $h$ by $P_Sh$ and $J$ by $P_SJP_S$ in these two estimates changes their sides by $o(1)$ in the mesh limit. For any proposed $\lambda>0$, choose fixed dyadic $r$ so small that $u<\lambda(e-2u)$ by a fixed margin at all sufficiently fine meshes. The analogue of [the compressed estimate (6)](WILSON_NETWORK_COMPRESSION.md#4-a-test-using-a-single-compressed-physical-resolvent) fails even after dropping its nonnegative variance term. This calculation concerns the additive model only.

## 7. Checks

The [replay script](scripts/wilson_gauge_network_test.py) checks the six-face sums, vanishing curl on gradients and constant fields, the residual Gram formula, and the transverse profile sums. Independent direct enumeration of all signs on small balls checks the sums used on larger balls. The [record](data/wilson_gauge_network_test.json) at $\delta=1/4$ and $R=64$ gives a leading trial excess $0.061802$ in $4D_0/w_0-2$, with limiting leading term $1/16$. This is the precision-matrix trial term in (7). The computation does not measure a Wilson response or evaluate the exact resolvent. The [Lean deductions](UnifiedTheory/Audit/WilsonGaugeNetworkTest.lean) and [axiom checks](scripts/CheckWilsonGaugeNetworkTest.lean) cover 14 scalar steps, including coefficient and spectral identities. The analytic example is not formalized.
