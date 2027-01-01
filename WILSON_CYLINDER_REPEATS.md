# Repeating partly weakened rows at growing bare coupling

1 January 2027 · Analytic calculation for review · [One row](WILSON_CYLINDER_ROW.md) · [Multiplication inequality](WILSON_CYLINDER_DIRECT.md) · [Spectral lower bound](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume)

The question here is whether changing a vanishing fraction of temporal faces is harmless for the proposed gap test. Under the stated physical support hypothesis it can change the log ratio by a strictly positive amount at fixed large physical period. The comparison below keeps **all** spatial faces and one temporal orientation at the full growing coefficient. It gives an upper bound at the weakened endpoint and a lower bound on the response on the way back to the original action. The upper bound needed at the original endpoint remains open.

## 1. A bound with no small-norm assumption on the marked step

Let $P$ be even, $q=P/2\ge2$, $D$ ticks per unit, $s=2D$ and spatial side $L=PD$ ticks. Use the defining four-dimensional $SU(2)$ action with half-trace coefficient $b>0$. For $1\le h\le s$, in each consecutive group of $s$ ticks change the first $h$ ticks as follows. Leave the first temporal orientation at $b$ and put the other two at $v\in[0,b]$. All other faces have coefficient $b$. Use exactly $j=q,q+1,q+2$ such groups to define $Z_j(v)$ by ordinary periodic integration. Set
$$
 \Delta_h(v)=\log Z_q(v)-2\log Z_{q+1}(v)+\log Z_{q+2}(v).
$$
At $v=b$ every choice of $h$ gives the same original three-cylinder log ratio.

Use the [one-row quantities](WILSON_CYLINDER_ROW.md#5-removing-one-full-direction-and-a-weak-interval-at-unbounded-b) $H_k=w(b)^{-1}m^{k-2}$ with $m$ the tilted mean scalar part, and
$$
 C_L=\frac{16}{1-H_L}\left(1+\frac{2m}{1-m}+L H_{L/2}\right),
 \qquad \Gamma=2L^2H_L+\frac e4 v^2 L^3 C_L.
$$
For $H_L\le1/2$, $4Lv\le1$ put $r=\tanh(2\Gamma)$. Then
$$
 \boxed{0\le\Delta_h(v)\le
  \log\frac{1+r^{hq}}{1-r^{hq}},\qquad r^{hq}\le\exp(-hq\,e^{-4\Gamma}).}   \tag{1}
$$
In particular $\Gamma$ may be large. This strengthens the range of the one-row argument, which bounded $e^\Gamma-1$ by one. The price of taking $h>1$ in the integral below is explicit.

**Proof.** Write $S_v$ for the modified one-tick transfer, $T$ for the ordinary one and $S_\varnothing$ for a tick with no temporal weights. The last has positive rank-one kernel $a(X)a(Y)$ with the spatial half weight $a$. By the ring and bipartite estimates in §§5.1–5.2 of the one-row calculation,
$$
 e^{-\Gamma}S_\varnothing(X,Y)\le c^{-1} S_v(X,Y)
                       \le e^\Gamma S_\varnothing(X,Y)
$$
for a common scalar $c>0$. This particular sandwich only needs $H_L\le1/2$ and $4Lv\le1$. The ratio of the two crossed products is at most $e^{4\Gamma}$ in both orders. The normalized absolute difference of the products is therefore at most $r$.

The multiplication proof of [WilsonCrossRatio](external/yang_mills/ThreeReadings/WilsonCrossRatio.lean) applies to continuous kernels on a compact probability space by replacing each double sum with a double integral. Every unmodified positive kernel has the trivial factor one. Thus $A=S_v^h T^{s-h}$ has factor at most $r^h$, omitting the last factor if $h=s$, and $A^q$ has factor at most $r^{hq}$. Integration over the two diagonal indices gives
$$
 (1-r^{hq}) Z_q(v)^2\le(1+r^{hq})Z_{2q}(v).
$$
Here $Z_{2q}$ uses $2q$ copies of the same group. The traces equal these integrals by composition of Hilbert–Schmidt kernels, with at least two ticks in each cycle.

For clarity the nonsymmetric product $A$ is used only for positive-kernel estimates. All its cyclic traces of order $j\ge2$ equal those of the positive semidefinite compact operator
$$
 U=T^{(s-h)/2}S_v^h T^{(s-h)/2},
$$
by cyclicity and the [one-tick positivity proof](WILSON_CYLINDER_ROW.md#2-positivity-and-the-trace-identity). Put $p_i=\lambda_i^q/Z_q(v)$ for the eigenvalues of $U$ in decreasing order. Since $y_i=\lambda_i/\lambda_0\in[0,1]$,
$$
 e^{-\Delta_h(v)}=\frac{(\sum p_i y_i)^2}{\sum p_i y_i^2}
       \ge p_0\ge\sum_i p_i^2=\frac{Z_{2q}(v)}{Z_q(v)^2}.
$$
Cauchy–Schwarz gives the other inequality $e^{-\Delta_h(v)}\le1$. Finally $1-r=2/(e^{4\Gamma}+1)\ge e^{-4\Gamma}$. This proves (1).

## 2. Two regimes with $b\asymp\log D$

At each fixed $P$ assume $b\asymp\log D$ as $D\to\infty$. The one-link bound $1-m\ge3/(3+2b)$, with $w(b)^{-1}=O((1+b)^{3/2})$, gives $L^2 H_L\to0$, $L H_{L/2}\to0$ and eventually $C_L\le64(1+b)$. Indeed $2m/(1-m)\le4b/3$.

* With **one** modified tick per group, take $v=K L^{-3/2}(1+b)^{-1/2}$ for any fixed $K\ge0$. Eventually $\Gamma\le1+16eK^2$ and $4Lv\le1$. Equation (1) gives exponential decay in $P$ at some positive rate for every fixed $K$. One may use $e^{-4(1+16eK^2)}/2$ in the exponent with a constant prefactor for large $P$. The rate deteriorates with $K$.
* For a larger weak interval assume $b\le\log D$ eventually, as on the [specified trajectory](WILSON_RECT_FLOW_AUDIT.md#3-the-scalar-saving-and-the-actual-scale). Set $h=\lceil\sqrt D\rceil$ and $0\le v\le L^{-3/2}/100$. Then eventually
$$
 \Gamma\le2L^2H_L+\frac{16e}{10000}(1+\log D)\le \tfrac1{32}\log D.
$$
Consequently $r^{hq}\le\exp(-q D^{3/8})$. For large enough $D$ the latter is below $1/2$, and (1) gives
$$
                 \Delta_h(v)\le 4\exp(-q D^{3/8}).                 \tag{2}
$$
This vanishes in the **inner** limit at each fixed $P$. All modified ticks together occupy a fraction $h/(2D)$ of the time extent. The fraction of all faces changed is $h/(6D)$, since two of the six orientations change there. Each affected time interval has physical width $h/D\to0$. The factor $4Lv$ tends to zero in both regimes.

## 3. Exact response going back to the physical action

For $j=q,q+1,q+2$, let $m_j(u)$ be the expected price averaged over the $2jhL^3$ affected faces of the $j$-group ring at common coefficient $u$. This average includes all positions in the consecutive run. The means need not be equal at the beginning and end of that run. Put
$$
 B(u)=m_{q+1}(u)-
         \frac{q\,m_q(u)+(q+2)m_{q+2}(u)}{2(q+1)}.
$$
Differentiating the three compact integrals yields the exact formula
$$
 \Delta_h(b)-\Delta_h(v)=4h(q+1)L^3\int_v^b B(u)\,du .            \tag{3}
$$
There is no sign assumption on the integrand. At the full endpoint,
$1-e^{-\Delta_h(b)}=V(P,1)$ for the actual family. An upper bound on the right of (3) at an exponential rate in $P$, uniform in refinement on the required cofinal pairs, would suffice by (2) and [the cylinder theorem](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean). To retain rate $a>0$, one can require a bound $C_E e^{-EP}$ there for each $0<E<a$ and use any intermediate exponent for the desired smaller rate.

**A necessary effect of the thin changed intervals.** Suppose the [cylinder lower theorem](external/yang_mills/ThreeReadings/WilsonCylinderFloor.lean) applies at a nonzero spectral support point of mass $M$. For every $E>M$ and every sufficiently late fixed retained $P$, eventually in its meshes,
$$
 e^{-EP}<V(P,1)\le\Delta_h(b).
$$
By (2), at the second choice of $h,v$ we therefore have
$$
 \liminf_{\text{retained meshes}} 4h(q+1)L^3\int_v^b B(u)\,du
                   \ \ge\ e^{-EP}.
$$
This also holds if $h\to\infty$ arbitrarily slowly with $h\le2D$ and $v$ taken from the first regime, by (1). In particular a bound asserting that the entire response vanishes just because the modified fraction tends to zero cannot hold under these hypotheses. The remaining problem is to bound the response from above on the physical scale as $P$ grows, preserving the cancellation in (3).

## 4. Why vanishing local changes and positivity alone do not suffice

Here is an independent example with no reconstruction assumption. Even a uniform **relative** perturbation tending to zero in every transfer entry, on a fraction of ticks tending to zero, can turn a polynomial residual into an exponentially small one.

Take $D=k^4$, $k\ge2$, $s=2D$, $h=k^2$, $x=1-1/(PD)$ and $a=1-1/k$. The ordinary and altered steps are
$$
 T=\frac12\begin{pmatrix}1+x&1-x\\1-x&1+x\end{pmatrix},
 \qquad S=\operatorname{diag}(1,a)\,T\,\operatorname{diag}(1,a).
$$
Both are symmetric positive definite with strictly positive entries. The altered fraction in time is $1/(2k^2)$ and every ratio $S_{ij}/T_{ij}$ lies in $[a^2,1]$. Define $A=S^h T^{s-h}$. It is similar to a symmetric positive definite matrix. Let $z$ denote the smaller eigenvalue divided by the larger. The larger eigenvalue is at least $A_{11}$ by the two by two eigenvalue formula, and
$$
 A_{11}\ge((1+x)/2)^s\ge x^{s/2},\qquad
 \det A=a^{2h}x^s,\qquad z\le a^{2h}.
$$
Keeping the first state throughout gives the first inequality. With $q=P/2$, the three traces at powers $q,q+1,q+2$ give the residual
$$
 V(z)=\frac{z^q(1-z)^2}{(1+z^q)(1+z^{q+2})}
 \ \le\ a^{2hq}\le e^{-kP}.
$$
For the unmodified group $T^s$, the ratio is $z=x^s$. At each fixed $P$ this tends to $e^{-2/P}$ as $k\to\infty$. Therefore
$$
 \lim_{P\to\infty,\ P\ {\rm even}}P^2
      \lim_{k\to\infty}V(x^s)
       =\frac{4e^{-1}}{(1+e^{-1})^2}>0 .
$$
The ordinary residual has no positive exponential rate.

**The scale of the relative error matters.** The same proof works with $a=1-1/h$, for which all entrywise log changes are bounded in absolute value by $2/(h-1)$, using $-\log(1-x)\le x/(1-x)$. Yet the modified residual is at most $a^{hP}\le e^{-P}$. Thus even bounded total absolute log error per two physical units can change the answer to the gap test.

An entrywise estimate also gives a sufficient condition for preserving the inner limit. Suppose that after removal of common scalar factors, each changed kernel lies between $e^{-\eta}$ and $e^\eta$ times its old value pointwise, with the same group repeated on all three rings. Multiplying and integrating gives an absolute change in each adjusted log partition of at most $jh\eta$ for $j=q,q+1,q+2$. The group scalar cancels in the second difference. Hence
$$
 |\Delta_{\rm changed}-\Delta_{\rm ordinary}|\le4(q+1)h\eta .
$$
If both log ratios are nonnegative the same bound holds for the difference of the residuals since $1-e^{-x}$ is 1-Lipschitz there. Thus $h\eta\to0$ in refinement preserves the inner limit at each fixed $P$. For any fixed $c>0$, the choice $a=1-c/h$ for sufficiently large $h$ yields $h\eta\to2c$ for the maximum absolute log change and an upper bound $e^{-cP}$. This proves sharpness of the vanishing condition for a general guarantee based on the size of such changes.

This two-state family depends on $P$ and tests only the abstract transfer argument. Any extension to the full Wilson endpoint must use additional information about the signed response. [Exact finite checks](scripts/check_wilson_cylinder_repeats.py) with [recorded examples](data/wilson_cylinder_repeats.json) compare the two trace expressions and the determinant bound with rational matrices. The limits follow from the displayed formulas.
