# Crossing two Wilson paths through a two-link interval

30 December 2026 (New York) · Analytic argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Long chains and the ball](WILSON_CONNECTED_LINK_CHAINS.md) · [Three-link input](WILSON_PARALLEL_LINK_BLOCKS.md#3-fixed-exteriors-and-the-cost-of-additional-leaves)

## 1. A sharp bound on the maximum

Write the $SU(2)$ spins as unit vectors in $\mathbb R^4$. For fixed fields $A,B$ and unit endpoints $a,c$ set
$$
 F_{a,c}(u,v)=(A+a)\cdot u+u\cdot v+(B+c)\cdot v,\qquad
 M(a,c)=\max_{u,v\in S^3} F_{a,c}(u,v).
$$
Then for any four endpoints, with **no restriction on the fields**,
$$
 \boxed{\displaystyle M(a,c)+M(a',c')-M(a,c')-M(a',c)\le 3.}          \tag{1}
$$
The constant is sharp. This will reduce the cost of joining two independent draws. Simply cutting a single interaction gives 4 in place of 3.

**Proof.** Choose maximizing strings $x=(a,u,v,c)$ and $y=(a',u',v',c')$, indexed from 0 to 3. Write $m_i=(x_i+y_i)/2$, $q_i=(x_i-y_i)/2$. Then $m_i\perp q_i$ and $|m_i|^2+|q_i|^2=1$. Each edge contributes $2(m_i\cdot m_{i+1}+q_i\cdot q_{i+1})$ to the sum of their scores. The linear terms only see the means.

Choose unit $w_i\perp m_i,q_i$ for $i=1,2$ such that
$$
                   |q_1||q_2|\,w_1\cdot w_2\ge q_1\cdot q_2 .
$$
If either $q_i=0$ any allowed choices work. Otherwise take $w_1$ perpendicular to $m_1,q_1,m_2$, possible in dimension four. Project $w_1$ to the orthogonal complement of $m_2,q_2$ and normalize to get $w_2$. The projection length squared is $1-(w_1\cdot\widehat q_2)^2\ge(\widehat q_1\cdot\widehat q_2)^2$ by orthogonality. At zero projection choose any allowed $w_2$.

Keep the means. Use a **common** fair sign $\epsilon$ and new differences
$$
 \begin{split}
 q'_0&=q_0,\qquad q'_3=-q_3,\\
 q'_1&=q_1/2+\epsilon\sqrt3\,|q_1|w_1/2,\qquad
 q'_2=-q_2/2+\epsilon\sqrt3\,|q_2|w_2/2 .
 \end{split}
$$
The strings $m_i\pm q'_i$ are unit spins with the right endpoints exchanged. On the two end edges the expected difference dot product is half the old one. On the middle edge it is
$$
       -q_1\cdot q_2/4+3|q_1||q_2|\,w_1\cdot w_2/4
                                  \ \ge\ q_1\cdot q_2/2 .
$$
Thus each edge loses at most $q_i\cdot q_{i+1}\le1$ in the sum of the two scores, in expectation. Taking crossed maxima proves (1).

For $A=B=0$ and $a=c=e,\ a'=c'=-e$, equal endpoints give 3 apiece. Opposite endpoints give $\max_{-1\le t\le1}(t+\sqrt{2-2t})=3/2$ by optimizing $v$ first, then taking $t=e\cdot u=1/2$. This realizes equality.

## 2. Partition functions and forgetting the left endpoint

Take $|A|,|B|\le4$ and let $Z(a,c)$ be the integral of $\exp(bF_{a,c})$ against product probability Haar, $b\ge0$. Uniformly,
$$
 c_0(1+b)^{-3}e^{bM(a,c)}\le Z(a,c)\le e^{bM(a,c)} .
$$
Indeed, at maximizing $u_*,v_*$ the two full fields are $l u_*,r v_*$ with $0\le l,r\le6$, allowing zero. The loss equals $l|\Delta u|^2/2+r|\Delta v|^2/2-\Delta u\cdot\Delta v$, with displacements from the maximizer. On both chord caps of radius $(1+b)^{-1/2}$ it is at most $7/(1+b)$. Each cap has probability at least a constant times $(1+b)^{-3/2}$. It follows that
$$
          \frac{Z(a,c)Z(a',c')}{Z(a,c')Z(a',c)}
                \le K=C_0(1+b)^6e^{3b},\qquad C_0\ge 2.              \tag{2}
$$
Row and column factors do not change (2). The example in §1 shows sharpness of the exponential coefficient for this ratio. It says nothing about sharpness for relaxation.

We give a second use of this same bound. For a positive kernel with cross ratios at most $K$, normalize each row against the **same** positive base measure, which may include an arbitrary terminal weight. The variation distance between any two normalized rows is at most
$$
                         \eta=\frac{\sqrt K-1}{\sqrt K+1}.           \tag{3}
$$
Indeed the likelihood ratio has mean one and range in $[m,M]$ with $M/m\le K$. For $m<1<M$, the chord of $(x-1)_+$ bounds its mean by $(1-m)(M-1)/(M-m)$. This increases in $M$, and at $M=Km$ is bounded by (3) using $Km+1/m\ge2\sqrt K$. Constant ratios are immediate. Therefore the normalized row kernel satisfies $\operatorname{osc}(Tf)\le\eta\operatorname{osc}(f)$.

Consider an interval of $k=3j+1$ spins with fixed fields of length at most four, nearest-neighbor unit dot interactions and an extra spin at each end. Integrate the interval to obtain the interaction $G(a,c)$ between the two extra spins. Conditional on the endpoints, the retained spins at $1,4,\ldots,3j+1$ form a Markov chain. Each transition uses (2) with a weight from the next retained spin and the whole remaining suffix. With the right endpoint held fixed, these weights are independent of the left endpoint.

Vary the right endpoint along the line segment between $c,c'$. The derivative of $\log G$ is $b$ times the expected last spin dotted with $c'-c$. Changing the left endpoint changes that expectation by at most $4\eta^j$ by (3), since the terminal function has oscillation at most 4. Integrating the derivative yields
$$
 \left|\log\frac{G(a,c)G(a',c')}{G(a,c')G(a',c)}\right|
        \le4b\eta^j\le4b\exp(-2j/\sqrt K).                          \tag{4}
$$
The last inequality follows by integrating the derivative of $\log((1-x)/(1+x))$ from zero to $1/\sqrt K$. Only the terminal weight varies on the segment. No extra hypothesis on a normalized row is needed.

## 3. A resampling bound linear in path length

Let an induced path have $n$ free links, with no other free links on its incident plaquettes. The graph on free links joins cofacial pairs. Periods are at least eight. No plaquette can contain three free links, and two free links share at most one plaquette. The exponent divided by $b$ is a sum of single-link linear fields of lengths at most $6-\deg(i)$ and interactions $U_i\cdot O_{ij}U_j$. The orthogonal maps are fixed by the exterior, since multiplication by a fixed unit quaternion and inversion on the unit sphere act by orthogonal maps in these coordinates. Rotating successively along the path makes the interactions ordinary dot products. Fixed neighboring spins outside a subinterval simply add to its endpoint fields.

For the conditional path law $\mu$ and one-link residuals $Q_i$,
$$
       \boxed{\displaystyle
        \operatorname{Var}_\mu h\le C n(1+b)K
                              \sum_i\|Q_i h\|_{2,\mu}^2 .}          \tag{5}
$$
Take independent paths $X,Y$ of law $\mu$. For $i=1,\ldots,n-1$ make a path $Z_i$ using $X$ strictly before $i$ and $Y$ strictly after $i+1$. Draw positions $i,i+1$ from their true conditional law with those outside values. Put $Z_0=Y$, $Z_n=X$.

Each $Z_i$ has density at most $K$ with respect to $\mu$. Indeed if the prefix and suffix are nonempty, their joint density $p(s,t)$ is a product of separate weights times the partition function (2) of the missing pair. Hence
$$
 p(s,t')p(s',t)\le K p(s,t)p(s',t').
$$
Integrate in $s',t'$ to bound the product of the marginals by $Kp(s,t)$. Refilling the pair preserves this inequality. With an empty side $Z_i$ already has law $\mu$.

Consecutive paths agree outside $B_i=[i-1,i+1]\cap[1,n]$ for the transition from $Z_{i-1}$ to $Z_i$. Subtract the same $\mu$-conditional mean given the exterior of $B_i$ at both readings. The expected squared difference is at most $4K$ times the mean conditional variance on $B_i$. These are paths of at most three links. The [two-leaf bound](WILSON_PARALLEL_LINK_BLOCKS.md#3-fixed-exteriors-and-the-cost-of-additional-leaves) costs $C(1+b)$ times the sum of the one-link energies there, uniformly in the other spins. Its proof only uses the linear fields and the orthogonal couplings to the middle spin, so the links need not all be parallel. For a singleton use equality.

Finally apply Cauchy–Schwarz to the telescope with $n$ transitions. The two independent readings have expected squared difference $2\operatorname{Var}_\mu h$. Each site occurs in at most three sets $B_i$. This proves (5), also directly true for $n=1$. The bound uses the laws of the two paths at each transition separately and requires no independence between them.

## 4. Scope

[The interval construction](WILSON_CONNECTED_LINK_CHAINS.md) removes the factor $n$ at a cost depending on $b$. It also handles long cycles without choosing a global frame on a cycle. The estimates here treat conditional updates, with the other links held fixed. They provide no bound on the variance over the other links.
