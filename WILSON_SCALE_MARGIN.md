# A strict improvement in the four-dimensional trace growth exponent

Research draft · [Vacuum correction and transport](WILSON_SCALE_CLOSURE.md) · [Local compactness and symmetry](WILSON_SCALE_ENDPOINT.md) · [Companion four-length theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md)

## 1. Result

Use the symmetric physical rectangular sums of K1344 with their common bulk subtraction. With $L=L_0 e^u$ define
$$
 c(u)=L h(L,L,L),\qquad A(u)=\int_0^u c(v)\,dv,\qquad W(u)=Z(L,L,L,L).
$$
There is an **absolute** $\epsilon>0$, with $\lambda=4/3-\epsilon>0$, such that every such family satisfies
$$
        c(u)\to0\quad\Longrightarrow\quad
              W(u)\le C\exp(\lambda A(u)).                        \tag{1}
$$
The prefactor $C$ may depend on the family and the starting length. The proof uses the local compactness lemma of [the endpoint argument](WILSON_SCALE_ENDPOINT.md). It gives no numerical value for $\epsilon$.

Consequently a sufficient condition for separation above a finite cluster in K1346 is
$$
 \limsup_{u\to\infty} u c(u)<1/\lambda,
                   \qquad 1/\lambda>3/4.                         \tag{2}
$$
This includes $c(u)\le3/(4u)$ on a tail. More generally bounded increments of $\exp(4A/3)$ suffice, with room to spare. Section 4 specifies the averaged condition and the additional hypotheses for a statement about a reconstructed spectrum. The open Yang–Mills input is a bound on the actual large-period vacuum correction.

## 2. A growth interval with small integrated error

Suppose (1) fails for every positive margin. For arbitrarily large integers $n$ take a family with $c\to0$ on which $\log W-\lambda_n A$ is unbounded above, where
$$
                 d=1/n,\qquad \lambda_n=4/3-d.
$$
For each family, work sufficiently late that $c(u),c(u+\log d)\le d^8$ and $dL$ is above the rectangular threshold. The start of this tail can be increased as needed so the base lengths eventually selected tend to infinity and their ratios to their respective thresholds tend to infinity.

Use the notation of [the four-dimensional transport estimate, §§2–4](WILSON_SCALE_CLOSURE.md). Write $D_j=-L\eta_j(L,L,L)$ and $P=\sum_{D_j>0}D_j e^{-D_j}$. In this argument $d$ is **fixed within each family**. For sufficiently large $n$ the individual bound (8) there gives
$$
        -D'_j\le\alpha D_j\quad(D_j>d),\qquad \alpha=2+K d
$$
with an absolute $K$. Indeed, dividing the additive error by $d$ costs $O(d^4)$, while $3/(1-d)-1=2+O(d)$. Define
$$
 N=\sum_j e^{-\max(D_j,d)},\quad Q=N+\alpha W/4,\quad
 R=\sum_{D_j>d}(\alpha D_j+D'_j)e^{-D_j}\ge0.
$$
The sum and derivative justification in (12) there applies. At ties the derivative of the truncated term vanishes almost everywhere on the tie set. Thus $N'+R\le\alpha P$. Using $P\le cW-W'/4$ gives
$$
 \frac QW=3/2+O(d),\qquad
 Q'\le\alpha cW-R,\qquad
 (\log Q)'\le (4/3+C_1d)c-R/Q.                                   \tag{3}
$$
The constants in these comparisons are absolute. This is where a fixed cutoff suffices. We will send it to zero along the counterexamples.

Take $V$ a late running maximum of $\log Q-\lambda_n A$ from the start of the tail, so large that $B=Q(V)$ is greater than twice the initial $Q$ and greater than $n$. Such points exist by unboundedness and continuity. Let $U$ be the last earlier point with $Q(U)=B/2$. Then $B/2\le Q\le B$ throughout $[U,V]$, since $A$ is nondecreasing and $V$ is a running maximum of the adjusted log. Comparing the endpoints and integrating (3) gives
$$
 \lambda_n\int_U^V c\le\log 2\le(4/3+C_1d)\int_U^V c-\int_U^V R/Q .
$$
In particular $\int_U^V c=(3/4)\log 2+O(d)$, $V-U\gtrsim d^{-8}$, and
$$
 \begin{split}
 W&\asymp B,\qquad W(V)-W(U)=(1/3+O(d))B,\\
 \int_U^V R&=O(d B),\qquad
 \int_U^V (cW+P)=O(B).
 \end{split}                                                       \tag{4}
$$
For the last estimate integrate $P\le cW-W'/4$. These estimates do not compare bare coefficients.

## 3. Selecting a unit interval and its normalization

Divide $[U,V]$ into consecutive full unit intervals with left endpoints $i=U+k$ and a possible final remainder. Put $m=\lfloor d^{-1/4}\rfloor$. Keep the full intervals whose left endpoints have distance at least $m+2$ from both ends. For a kept interval set
$$
            a_i=\int_i^{i+1} cW,\qquad g_i=W(i+1)-W(i).
$$
Since $W'\le4cW\le C d^8B$, the discarded intervals and remainder have total positive growth at most $O((m+1)d^8 B)=o(B)$. Therefore
$$
        \sum g_i\ge B/4,\qquad g_i\le4a_i,\qquad
                        \sum a_i\le C_2 B
$$
for all large $n$, with $C_2\ge1$ absolute. Keep as candidates the indices with $a_i>0$ and $g_i\ge\gamma a_i$, where $\gamma=1/(8C_2)$. Their total $a_i$ weight is at least $B/32$. Indeed the other indices contribute at most $B/8$ to the sum of $g_i$.

Draw a candidate proportionally to $a_i$. For any nonnegative integrable $f$ and any integer $1\le j\le m$, bounded overlap gives
$$
 \mathbb E\left[\frac1{a_i}\int_{i-j}^{i+j} f\right]
                 \le\frac{32(2j+1)}{B}\int_U^V f.
$$
By (4), Markov's inequality and $\sum_{j\ge1}(2j+1)/(j+1)^3<\infty$, there exists a candidate satisfying simultaneously for all these $j$
$$
 \int_{i-j}^{i+j}(cW+P)\le C_3(j+1)^3 a_i,\qquad
 \int_{i-j}^{i+j}R\le\sqrt d\,(j+1)^3 a_i.                      \tag{5}
$$
Choose $C_3$ so the total probability of violating a first inequality is below $1/2$. The probability of violating any second inequality is $O(\sqrt d)$. No lower bound on a single $a_i$ is used.

Select such an $i$ in each family and translate $u=i+s$. Take
$$
     M_n=a_i>0,\quad H_n=W(i)/M_n\gtrsim d^{-8},\quad L_n=L_0e^i.
$$
The bounds (5) give the required polynomial bounds on the translated $P/M_n$ and convergence of the integrals of $R/M_n$ to zero on each fixed compact interval. For every fixed positive integer $j$, eventually $j+1\le m$. The one-window estimate (3) in [the transport note](WILSON_SCALE_CLOSURE.md) and $W\asymp B$ imply
$$
 \sup_{|s|\le j} c(i+s)
 \le \frac{C}{B}\int_{i-j-1}^{i+j} cW
 \le \frac{C'(j+1)^3}{H_n}.                                     \tag{6}
$$
All constants here are independent of $j$ and $n$. Also $d\to0$, $\alpha\to2$, and each summand in $R$ is nonnegative almost everywhere.

These are the inputs to the [local compactness and symmetry lemma](WILSON_SCALE_ENDPOINT.md). The lemma allows arbitrary positive $M_n$, including $M_n\to0$. Its conclusion gives
$$
          \frac{W(i+1)-W(i)}{M_n}\longrightarrow0.
$$
This contradicts the defining lower bound $\gamma$ for a candidate. The contradiction proves (1).

## 4. Averaged criterion and scope

For the absolute $\lambda$ of (1), put $J=\exp(\lambda A)$. It suffices that
$$
                         J(u)-J(u-1)\to0.                        \tag{7}
$$
Indeed $J\ge1$ and (3) of [the transport note](WILSON_SCALE_CLOSURE.md) gives $c\le C_\lambda\log[J(u)/J(u-1)]$. Thus $c\to0$ and $cJ\le C'_\lambda[J(u)-J(u-1)]$ eventually. Equation (1) implies $cW\to0$, so the discrete crossing estimate (6) of that note bounds $W$. Now [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) apply.

If (2) holds, choose $a<1/\lambda$ with $c\le a/u$ eventually. Then $J=O(u^{\lambda a})$ and $J'=\lambda cJ\to0$. This proves (7). Alternatively put $G=\exp(4A/3)$, so $J=G^p$ with $p=3\lambda/4<1$. If $G$ is bounded then $J$ converges. If $G\to\infty$ it suffices that
$$
                  G(u)-G(u-1)=o(G(u)^{1-p}),
$$
by the mean value theorem and $G(u-1)/G(u)\to1$. In particular bounded increments of $G$ suffice. The [endpoint argument](WILSON_SCALE_ENDPOINT.md) treats that case directly.

Under the common-extraction, reference pressure and field assumptions in [D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md), the resulting separation implies $E_H((0,\mu))=0$ for some $\mu>0$. Under those same assumptions, positive spectrum accumulating at zero would require $\limsup u c(u)\ge1/\lambda>3/4$. This restriction concerns large **physical** periods. It establishes neither the necessary Wilson pressure bound nor the continuum field construction or uniqueness of the vacuum.
