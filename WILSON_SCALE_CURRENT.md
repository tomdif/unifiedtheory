# A quantitative pressure test from spectral flow on rectangles

Research draft · [Power sums and planar transport](WILSON_SCALE_CLOSURE.md) · [Qualitative margin](WILSON_SCALE_MARGIN.md) · [Physical hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md)

## 1. Claim and scope

Use [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md). Above a fixed threshold in all four real periods, a symmetric bulk-subtracted function has each clock reading
$$
 Z(T,X)=\sum_j e^{T\eta_j(X)}<\infty,\qquad
                    h(X)=\max_j\eta_j(X)\ge0 .
$$
The exponents are ordered with integer multiplicity. With $L=L_0 e^u$ starting above the threshold, set
$$
 W(u)=Z(L,L,L,L),\qquad c(u)=Lh(L,L,L),\qquad A(u)=\int_0^u c(v)\,dv.
$$

**Theorem.** Suppose $c(u)\to0$. If $A\to\infty$, then
$$
 \limsup_{u\to\infty}\frac{\log W(u)}{A(u)}
       \le \frac{1}{0.75+0.00302858/0.998}<\frac1{0.75303}.             \tag{1}
$$
In particular $W=O(\exp(A/0.75303))$, also when $A$ stays bounded. Either of the following tests, each by itself, suffices for separation above finitely many levels.
$$
 \limsup_{u\to\infty}u c(u)\le0.75303,\qquad
       \exp(A(u)/0.75303)-\exp(A(u-1)/0.75303)\to0.                   \tag{2}
$$
Precisely, there exist $k\ge1,\ m>0$ so that for all large $a=\min X$ with $\max X\le4a$,
$$
 \max_{1\le j\le k}a|\eta_j(X)|\le e^{-ma},\qquad
                       \eta_{k+1}(X)\le-m.                          \tag{3}
$$
A missing exponent is $-\infty$. The common extraction, reference pressure and field hypotheses in [D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md) are additional inputs for the reconstructed spectral statement. The theorem supplies neither a Wilson estimate of $c$ on such an extraction nor the construction or uniqueness of a continuum vacuum.

The proof takes a long average divided pointwise by the running maximum of the cube trace. This preserves linear spectral representations. The changing denominator produces a nonzero flow across **every** positive energy. A comparison in just one spatial coordinate then forces some spectral weight beyond the lower bound from that flow.

## 2. Normalized shapes

Write $B(u)=\max_{0\le v\le u}W(v)$ and $b(u)=\log B(u)$. By [the clock identities and regularity in §§2–3](WILSON_SCALE_CLOSURE.md), $W\ge1$, $W'\le4cW$, and $b$ is locally absolutely continuous with $0\le b'\le4c$, supported up to null sets on $W=B$. This follows by taking the running maximum of a locally Lipschitz function, constant on each component of the open nonrecord set. In particular bounded $A$ suffices to bound $W$.

Suppose $A\to\infty$ and let $\sigma$ be the limsup in (1). We can assume $0<\sigma\le4$. Take $U_n\to\infty$ with $b(U_n)/A(U_n)\to\sigma$. The limsup is unchanged on replacing $\log W$ by $b$ since $A$ is nondecreasing and any maximizing times with diverging records must tend to infinity. Pass to a subsequence if needed and choose $l_n\to\infty$ with $A(l_n)=o(A(U_n))$, $l_n<U_n$. Write
$$
 \langle H\rangle_n=\frac1{A(U_n)}\int_{l_n}^{U_n} H(u)\,du,\quad
 z(u,\mathbf t)=\frac{Z(L\mathbf t)}{B(u)},\quad w(u)=W(u)/B(u),\quad
 F_n(\mathbf t)=\langle z(u,\mathbf t)-w(u)\rangle_n .
$$
Only fixed compact subsets of the positive orthant will be used, so all periods are admissible eventually. For fixed real $d$, $\langle c(u+d)\rangle_n\to1$, since shifts cost bounded endpoint intervals on which $c=o(1)$. The corresponding second moment tends to zero.

On $[1/D,D]^4$, $D>1$, put $a=\log D$, $p=c(u-a)$. For any three spatial coordinates $X$ in the box, normalized monotonicity of the top exponent gives $0\le Lh(LX)\le D^7p$. Integrate the resulting upper bounds on the four partial derivatives of $\log Z(L\mathbf t)$ along increasing paths from the smallest cube to the specified shape and then to the largest cube. With constants depending only on the box this yields
$$
                 w(u+a)e^{-Cp}\le z(u,\mathbf t)
                    \le w(u-a)e^{Cp}\le 1+o(1).                   \tag{4}
$$
Here we used $B(u-a)\le B(u)\le B(u+a)$. On averaging and subtracting $w(u)$ the translates telescope up to bounded endpoint terms. Thus $F_n$ is uniformly bounded on each compact box. The same proof works also at the shifted lengths used below.

Each $F_n$ is separately convex. The secant bounds on slightly larger boxes give joint equicontinuity. We will use a stronger estimate. With clock $s$ and $E_j(u,X)=-L\eta_j(LX)$,
$$
 \left\langle B^{-1}\sum_j |E_j| e^{-sE_j}\right\rangle_n=O_D(1)
        \qquad ((s,X)\in[1/D,D]^4).                              \tag{5}
$$
Indeed the negative-energy part is bounded pointwise by $D^7p z$. The signed average is $-\partial_s F_n$, bounded by the secant estimates. These differentiations are justified by an earlier clock on any compact interval of $u$. For powers $|E_j|^k$, $k\ge2$, (5) at $s/2$ gives the same bound, since $E_j\ge-o(1)$. In particular the pure second derivatives are bounded on compacts. Along a common subsequence $F_n\to F$ locally uniformly. Each first derivative converges locally uniformly as well by approximating it by a fixed small secant, with uniform error bounded by the pure second derivative times the step. Thus $F$ is symmetric and $C^1$.

At records $W=B$, $z(u,\mathbf t)\to1$ uniformly on compact boxes as $u\to\infty$. For each coordinate, write $1$ as a convex combination of the desired coordinate and an opposite endpoint of a larger box, with weight on the desired coordinate bounded below. Separate convexity bounds $z(u,\mathbf 1)=1$ above by a mixture containing $z(u,\mathbf t)$ with weight bounded away from zero. All entries are at most $1+o(1)$ by (4). Secant bounds on a larger box therefore also give $\partial_s z=o(1)$ at records. As in (5), the corresponding absolute first moment there is $o(1)$ **before** averaging.

Now $\sum_i t_i\partial_i z=\partial_u z+b'z$ almost everywhere. Its average loses only bounded endpoint terms divided by $A(U_n)$, and $\langle b'z\rangle_n\to\sigma$ by record convergence and $\langle b'\rangle_n\to\sigma$. We conclude
$$
        \sum_i t_i\partial_iF(\mathbf t)=\sigma,\qquad
          F(\lambda\mathbf t)=F(\mathbf t)+\sigma\log\lambda.       \tag{6}
$$
In particular $\Phi(t)=F(t,1,1,1)$ satisfies $\Phi(1)=0,\ \Phi'(1)=\sigma/4$. For each fixed $t>0$ the upper bound $\partial_t z\le c(u)z$ on this slice gives $\Phi'(t)\le1$.


## 3. A flow through every energy

Write $D_j=E_j(u,(1,1,1))$. Along a further subsequence the positive measures
$$
 \mu_n=\left\langle B^{-1}\sum_{D_j>0}\delta_{D_j}\right\rangle_n
                         \longrightarrow\mu
$$
converge vaguely on $(0,\infty)$ by (5). In particular
$$
               \Phi''(t)=\int_0^\infty r^2 e^{-tr}\,d\mu(r).      \tag{7}
$$
For $0<r<\epsilon$ the second moment costs at most $\epsilon$ times the first, and at infinity use (5) at half the clock. Negative energies in the approximants contribute $o(1)$ by (5) and $D_j\ge-c$. This proves convergence of the second derivatives, locally uniformly by the third moment bound, and establishes (7). It also proves $\int r e^{-tr}\,d\mu<\infty$ by exhaustion.

**Lower bound.** We have
$$
                        \mu\ \ge\ \frac{\sigma}{2}\frac{dr}{r}.     \tag{8}
$$
Let $\psi\ge0$ be smooth and compactly supported in $(0,\infty)$, extend it by zero, and set $\phi(x)=\int_x^\infty\psi(s)\,ds$. The quantity $M=B^{-1}\sum_j\phi(D_j)$ is bounded on the tail by a constant times $w$, since $\phi$ vanishes at high energies. At records $M=\phi(0)+o(1)$, by $w=1$, the record first moment in §2 and
$|\phi(x)-\phi(0)e^{-x}|\le C|x|e^{-x}$ for $x\ge-1$.
On any compact scale interval only finitely many ranks contribute, by a uniform earlier-clock bound. Each rank is locally Lipschitz by [planar transport](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary). Integrating $M'$ therefore gives
$$
           \lim_n\left\langle B^{-1}\sum_j \psi(D_j)(-D'_j)
                                \right\rangle_n
                     =\lim_n\langle b'M\rangle_n=\sigma\int\psi .
$$
For fixed $0<\delta<1$, equation (8) of that note gives
$$
     -D'_j\le(3/(1-\delta)-1)D_j+
                      C_\delta[c(u)+c(u+\log\delta)].
$$
On the support of $\psi$ the normalized average of the count is bounded by (5). Hence the additive terms tend to zero in the last test. Taking $n\to\infty$ and then $\delta\downarrow0$ yields $\sigma\int\psi\le2\int r\psi(r)\,d\mu$, as required.

Subtract the lower bound and define
$$
 d\rho=d\mu-\frac{\sigma}{2}\frac{dr}{r},\qquad
 d\nu=r e^{-r}d\rho,\qquad D_*=\int d\nu .
$$
Integrating (7) from $1$ to infinity by positivity gives
$$
        \frac34\sigma+D_*=\lim_{t\to\infty}\Phi'(t)\le1.          \tag{9}
$$
To improve $3/4$ quantitatively one must force $D_*>0$ in proportion to $\sigma$. For $v(t)=t\Phi'(t)$, direct integrations give
$$
\begin{aligned}
 \Phi(t)&=\sigma[3(t-1)/4-(\log t)/2]+\int K(t,r)\,d\nu,\\
 v(t)&=\sigma(3t/4-1/2)+\int V(t,r)\,d\nu,\\
 K(t,r)&=t-1+(e^{(1-t)r}-1)/r,\qquad V(t,r)=t(1-e^{(1-t)r}).
\end{aligned}                                                     \tag{10}
$$
The small-$r$ cancellation in $K$ is useful if $\rho$ has infinite mass near zero.

## 4. A one-coordinate comparison with no averaged top error

Use $S(s;X)=F(s,X)-s\partial_s F(s,X)$ with the displayed clock. We claim
$$
 S(1;t,1,1)\text{ lies between } S(t;1,1,1)
                         \text{ and }S(1/t;1,1,1).                \tag{11}
$$
For this comparison, the integrand in $S$ is $B^{-1}\sum_j g(sE_j)-w$, where $g(x)=(1+x)e^{-x}$, with $g'(0)=0$.

Fix $t>0$ and $0<\delta<\min(t,1)$. Vary one spatial length $x$ between $1$ and $t$ at fixed $u$ and write $E(x)=-L\eta_j(Lx,L,L)$. By (7) of [the transport note](WILSON_SCALE_CLOSURE.md) and normalized top monotonicity, almost everywhere
$$
 |E'(x)|\le E(x)/(x-\delta)+C_{t,\delta}\,p,\qquad
                           p=c(u+\log\delta).
$$
Indeed one uses the earlier spatial length $\delta L$ and bounds the restored planar slope by $h(Lx,L,L)/(Lx)$. Choose a constant $C$ so $E(x)+Cp\ge0$ and $|E'|\le(E+Cp)/(x-\delta)$ throughout in the a.e. sense. Integration in either direction compares $E(t)+Cp$ with $D_j+Cp$ within a factor
$$
               M=\max\{(t-\delta)/(1-\delta),(1-\delta)/(t-\delta)\}.
$$
It follows for $D_j=r>0$ that
$$
  g(Mr)-\epsilon_j\le g(E(t))\le g(r/M)+\epsilon_j,\qquad
              \epsilon_j=C' p(r+p)e^{-c' r}                     \tag{12}
$$
for some constants $c'>0,C'$ depending on $t,\delta$. In fact $E(t)$ is within $O(p)$ of the interval $[r/M,Mr]$, on which $g$ is decreasing. Use $|g'(x)|=|x|e^{-x}$ in this neighborhood. For $D_j\le0$ all the energies here are $O(p)$ and $C'p^2$ suffices for both errors. After summation, division by $B$ and averaging, the errors tend to zero. The term linear in $p$ uses $\sup p\to0$ and (5) at clock $c'$, while $p^2$ uses (4) and $\langle p^2\rangle_n\to0$. Subtract the same $w$ throughout, pass to the limit, and let $\delta\downarrow0$ to get (11).

The clock function $S(s;1,1,1)$ is nonincreasing by (7). By (6) and symmetry,
$$
       S(1;t,1,1)=\Phi(t)+(v(t)-\sigma)/3,\qquad
           S(s;1,1,1)=\Phi(s)-v(s).
$$
Taking the upper comparison to $S(1/t;1,1,1)$ for $t>1$ and the lower one for $t<1$, (10)–(11) become
$$
\begin{array}{ll}
 \displaystyle\int J(t,r)\,d\nu\ge\sigma H(t) & (t>1),\\[2mm]
 \displaystyle\int J(t,r)\,d\nu\le\sigma H(t) & (0<t<1),\\
 H(t)=t-1-\log t,\qquad&
\end{array}
$$
$$
 J(t,r)=\left(\frac1r+\frac1t\right)e^{(1-1/t)r}
        +\left(\frac t3-\frac1r\right)e^{(1-t)r}-\frac{4t}3.       \tag{13}
$$
Indeed the residual kernel in $S(s;1,1,1)$ is $(1/r+s)e^{(1-s)r}-(1/r+1)$. From it at $s=1/t$ subtract $K(t,r)+V(t,r)/3$. Each combined kernel in (13) is integrable by (5), (7) and (10). The singular terms at zero must be combined before integration.


## 5. Two ratios suffice

Take $t=59/50,\ q=73/200,\ \alpha=69/250,\ \beta=13/5000$. The scalar certificate is
$$
 \alpha H(t)-\beta H(q)>0.00302858,\qquad
                \alpha J(t,r)-\beta J(q,r)\le0.998\quad(r>0).      \tag{14}
$$
The [script](scripts/wilson_scale_current.py) and [record](data/wilson_scale_current.json) use 160-bit Arb arithmetic. Run python3 -B scripts/wilson_scale_current.py with python-flint. The three parts of the second inequality are as follows.

* For $r\le1$, apply the mean value theorem to the difference of exponentials divided by $r$. An upper bound is $\alpha(t e^{1-1/t}+t/3)+\beta((1/q-q)e^{1-q}+4q/3)<0.51$.
* On $[1,20]$ evaluate the combined expression by interval arithmetic. Bisect whenever the upper bound cannot be certified. The check verifies containment of the exact dyadic endpoints, exhausts both children on every split and closes by depth 12.
* For $r\ge20$ the negative term $\beta(q/3-1/r)e^{(1-q)r}$ in magnitude exceeds the positive $\alpha(1/r+1/t)e^{(1-1/t)r}$ by over a factor ten, first at 20 and then by monotonicity of the ratio. The rest is at most $\alpha t/3+4\beta q/3-4\alpha t/3<0$.

Combine (13) in the two directions and integrate (14). Then $0.998D_*\ge0.00302858\,\sigma$, which proves (1) by (9).

For the first test in (2), $c\to0$ and $A(u)\le(0.75303+\epsilon)\log u+O_\epsilon(1)$ for every $\epsilon>0$. The strict slack in (1) gives $W=O(u^p)$ for some $p<1$, hence $cW\to0$. For the second test write $G=\exp(A/0.75303)$. The unit-window bound $c(u)\le 4[A(u)-A(u-1)]/(1-e^{-4})$ from normalized monotonicity gives $c\to0$ and then $cG\to0$, since $G\ge1$ and $G(u)/G(u-1)\to1$. Again $cW\to0$. In both cases the [integer crossing bound (6)](WILSON_SCALE_CLOSURE.md#2-an-integrality-obstruction-to-growth) prohibits arbitrarily large first upward crossings of $m+2/e$, so $W$ is bounded. This proves (3) by [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md).

The [Lean file](UnifiedTheory/Audit/WilsonScaleCurrent.lean) checks the finite algebra, with the spectral, limiting and interval estimates as hypotheses. [Axiom audit](scripts/CheckWilsonScaleCurrent.lean).

