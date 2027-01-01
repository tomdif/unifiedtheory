# The rank required by products of a light local reading

26 December 2026 · Proof for review · [Diagonal isolation](WILSON_DIAGONAL_ISOLATION.md) · [Long time columns](WILSON_LONG_TIME_COLUMNS.md) · [First cone](WILSON_MOMENTUM_UPPER.md)

## 1. Claim

Use the ordinary isotropic Wilson law with time length $T=P^5$, three spatial periods $P$, tick lengths $S=TD$, $s=PD$ and $s\in4\mathbb N$. The argument also works for the polynomial long clocks with $T/P^3\to\infty$ of [the second link §4](WILSON_LONG_TIME_COLUMNS.md#4-why-a-long-clock-helps). Use the same one-reference pressure and transfer assumptions. Take an ordered extraction, first refining and then increasing $P$. No upper bound on the low rank is assumed here.

Let $|F|\le1$ be a **real** positive-time reading of fixed physical support, possibly changing at every regulator. Suppose its limiting reflected spectral measure has positive weight at
$$
                             0<E<m .                               \tag{1}
$$
Fix an **even** integer $n\ge2$ and a constant $v>nm$. Put $L=\lfloor P/(\log(2P))^2\rfloor$. Write $E_i=-D\log\lambda_i$ for the absolute excitation energies in Perron units. On the extraction, for all sufficiently large $P$ and sufficiently fine grids there, at least
$$
              c\,\frac{L^{3n}}{(\log(2P))^{3n}}                     \tag{2}
$$
orthogonal states with $E_i\le v$ have momenta in a single translated window of fixed physical width, using principal differences. The translate is allowed to depend on the box and cutoff. Constants can depend on the reading sequence through its limiting weight, $m,n,v$, the support bound and the pressure bound. Equivalently the order of the lower bound in (2) holds in lower limit along the extraction. In particular at some one momentum the multiplicity through $v$ is at least
$$
                         c'\,\frac{P^{3n-3}}{(\log(2P))^{9n}} .      \tag{3}
$$
We count states with repetitions of equal levels. The proof below uses no assumption of independent particles, asymptotic scattering or triviality of the invariant field.

## 2. A difference that retains weight

Let $U_a$ denote translation by one physical unit in axis $a$, and choose $d=3n+1$. Set
$$
                     G=\prod_{a=1}^3 ((1-U_a^2)/2)^d F .
$$
This still has modulus at most one. Its positive limiting weight in (1) is strictly positive. Here is a direct argument. The measure is multiplied by $\prod_a|\sin p_a|^{2d}$. In the limiting probability law the weak limits of the positive integer powers of the unit translations in **all** four directions are the same projection $\Pi$, as in [the parallelogram proof (7)](WILSON_MOMENTUM_PARALLELOGRAM.md#4-the-invariant-sigma-field-of-bounded-local-limits) and [its long-period extension](WILSON_LONG_TIME_COLUMNS.md#3-local-limits-and-the-column-argument). Use the Cesàro average over $U_a^{2j}$ in the pairing at a fixed positive integer time delay $t$. Its limit is the pairing with $\Pi$ and hence is **independent of $t$**. On the spectral side it is
$$
                \int_{p_a\in\pi\mathbb Z}e^{-tE}\,d\nu_F .
$$
Equality of this integral at two successive positive delays, positivity and support in $E\ge0$ exclude all positive-energy mass there. Apply this for each axis separately. This step only needs the first cone and ordinary transfer positivity, without any angular density theorem. We can work on a further extraction carrying the countable translations in this argument, since (1) and all finite limiting pairings under consideration persist.

Let $\gamma>0$ be smaller than the resulting weight of $G$ in (1). At each fixed positive integer delay $t$, on the extraction the finite reflected pairing of $G$ with itself is eventually at least $\gamma e^{-tm}$. Indeed its limit integrates $e^{-tE}$ against the positive limiting measure, with the usual positive-gap tail control. We will choose just one such delay.

## 3. A positive matrix in each thermal column

Write $Q$ for the original transfer in Perron units, $p_j=\lambda_j^S/z(S)$ for the thermal probabilities in a simultaneous momentum basis, $z(r)=\operatorname{Tr}Q^r$. Include only positive transfer entries by padding the slabs with free ticks. Take
$$
   \Lambda=\{0,1,\ldots,L-1\}^3,\quad
   \mathbf x=(x_1,\ldots,x_n)\in\Lambda^n,\quad
   G_{\mathbf x}=\prod_{i=1}^n \tau_{x_i}G,\qquad N=L^{3n}.
$$
Use the same positive-time slab of $w$ ticks with bounded $w/D$ and the same padding for every product. Denote its operator by $A_{\mathbf x}$. Set $b=2w+tD$ and
$$
 \begin{aligned}
   B_{\mathbf x\mathbf y}&=A_{\mathbf x}^*Q^{tD}A_{\mathbf y},\\
   K_j(\mathbf x,\mathbf y)&=\lambda_j^{-b}
                                  (B_{\mathbf x\mathbf y})_{jj}\\
      &=\sum_i \lambda_j^{-2w}e^{-t(E_i-E_j)}
                \overline{(A_{\mathbf x})_{ij}}(A_{\mathbf y})_{ij}.
 \end{aligned}                                                       \tag{4}
$$
The matrices $K_j$ are positive semidefinite, including when retaining any subset of the indices $i$ for fixed $j$. The thermal mean of the diagonal trace obeys
$$
                 {\bf E}_p\operatorname{tr}K_j
                          \ge N\gamma^n e^{-tnm}.                   \tag{5}
$$
Indeed sum the reflected product expectations over the **ordered** tuples with repeats allowed. Dividing by $N$ gives the expectation of the $n$-th power of the real random variable
$$
             |\Lambda|^{-1}\sum_{x\in\Lambda}
                (\tau_x R_0G)(\tau_x U_0^t G),
$$
where $R_0$ is the original time reflection without conjugation. Its first moment is the ordinary reflected pairing of $G$. Use convexity of the even power. There is no separation approximation here.

## 4. The squared matrix norm

We claim
$$
          \limsup_D {\bf E}_p\operatorname{tr}(K_j^2)
                          \le C_n N(\log(2P))^{3n}.                 \tag{6}
$$
The constant can include $t$ and the fixed support bound. For each $\mathbf x,\mathbf y$ take any integers $u_1,u_2\ge1$ with $u_1+u_2=S-2b$. Dropping all off-diagonal terms in an eigenbasis gives
$$
  {\bf E}_p |K_j(\mathbf x,\mathbf y)|^2
     \le \frac{\operatorname{Tr}
             (B_{\mathbf x\mathbf y}^* Q^{u_1}
                        B_{\mathbf x\mathbf y} Q^{u_2})}{z(S)} .      \tag{7}
$$
Indeed the retained weight is $\lambda_j^{S-2b}|(B_{\mathbf x\mathbf y})_{jj}|^2$. The bound is a product expectation of modulus at most one. There are two lists of $2n$ marks with the same spatial centers $(x_1,\ldots,x_n,y_1,\ldots,y_n)$, denoted by $z_1,\ldots,z_{2n}$. Each mark is $G$ or its reflected or conjugated version. Changing the time split moves one list relative to the other, without changing the left hand side. In particular the choice of the late list in [diagonal isolation](WILSON_DIAGONAL_ISOLATION.md#2-choice-of-the-second-time) is admissible, since each list lies in a bounded time slab and the chosen gaps have room on both sides. The split can depend on the entry of the matrix being estimated.

Set
$$
         R=\max_{a=1,2,3}\ \max_{1\le i\le 2n}\
                      \min_{j\ne i}|z_{i,a}-z_{j,a}|_P,
$$
where the last distance is on the circle of length $P$. When $R$ is large, expand only the difference in the maximizing axis of the winning mark of the first list. It commutes with time reflection. All remaining differences are part of bounded marks with fixed support margins. By [the isolation estimate (1)](WILSON_DIAGONAL_ISOLATION.md#1-the-estimate), (7) is bounded in mesh upper limit by
$$
             C_n \min\{1,(\log(2P)/(1+R))^d\}.                     \tag{8}
$$
For small $R$ use the trivial bound. Using an upper limit entrywise is legitimate since $P$ is fixed first.

The count of ordered tuples with $R\le r$ for $r\ge0$ is at most
$$
                           C_n L^{3n}(1+r)^{3n}.                    \tag{9}
$$
In one coordinate join two of the $2n$ positions when within $r$. There are no isolated positions, so there are $c\le n$ components. For each choice of a spanning forest, roots cost at most $L^c$ and the remaining positions at most $(2\lfloor r\rfloor+1)^{2n-c}$. There are only a bounded number of forests for fixed $n$. For $1+r\le L$ this gives $C_n L^n(1+r)^n$, and for $1+r>L$ use the unrestricted count. Multiply over the three axes, which can have different forests. Sum (8) with (9), first up to $\log(2P)$, then on doubling shells above that value. Since $d>3n$ the result is (6).

## 5. Keeping only low energies in one momentum window

Choose $\epsilon>0$ with $nm<v-\epsilon$. Fix a positive integer $t$ sufficiently large that
$$
                       e^{-t(v-\epsilon)}
                                     < \gamma^n e^{-tnm}/4 .
$$
Keep no rows for $E_j>\epsilon$. For $E_j\le\epsilon$ retain only those $i$ with
$$
                    E_i\le v,\qquad \|k_{ij}\|_\infty<k_0,          \tag{10}
$$
where $k_{ij}$ is the actual principal momentum difference in physical units and $k_0>v$ is fixed. Call the resulting positive matrix $K_j'$, so $0\le K_j'\le K_j$. At most a fixed small fraction of (5) is lost.

* For each $\mathbf x$ the thermal second moment of $K_j(\mathbf x,\mathbf x)$ is at most one by (7), using any split. Discarding atypical $j$ therefore costs $o(N)$ by [long time (5)](WILSON_LONG_TIME_COLUMNS.md#4-why-a-long-clock-helps) and Cauchy–Schwarz.
* The sum over $E_i>v$, $E_j\le\epsilon$ costs at most $N e^{-t(v-\epsilon)}$, using the zero-delay bound on each thermally averaged diagonal.
* For the remaining high momenta, $-\epsilon\le E_i-E_j\le v$, so removing the delay factor costs at most $e^{t\epsilon}$. The zero-delay weight for this range and $\|k_{ij}\|_\infty\ge k_0$ is $o(1)$ per product, **uniformly** over $\mathbf x$.

For the last assertion each product uses a box of radius at most $C+2L$ in space and fixed width in time. In [the long-box cone proof §2](WILSON_LONG_TIME_COLUMNS.md#2-geometry-for-the-first-cone) use the support margin $b_*=C_0(1+L)$ instead of a constant, with $C_0$ large. This fits the diagonal strips because $b_*/P\to0$. The occupied strip thicknesses can still each be extended to $s/4-1$ ticks as in that proof. The log of the separate bounds is at most $C P^{4+a}$ independently of the number of constituent marks or the tuple. Only kernel modulus at most the ordinary one is used. The vertical axial edges separate the two entire supports, with room to place one in each half-period. At fixed $P$ all radii are fixed before refinement. In [the strip maps and harmonic estimate §§2–4](WILSON_MOMENTUM_UPPER.md#2-two-diagonal-motions-and-the-joint-domain-of-continuation), at a delay $\alpha P$ with fixed $0<\alpha\le1/2$ the factors from approaching the strip boundary remain polynomial in the **log bound**, since the image margin used there is at least $c_\alpha/P$. The available imaginary height is at least
$$
       \frac{P}{\pi}\operatorname{arsinh}(\sin\pi\alpha)
                         -C_{\alpha,a} b_*\log(2P).
$$
This follows by replacing $P$ with $P-4b_*$ and $\alpha P$ with $\alpha P-3b_*$ in the height formula there, then losing a sufficiently large multiple of $b_*\log(2P)$ to screen the two horizontal edges. The loss is $o(P)$ with our $L$. The tightness and positive moment argument at fixed $P$ is unchanged. Choose $\alpha$ so that $k_0\operatorname{arsinh}(\sin\pi\alpha)/\pi> v\alpha$. This gives exponential suppression in $P$ for the stated weight.

It follows that $\mathbb E_p\operatorname{tr}K_j'\ge c_0 N$ eventually in ordered lower limit, with $c_0>0$. By the trace inequality for positive matrices and Cauchy–Schwarz in $j$,
$$
   ({\bf E}_p\operatorname{tr}K_j')^2
       \le ({\bf E}_p\operatorname{rank}K_j')
                   ({\bf E}_p\operatorname{tr}((K_j')^2))
       \le ({\bf E}_p\operatorname{rank}K_j')
                   ({\bf E}_p\operatorname{tr}(K_j^2)).
$$
The last comparison follows by expanding $K_j=K_j'+(K_j-K_j')$ and using nonnegative trace of a product of positive matrices. Equation (6) now forces (2) for some $j$. Indeed each retained $i$ contributes at most rank one by (4). The momentum window contains at most $(2+k_0P/\pi)^3$ lattice momenta, regardless of wrapping about the initial momentum. Dividing by this count gives (3).

The rank conclusion concerns the finite-volume spectrum, even though (1) refers only to a limiting local measurement. In particular the proof has no energy labels assigned to auxiliary blocked configurations.
