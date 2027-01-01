# A bound on all moving states from two ordinary clocks

24 December 2026 AST · Proof for review · [Earlier cube criterion](WILSON_CUBE_RANK.md) · [Unit shifts](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) · [Checks](scripts/wilson_thermal_orbits.py) · [Lean](UnifiedTheory/Audit/WilsonThermalOrbits.lean)

## 1. The estimate

Write $z(t)=\operatorname{Tr} e^{-tH}$ in Perron units on one spatial torus, with $H\ge0$, and $z_{\rm mov}(t)$ for the part with at least one nonzero momentum component. For an ordinary Wilson extraction with the unit-shift property below,
$$
       \boxed{\quad z_{\rm mov}(t)\ \le\ 15\,[z(t)-z(2t)] .\quad}    \tag{1}
$$
No hypothesis on the spectrum at momentum zero, number of levels, electric sectors, or size of the partition function is needed. Both traces use the **same** spatial geometry and vacuum. The constant 15 is a convenient upper bound. A similar inequality holds for any trace-class positive transfer with nonnegative kernel and a connected group of symmetries acting continuously on the normalized kernel rows.

Here is a finite version. Let $S$ be a real, positive semidefinite, trace-class contraction on $L^2(\pi)$ with a nonnegative kernel. Let a finite group $\mathcal T$ act by measure preserving transformations commuting with $S$, with generators $U_1,\ldots,U_d$, and write $A$ for the orthogonal projection on its invariants. Put
$$
   z=\operatorname{Tr}S,\quad \Delta=z-\operatorname{Tr} S^2,\quad
              b_j=z-\operatorname{Re}\operatorname{Tr}(U_j S).
$$
Then
$$
     \boxed{\quad \operatorname{Tr}((1-A)S)
                  \le15\Delta+20000\sum_j b_j .\quad}              \tag{2}
$$
The group may be arbitrarily large. The generator terms are necessary in this generality. For instance a transfer equal to the identity on a finite set permits a nontrivial permutation of its points even though $\Delta=0$.

For the ordinary Wilson transfer $S$ is the transfer in Perron units raised to the specified clock power. Use the full cut space, with gauge projection built into the kernel. Spatial translations act by permutations of link variables. One may equally use the ground-state Markov representation. For each fixed spatial geometry with an even number of ticks on each axis, [GBR1250](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) gives $p_j/N_j\to0$ modulo one for every state of nonvanishing thermal probability at the axis clock $N_j$. The required rectangular log bounds follow for each fixed compact set from the ordinary extraction on positive ratios. At fixed physical $t$, all states of bounded physical energy have this property uniformly along the refinement, by the bound at the axis clock. The earlier-clock trace bounds the remainder at $t$ by $e^{-tR/2} z(t/2)$ above physical energy $R$ (or use a slightly earlier clock allowing for rounding). Thus $b_j\to0$ for the three one-tick translations. This proves (1) with a limsup on the moving weight, using only convergence of the ordinary traces and unit-shift control. In particular we do not have to identify a growing set of exact integer labels. All subsequent estimates use this order of limits.

## 2. Normalized rows

Take an orthonormal family of real eigenfunctions $f_i$ with positive eigenvalues $\lambda_i$ of $S$, counting multiplicity. Let
$$
   F(x)=(\sqrt{\lambda_i}f_i(x))_i,\qquad s(x)=\|F(x)\|,
   \qquad u_x=F(x)/s(x),\qquad d\mu(x)=s(x)^2d\pi(x).
$$
This is defined $\mu$-almost everywhere since $\int s^2\,d\pi=z$. Ignore the zero rows. In coefficient space let
$$
      D=\int u_x u_x^*\,d\mu(x)=\operatorname{diag}(\lambda_i).
$$
It is a positive contraction. The group acts orthogonally on coefficient space, $u_{gx}=g u_x$ in that representation, and preserves $\mu$. These identities hold off a common null set for a finite group. In particular all the quantities below attached to one row are constant along its orbit. Write
$$
    r(x,y)=\langle u_x,u_y\rangle,\qquad
    q(x)=\int r(x,y)^2d\mu(y)=\langle u_x,D u_x\rangle,\qquad
    \eta(x)=1-q(x).
$$
We have $0\le r(x,y)\le1$ for $\mu\times\mu$-almost all pairs by kernel nonnegativity, since the kernel of $S$ is $s(x)s(y)r(x,y)$. For correlations $c=\langle u_x,u_{gx}\rangle$ along the same orbit we will not need a pointwise kernel assertion on a graph of measure zero.

Define
$$
                    G(x)=\int r(x,y)(1-r(x,y))\,d\mu(y).
$$
Both $G$ and $\eta$ are nonnegative. There are two global estimates with no dimension factor:
$$
        \int\eta\,d\mu=\Delta,\qquad
        \int G\,d\mu=\langle s,Ss\rangle-\operatorname{Tr}S^2
                      \le\Delta .                                  \tag{3}
$$
Indeed the integral of $r^2$ in both variables is $\operatorname{Tr}D^2$, and in the integral of $r$ the factors of $s$ left over give exactly the displayed quadratic form.

## 3. Excluding an intermediate overlap

Fix two rows $u=u_x,v=u_{gx}$ with $1/2\le c=\langle u,v\rangle\le1$. Put $a=\langle u,u_y\rangle$, $b=\langle v,u_y\rangle$ and $R=\sqrt{2+2c}$. For almost every $y$, $a,b\in[0,1]$ and
$$
            a(1-a)+b(1-b)\ \ge\ 2(2/R-1)\,ab .                    \tag{4}
$$
For a proof put $w=a+b\le R$ by Cauchy–Schwarz. After rearrangement the left minus right is $w-w^2+4(1-1/R)ab$, nonnegative when $w\le1$. For $w\ge1$ the Gram determinant gives $2(1+c)ab\ge w^2-1+c^2$. It suffices to check
$$
       w-w^2+4(1-1/R)(w^2-1+c^2)/R^2\ge0 .
$$
This is concave in $w$ because $4(R-1)\le R^3$ for $\sqrt3\le R\le2$. At 1 it is nonnegative, and at $R$ it vanishes, since $R^2-1+c^2=(1+c)^2=R^4/4$.

Integrating (4) over $y$ gives
$$
              G(x)\ge (2/R-1)\,(c-\eta(x)).                        \tag{5}
$$
Indeed the integral of $ab$ is $\langle u,Dv\rangle\ge c-\eta(x)$ by Cauchy–Schwarz for $1-D$ and equality of $\eta$ on the orbit. The left side of (4) integrates to $2G(x)$.

For $1/2\le c\le51/100$ we have $c(2/R-1)\ge1/13$. On squaring positive sides this is $169c^3-143c^2+27c+1\le0$, a convex polynomial on that interval, negative at both endpoints. Hence any such overlap forces
$$
                           1\le13G(x)+2\eta(x).                     \tag{6}
$$
If $\eta(x)\ge c$ this follows from $c\ge1/2$, and otherwise divide (5) by $c(2/R-1)$. On the whole interval $1/2\le c\le1$ we also have
$$
                          1-c\le8G(x)+\eta(x).                      \tag{7}
$$
In fact $2/R-1=2(1-c)/(R(2+R))\ge(1-c)/4$. This gives $4G\ge(1-c)(c-\eta)$, also valid for a negative right side. Divide by $c$, using $1/c\le2$ and $(1-c)/c\le1$.

## 4. Following a path in the orbit

For the finite group, at row $x$ put $d_j(x)=\|u_x-U_j u_x\|$ in coefficient space. If all these lengths are at most $1/100$, then moving along any word by **right** multiplication by one generator or its inverse changes the vector by at most $1/100$, hence changes its inner product with $u_x$ by at most that amount. If the inner product ever goes below $1/2$, the last step down through $1/2$ has an endpoint in $[1/2,51/100]$. Use (6) in this case. If all inner products are at least $1/2$, use (7) on each.

The orbit average of the inner products is the squared norm of the projection of $u_x$ onto the invariant space in coefficient coordinates. Write that projection as $A'$ and put $m(x)=1-\|A'u_x\|^2\in[0,1]$. In either case, including a generator longer than $1/100$ by a direct bound,
$$
              m(x)\le 13G(x)+2\eta(x)+10^4\sum_j d_j(x)^2 .
$$
The integral of $m$ is $\operatorname{Tr}((1-A)S)$, while that of $d_j^2$ is $2b_j$. Integrating and using (3) proves (2).

For a compact connected group acting continuously in coefficient space, assume the row equivariance almost everywhere for each group element. The same proof uses a countable dense subgroup to make all row identities simultaneous. By continuity its overlaps are dense in the connected image. One can take the near-crossing interval strictly inside $[1/2,51/100]$ if a value below $1/2$ occurs. Otherwise average (7) using continuity and Haar measure. This gives (1) directly with the projection onto group invariants.


## 5. Two clocks and one tested symmetry class

At fixed spatial geometry let $H_0$ be a point group of order $h$ normalizing translations and permuting the electric center actions on physical states. Put $r=8h$. Let $\Gamma_K$ be the excitation energy of the $(K+1)$st simultaneous invariant of translations, the center and $H_0$, with the vacuum counted first. Use the liminf at refinement and put
$$
      a=1-e^{-t\Gamma_K},\quad d=1-\frac{z(2t)}{z(t)},\quad
                          \Delta=d z(t).
$$
Assume $a>0$. Projecting first to zero momentum and then averaging over the finite group costs at most the factor $r$ in the trace. Indeed even after the translation average every summand is a nonnegative integral, since translations, site symmetries and seam flips preserve the cut measure and act by pullback. Retain the identity in the remaining average. On the tested space the first $K$ terms have sum at most $K$, and the rest have sum at most $\Delta/a$ by termwise comparison to the trace drop. In particular (1) gives
$$
         z(t)\big[1-(15+r/a)d\big]\le rK .                          \tag{8}
$$
This proof works on the meshes with an additive $20000\sum b_j$ on the right and the actual mesh energies in $a$. It also gives, for $K=1$, with $z_{\rm proj}$ retaining all translations but imposing center and $H_0$ invariance,
$$
   z_{\rm proj}(t)-1\le (15+1/a)d z(t)
          \le\frac{r(15+1/a)d}{1-(15+r/a)d}                        \tag{9}
$$
when the denominator is positive. The first inequality bounds the moving part by its entire ordinary weight. In particular $d/a\le1/[2(15+r)]$ gives $z(t)\le2rK$, and for $K=1$ the projected excess is then at most $32r d/a$.

Take a rational spatial cube of side $L$ and $t=L/2$. For $H_0$ trivial or the three coordinate reflections, respectively, (9) gives a uniform positive neutral or neutral reflection-even gap on large even cubes of all sufficiently fine compatible meshes once $d/a$ is sufficiently small at **one cube**. Use [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) or [K93](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md#6-returning-to-one-projected-thermal-test) with slack. If the corresponding threshold is $\tau$, for example take $d/a<\min\{1/[2(15+r)],\tau/(64r)\}$. Use mesh clocks half the spatial period. This replaces [the finite list of cube tests](WILSON_CUBE_RANK.md#7-a-finite-list-of-cube-tests) by one ratio in Perron units at a **single spatial size**. Knowledge of the Perron normalization matters here.

Equations (8)–(9) also apply to a positive kernel obtained by first projecting onto a subgroup, provided the translation and remaining symmetry actions preserve that subspace and the projection is a nonnegative group average. For example, take the center-neutral trace from the outset and use $r=h$. Such a projection preserves unit-shift control because the generator defects are nonnegative sums over the omitted and retained joint sectors separately.

## 6. An integrated comparison with no rate or uniform vacuum bound

For the ordinary four-cube, retain $f(u)=\log W(e^u)$ and $g(u)=c(e^u)$ from [the cube calculation](WILSON_CUBE_RANK.md#6-choosing-a-scale). Put $D_1(L)=L\Gamma_1(L)$ and $a(L)=1-e^{-D_1(L)/2}$. Suppose $H_0$ is trivial or the coordinate reflections and suppose no witness of §5 occurs. There is then an absolute $\xi>0$ such that, with $l=\log 2$,
$$
 \begin{split}
    \xi a(e^u) &\le 1-z_L(L)/z_L(L/2) \\
    &\le\log \big[z_L(L/2)/z_L(L)\big]\\
    &\le f(u-l)-f(u)+7g(u-l)+g(u)/2 ,\qquad L=e^u .               \tag{10}
 \end{split}
$$
Indeed increase the three spatial sides from $L/2$ to $L$ at the same clock, paying a log cost at most seven times the scaled vacuum excess at $L/2$ by pressure monotonicity. Changing normalization to the Perron energies costs $g(u)/2$ in the ratio. In the last line it is important to keep the **signed** difference of cube logs.

One can integrate using any nonnegative continuous minorant $A(u)\le a(e^u)$ imposed only at rational $e^u$, since the right side is continuous. As $f\ge0$, (10) gives
$$
       \boxed{\qquad
         \xi\int_{u_0}^U A(u)\,du
          \le\int_{u_0-l}^{u_0} f(u)\,du+
                           \tfrac{15}2\int_{u_0-l}^U g(u)\,du .
       \qquad}                                                      \tag{11}
$$
A single violation suffices for the asserted gap. For example if $\int^\infty A=\infty$ and along a subsequence $\int_{u_0-l}^U g=o(\int_{u_0}^U A)$, a witness exists. This permits a deteriorating test and large isolated pressure peaks. It includes a positive lower bound on $D_1$ on just a set containing intervals of positive lower logarithmic density with a continuous minorant of positive lower average, and vanishing lower logarithmic average of the vacuum correction. Neither the integrated estimate for $g$ nor the required test is established here for the refining Wilson law.

## 7. A bounded cluster without a vacuum-pressure assumption

Take the full set of assumptions of [the cube calculation](WILSON_CUBE_RANK.md#1-a-pressure-and-multiplicity-criterion), including common physical bulk subtraction and $f(u)e^{-4u}\to0$ as for the actual bulk. Allow the full cubic group. Use $a(L)=1-e^{-D_K(L)/2}$, $d(L)=1-z_L(L)/z_L(L/2)$ at $t=L/2$ as in §5. For each fixed $K$ there is a sufficiently small absolute $\xi_K>0$ such that the following condition suffices for [uniform separation above a finite cluster](WILSON_CUBE_RANK.md#1-a-pressure-and-multiplicity-criterion) on large spatial triples of aspect at most four:
$$
       a(L)>0,\qquad d(L)\le \xi_K a(L)
                  \qquad(\text{all sufficiently large rational }L). \tag{12}
$$
Here even the reference to $p_3$ has disappeared from the hypothesis. It is recovered as follows.

By (8), $z_L(L/2)\le2rK$ if $\xi_K$ is sufficiently small. By continuity the upper bound and $\Delta=z_L(L/2)-z_L(L)\le2rK\xi_K$ apply at all sufficiently large $L$. For the thermal weights $w_i=e^{-L E_i/2}$, $0\le w_i\le1$, one has $\sum w_i(1-w_i)=\Delta$. Rounding each to 0 or 1 at $1/2$ costs at most $2\Delta$ in total. Thus $z_L(L)$ differs from an integer by at most $3\Delta$. With $3\Delta<1/4$, continuity forces one and the same integer $k\ge1$ on the entire tail. Moreover the mean excitation energy in units $1/L$ at clock $L$ satisfies
$$
    M(L)=\frac{\sum_i (-2\log w_i)w_i^2}{z_L(L)}
        \le2\Delta
$$
by $-w\log w\le 1-w$. The Shannon entropy at the cube clock is therefore
$$
       \mathcal H(u)=\log z_L(L)+M(L),\qquad
             |\mathcal H(u)-\log k|\le 10 rK\xi_K .
$$
From symmetry of the four clock readings the exact relation is $f'=4(f-\mathcal H)$. Integrate towards infinity, using the stated bulk convention:
$$
       f(u)=4\int_0^\infty e^{-4v}\mathcal H(u+v)\,dv .
$$
It follows that $|f-\log k|\le10rK\xi_K$ and $0\le g=f-\log z_L(L)\le16rK\xi_K$. In particular $1+\liminf W\le1+2rK\exp(16rK\xi_K)$. Choose $\xi_K$ so that the product of this bound and $16rK\xi_K$ is smaller than the absolute constant in [K1345](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md). K1346 proves the assertion. This permits arbitrarily small splittings inside the cluster, and the statement does not identify a unique continuum vacuum.

For an application to a reconstructed theory one still needs the transfer extraction, the input estimates on the chosen trajectory and the [local field hypotheses](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input). The ordinary trace drop, as distinct from its ratio, already carries information about the number of states. Equation (8) is what permits a **relative** test in (12) without knowing that number outside the tested symmetry class.


## 8. Checks and size of the constant

A universal connected-group constant cannot be less than $2+\sqrt2$. On the circle with Haar probability use convolution by
$$
                  (2+2\cos\theta)^n/\binom{2n}{n}.
$$
This nonnegative kernel has Fourier multipliers $\binom{2n}{n+j}/\binom{2n}{n}$, zero outside $|j|\le n$. The traces are $z=4^n/\binom{2n}{n}$ and $z_2=\binom{4n}{2n}/\binom{2n}{n}^2$ by the binomial theorem. The moving weight is $z-1$. Stirling's formula gives $(z-1)/(z-z_2)\to(1-1/\sqrt2)^{-1}$. This example concerns abstract positive kernels.

[Exact arithmetic](scripts/wilson_thermal_orbits.py) checked (4) on 166,834 admissible Gram triples and (2) on 480 finite cyclic convolution kernels. In 111 cases the bound failed on dropping the finite generator term. [Saved checks](data/wilson_thermal_orbits.json) also include the circle example through $n=4096$. The [19 Lean results](UnifiedTheory/Audit/WilsonThermalOrbits.lean) cover the pointwise Gram estimate, crossing interval, finite summation and parts of the trace and entropy bounds. [Axiom audit](scripts/CheckWilsonThermalOrbits.lean). These checks do not formalize the operator argument, the Wilson continuum limit or the large-volume amplification.

