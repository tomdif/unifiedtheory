# Identifying the eight electric sectors and the smaller splittings

23 December 2026 AST · Conditional research proof for review · [Ordinary eight-level estimate](WILSON_SYM27_EIGHT_STATES.md) · [Center pair estimates](WILSON_SYM27_CENTER_PAIRS.md) · [Diagonal actions](WILSON_SYM27_DIAGONAL_RUNS.md)

## 1. Proposed result

Use the hypotheses of the three linked arguments, including their analytic reductions. The spatial side is $n=2^k m$ for fixed sufficiently large $m$, the terminal parameter is $b=b_k\to\infty$, and the earlier run is arbitrary within those estimates. Use the gauge-invariant Wilson transfer on the **original** spatial cube. Divide by its largest eigenvalue and call the resulting operator $K$. On the three periodic spatial directions let $G=(\mathbb Z/2)^3$ act by center operations, multiplying the links through the chosen seams by $-1$. Write $\chi_p(g)=(-1)^{p\cdot g}$ for the characters, and use bit vectors for both indices.

**Claim.** For sufficiently large $b$ the first eight levels, including the vacuum and counting multiplicity, have exactly one state in each of the eight electric sectors. Let $E(p)$ be the log energy per fine tick of this state and put $\epsilon_p=2^k E(p)$. The vacuum has $p=0$. Define for $g\ne0$
$$
             J_g=-\frac18\sum_{p\in G}\chi_p(g)\epsilon_p .
$$
Then, uniformly in the allowed earlier run,
$$
 \boxed{\displaystyle
       J_g>0,\qquad -\frac{\log(m J_g)}{\sqrt b}=D_n(g)+o(1),
      \qquad D_n(g)=\sqrt{|g|}\int_0^\pi
                                    \sqrt{2v_{n,|g|}(x)}\,dx.}       \tag{1}
$$
Here $v_{n,d}$ is the fine one-loop potential on the diagonal of $d$ angle coordinates as defined in the diagonal-actions proof. In particular the cost for several signs is strictly between $\sqrt d\,S_n$ and $d S_n$ when $d>1$. This strict separation will allow the sign of a difference of nearly equal energies to be read from a probability.

Write $J_d$ for the common value at $|g|=d$, and $\epsilon^{(d)}$ for the energy in any sector of weight $d$. These equalities within each weight follow from spatial permutations of the original transfer. Inversion gives
$$
 \begin{split}
     \epsilon_p&=\sum_{g\ne0}J_g(1-\chi_p(g)),\\
     \epsilon^{(1)}&=2(J_1+2J_2+J_3),\\
     \epsilon^{(2)}&=4(J_1+J_2),\\
     \epsilon^{(3)}&=2(3J_1+J_3).
 \end{split}                                                         \tag{2}
$$
Consequently the three excitation groups have multiplicities $3,3,1$ and ratios tending to $1:2:3$. The smaller differences
$$
  2\epsilon^{(1)}-\epsilon^{(2)}=4(J_2+J_3),\qquad
  3\epsilon^{(1)}-3\epsilon^{(2)}+\epsilon^{(3)}=8J_3                 \tag{3}
$$
are strictly positive and have exponents $S_{n,2},S_{n,3}$, respectively. The first excited **neutral** level lies outside these eight and so satisfies the one-sided bound on the eighth excitation in (1) of the eight-level argument. The results here are for the weak finite box. They neither estimate the neutral mass in infinite volume nor establish a continuum limit.

## 2. A finite-slab reading on the original lattice

Use the two probe placements of the [center pair estimate](WILSON_SYM27_CENTER_PAIRS.md), writing $N=\sqrt b$, $r=r_1,r_2$, with the same $T,\xi,R$ for both. At a block beginning at $l$ set
$$
              F_p(l)=\mathbf1_{\{\text{seed at }l\}}\chi_p(s(l)),
$$
defined to be zero off the event. This is gauge invariant. A center operation reverses precisely the corresponding averaged principal angles about $\pi/2$, preserves the clean test and translates the center index. Thus $F_p$ transforms by $\chi_p$.

We need this fact on the **fine** transfer, including control of the size of the support after lifting. Use the forward transition of [the quiet test](WILSON_SYM27_QUIET_TEST.md#3-marks-that-can-be-charged-at-their-own-sites) without any of the expansions used to estimate the integral. The mean of $F_p(0)$ over all auxiliary randomness given the fine links is a real observable $f_p$, $|f_p|\le1$, on a slab of width
$$
                         w\le 2^k(R+C)                                \tag{4}
$$
for a fixed $C$ depending on the choices of the transition. Here and below a slab can include the spatial links on its endpoint slices.

Indeed each forward step uses finite geometric readings. These include the detection and boundary paths for isolated repairs, the fixed order of sixteen offsets for thinning, the sym27 paths and the pin bits. The test $Q_i$ uses a **fixed** truncation and fixed number of virtual refinements in its definition. It is separate from the longer approximations of a stationary center used only to estimate reverse integrals. In a backward reading of the forward map a time interval of length $v$ requires length at most $2v+C'$ one level earlier, including all marks used, with the initial decisions of fixed radius. Iteration gives (4). Use independent random numbers for all the forward link draws and bits. At separation and complementary separation both larger than the slab width, the two probe values are conditionally independent given the fine links. Their conditional means have identical formulas shifted by $2^k r$. The statements also cover $k=0$.

The center operations on the fine lattice can be represented by seams between cells so that their images on the output are the desired coarse seams. To check covariance, the signs are a flat central field with the chosen holonomies. Every transport in a contractible repair box between fixed endpoints picks up the same sign, including a product of paths through a boundary vertex. In particular the repaired link transforms like the original link. Every path in the pin average has the same endpoints and the same lift displacement. The common sign passes through the polar rule, including a singular prescription by one such path. The link noise laws are unchanged in the relative coordinates, so the pins couple equivariantly. All the mark decisions use invariant data, including the finite virtual tests, for which a central seam is a site gauge on the cover. Box sizes can be taken to fit inside the fixed minimum $m$. Iterating gives the transformation by $\chi_p$ for $f_p$ under the fine seams. Different placements with the same signs differ by a periodic site gauge. The same covariance for ordinary site gauges follows by changing the integration variables of the auxiliary kernels. This uses the actual local forward prescription even in configurations with rough regions.

Let $A_p$ be the fine slab integral with insertion $f_p$, including the usual half spatial weights at the two ends and the Perron normalization for its $w$ ticks. It has a real kernel and
$$
    |A_p(x,y)|\le K^w(x,y),\qquad \|A_p\|_{2\to2}\le1,\qquad
                    U_g A_p U_g^{-1}=\chi_p(g) A_p,                 \tag{5}
$$
where $U_g$ implements the fine center action. The norm follows by applying the positive kernel to the absolute value of the input and using $\|K^w\|=1$. For the sector statement transform both boundary variables and all interior links by the same spatial seam. In particular $A_p$ maps the vacuum into sector $p$. The simple positive vacuum is invariant by uniqueness and positivity. The insertions need not be self-adjoint, and no reflection of the time-asymmetric blocking convention is used.

## 3. From the two probes to a state in every sector

With $p_g(r)$ from (2) of the center pair estimate define
$$
                 C_p(r)=\sum_{g\in G}\chi_p(g)\,p_g(r).
$$
This is exactly the product correlation of $F_p(0)$ and $F_p(r)$. Using conditional independence in §2 and then the ordinary slab integral,
$$
 C_p(r)=\frac{\operatorname{Tr}\big(A_p K^{2^k r-w}
                             A_p K^{2^k(T-r)-w}\big)}
                          {\operatorname{Tr} K^{2^k T}}.            \tag{6}
$$
The same real operator occurs twice. By (3) of the center pair estimate $C_p(r)\to1$ for every character.

Let $P$ be the projection onto the first eight states and $P_0$ that onto the vacuum $\Omega$. By the [eight-level result](WILSON_SYM27_EIGHT_STATES.md#6-the-number-of-levels-and-the-exponential-rate) there is a separated eight-dimensional subspace for large $b$, invariant under $G$. We can replace $K^{2^k(T-r)-w}$ by $P_0$, $K^{2^k r-w}$ by $P K^{2^k r-w}$, and the denominator in (6) by one with total error at most $O(e^{-K_0 N})$ for **every** fixed $K_0$. Here $K_0$ denotes an error exponent. To see this, at the earlier clock $s_0=2^k\lceil e^{aN/2}\rceil$ the normalized trace tends to eight by the same proof. For any $s\ge s_0$, the trace tail from level $j$ is at most $z_n(s_0)e^{-(s-s_0) E_j}$. In the long complementary arc use $j=1$, $n E_1=e^{-(S_n+o(1))N}$ and $\log T=(S_n+\tau)N+o(1)$. In the shorter arc use $j=8$, $n E_8\ge e^{-o(N)}$ in the one-sided sense and $\log r\ge aN$. The lost width in (4) is negligible in both. These positive tails are trace norms, so (5) gives the asserted estimate in the numerator too.

If $P$ missed sector $p$, the term after the replacement would vanish, contradicting $C_p(r)\to1$. Hence all eight sectors occur, each once. Write $v_p$ for a real unit vector in each, with $v_0=\Omega$. Equation (6) becomes
$$
 \begin{split}
 C_p(r)&=c_p e^{-r\epsilon_p}+O(e^{-K_0 N}),\\
 c_p&=e^{w E(p)}
          \langle\Omega,A_p v_p\rangle\langle v_p,A_p\Omega\rangle .  \tag{7}
 \end{split}
$$
Since $r\epsilon_p\to0$, $c_p\to1$. Its precise error need not be estimated. In particular $C_p(r)$ and $c_p$ are positive for large $b$. The common slab and common circle in (6) give the *same* $c_p$ for the two readings. Subtract their log formulas to eliminate it.


## 4. Separating the smaller differences

For $g\ne0$ form the inverse character transform
$$
             L_g(r)=\tfrac18\sum_p\chi_p(g)\log C_p(r).
$$
Write $u_0=0$, $u_g=p_g(r)/p_0(r)$ for $g\ne0$. Then $\|u\|_1=o(1)$. The constant term $\log p_0(r)$ drops out, and the convergent logarithm series gives, using group convolution,
$$
                  L_g(r)=\sum_{j\ge1}\frac{(-1)^{j+1}}{j}
                                         (u^{*j})_g .                \tag{8}
$$
An absolute error estimate quadratic in $\|u\|_1$ could hide an effect we are trying to measure. Instead use the cost of a list of $j$ nonzero charges with sum $g$. By (5) of the diagonal-actions proof and (3) of the pair estimate, since $p_0\ge1/2$,
$$
 \frac{(u^{*j})_g}{u_g}\le 7^j\,2^{j-1} r^{j-1}
      \exp\{[-(j-1)\Delta_0+6(j+1)\tau]N\}\qquad (j\ge2).             \tag{9}
$$
Since $j+1\le3(j-1)$ and $\log r\le2aN+o(1)$, the right sides sum to $o(1)$ by the choices of $a$ and $\tau$. Thus
$$
       L_g(r)=(1+o(1))p_g(r),\qquad
       0<\frac{L_g(r_1)}{L_g(r_2)}\le (1+o(1))
                                     \frac{r_1}{r_2}e^{12\tau N}=o(1).
$$
On the other hand (7) gives
$$
          L_g(r_2)-L_g(r_1)=(r_2-r_1)J_g+O(e^{-K_0N}).                \tag{10}
$$
Take $K_0$ larger than all costs plus one. It follows that $J_g=(1+o(1))p_g(r_2)/r_2>0$ and that the limsup of the absolute error in (1) is at most $6\tau$. The transfer energies on the left of (1) are independent of $\tau$ and of the auxiliary probe. Let $\tau$ decrease to zero. This proves (1). The equalities (2)–(3) follow by Fourier inversion using $\epsilon_0=0$ and by counting odd intersections with the support of $p$. Strict separation of the three costs proves all the rate and ordering assertions of §1.

## 5. An ordinary transfer scaling law

For large $b$, identify the eight-dimensional spectral subspace with functions on $G$ with uniform probability, by sending $v_p$ to $\chi_p$. In this representation the restriction of $K^{2^k}$ is exactly $\exp(Q)$ with
$$
               (Qf)(x)=\sum_{g\ne0}J_g[f(x+g)-f(x)] .
$$
Indeed $Q\chi_p=-\epsilon_p\chi_p$. The sign in (1) is needed for this to be a continuous-time Markov generator. On the time scale $1/J_1$ the generator $Q/J_1$ tends to that of three independent signs, each flipping at rate one.

For example take integer $s$ with $sJ_1/2^k\to u\in(0,\infty)$ and write $z_n(s)=\operatorname{Tr} K^s$. The tail estimate of §3 still applies beyond level seven. For a center twist $g$ the traces satisfy
$$
 \begin{split}
    z_n(s)&\longrightarrow(1+e^{-2u})^3,\\
    \frac{\operatorname{Tr}(U_g K^s)}{z_n(s)}
              &\longrightarrow(\tanh u)^{|g|},\\
    \frac{z_n(s)^2}{z_n(2s)}
              &\longrightarrow\left(\frac{(1+e^{-2u})^2}{1+e^{-4u}}\right)^3 .
 \end{split}                                                        \tag{11}
$$
These limits hold uniformly for $sJ_1/2^k$ in compact subintervals of $(0,\infty)$, evaluating the limiting functions at that argument. For the second line sum $\chi_p(g)e^{-2u|p|}$ over the eight characters, factorizing over the bits. These are properties of the original transfer on the fixed weak box. No identification of its pointwise wavefunctions with indicator functions of sign regions is required.


## 6. Cross-checks

The [seventeen Lean deductions](UnifiedTheory/Audit/WilsonElectricRates.lean) include a weighted infinite-series version of (8)–(9). Set $w=-u$, and set $D_n(0)$ temporarily to $\Delta_0$ in the majorant only. The lifted function still obeys the triangle inequality with margin $\Delta_0$, including cancellations. With $W(g)=2 r\exp[(6\tau-D_n(g))N]$ the weighted row bound there holds with $q=16r\exp[(6\tau-\Delta_0)N]$. The entrywise logarithm error is at most $q W(g)/(1-q)$. This is $o(u_g)$ for each nonzero charge using the lower bound in the pair estimate. The [axiom check](scripts/CheckWilsonElectricRates.lean) concerns these algebraic and series steps. The Wilson estimates are separate analytic inputs.

See also [interval bounds for the three limiting actions](WILSON_SYM27_ACTION_BOUNDS.md) and [the counting argument](WILSON_SYM27_CHANGE_COUNTS.md) for a proposed relative-frequency interpretation of all seven rates.

