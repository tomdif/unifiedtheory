# Swapping two Wilson cylinders at intermediate cuts

1 January 2027 · Analytic argument for review · [Three-cylinder test](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) · [Opposite-cut information](WILSON_ANTIPODAL_INFORMATION.md) · [Earlier purity swap](WILSON_SWAP_COUPLING.md)

The three-cylinder upper bound remains open. There is an obstruction to proving it by estimating the **absolute** distinguishability left after revealing unordered intermediate cuts. For the actual weak-coupling $SU(2)$ Wilson law, one can follow the two copies through an entire macroscopic arc with exponentially small probability of any matching error. This works even with gauge-averaged transition kernels, without a spectral gap or pressure hypothesis. The matching can use cuts separated by a slowly diverging number of ticks. A small residual would have to come from cancellation of the recovered signs or from losing information at larger scales.

## 1. An exact signed experiment

Use probability Haar on spatial links, a symmetric strictly positive transfer kernel $K$ for one tick with the spatial action split equally, and $z_j=\operatorname{Tr}K^j$. Keep the spatial side, link measure and bare coefficient fixed. Take $n=PD/2$, $d=2D$ in ticks, where $D$ is the number of ticks per physical unit and $P$ is the even physical period. Put
$$
 A=z_{2n}z_{2n+2d},\qquad B=z_{2n+d}^2,\qquad V=1-B/A .
$$
Thus $V=V(P,1)$ in the three-cylinder test. The joint densities of opposite cuts for lengths $2n$ and $2n+2d$ are $K^n(x,y)^2/z_{2n}$ and $K^{n+d}(x,y)^2/z_{2n+2d}$. Their Hellinger affinity is $\sqrt{B/A}$ by symmetry and composition. Here and below $K^j(x,y)$ denotes the kernel after composing $j$ times.

Run two copies around a circle with two common arcs, each $n$ ticks long. At each junction insert $d$ extra ticks on one copy and the identity on the other. Signs $\sigma,\tau\in\{+1,-1\}$ specify the extended copy at the two junctions. Sum all four unnormalized diagrams with equal coefficients and normalize once. Equal signs each have weight $A$, unequal signs each have weight $B$. Given the signs, the law consists of two independent ordinary rings. In particular
$$
             \mathbb E[\sigma\tau]=\frac{A-B}{A+B}=\frac V{2-V}.        \tag{1}
$$
These identities require no positivity of the eigenvalues.

Subdivide the two common arcs into arbitrary positive integer blocks. At each endpoint of each block reveal the **unordered pair** of complete spatial configurations, including both sides of each junction. Denote this information by $\mathcal U$. For $SU(2)$ one can reveal just the two gauge orbits at each cut. The gauge-averaged Wilson kernel is separately invariant at each endpoint. The unchanged copy at a junction is identified by equality across it, almost surely. Indeed a single spatial plaquette half-trace has a continuous law under Haar, and all coincidences except the imposed identity have probability zero by absolute continuity. Order both ends of a junction with its extended copy first. Elsewhere choose measurable reference orders.

For a block of $b$ ticks with reference pairs $(x,x')$ and $(y,y')$, define
$$
 p=K^b(x,y)K^b(x',y'),\qquad q=K^b(x,y')K^b(x',y),\qquad
 w=\frac{p-q}{p+q}.
$$
Let $r_i$ be the product of $w$ on arc $i$. Then
$$
        \mathbb E[\sigma\tau\mid\mathcal U]
                   =\frac{r_1+r_2}{1+r_1r_2}.                       \tag{2}
$$
In fact the weights for the two label orders on a block form a matrix with diagonal $p$ and off-diagonal $q$. Its eigenvectors are the sum and difference of the two orders. Summing interior orders on one arc gives a constant times $1+\sigma\tau r_i$. At a junction, after the equality is imposed, the extra kernel is the same for either choice of global label. This proves (2) and also verifies that arbitrary interior order choices cancel. Equivalently the calculation can be done on full configurations first, then restricted to gauge orbits since all factors and the identification of the unchanged copy descend to those orbits.

## 2. Quantitative obstruction on the Wilson measure

Use now the four-dimensional periodic isotropic $SU(2)$ action with coefficient $\beta$ multiplying the sum of plaquette half-traces, all sectors, and spatial cube of even tick side $L$, volume $S=L^3$. There are absolute constants $c,c_0,C>0$ for which the following holds for all sufficiently large $\beta$. Define
$$
           b_*=\left\lfloor c_0\frac{\log\beta}{\log\log\beta}\right\rfloor .
$$
Suppose $L\ge C(b_*+1)$. Take two independent ordinary rings of even tick lengths $t_1,t_2\ge b+3$, $1\le b\le b_*$. At the endpoints of one $b$-tick interval in each, form $p,q$ in **true copy order**. Then
$$
       \boxed{\displaystyle
       \mathbb E_{\rm rings}\min(1,q/p)
                     \ \le\ C\exp(-c S/\beta^{9/4}).}              \tag{3}
$$
This includes the likelihood comparison with all internal links and time gauges integrated out. For a fixed upper bound on $b$, the power $9/4$ in (3) can be replaced by $2$ with constants depending on that bound.

In (1) assume $2n\ge b_*+3$ and that all blocks of the subdivision have lengths at most $b_*$. Apply (3) separately given each pair of signs. Since $1-w\le2\min(1,q/p)$ in true order and the endpoint permutation product in reference order is $\sigma\tau$, telescoping gives
$$
   \mathbb E|r_i-\sigma\tau|\le C n e^{-cS/\beta^{9/4}},
   \qquad
   \mathbb E\left|\mathbb E[\sigma\tau\mid\mathcal U]\right|
                 \ge 1-Cn e^{-c S/\beta^{9/4}} .                    \tag{4}
$$
For the second bound use $\mathbb E[\sigma\tau r_i]\le\mathbb E|\mathbb E[\sigma\tau\mid\mathcal U]|$. It even suffices to observe one arc and the two junctions. Choosing the larger weight at each block recovers $\sigma\tau$ except with probability at most $Cn e^{-cS/\beta^{9/4}}$ by a union bound. No independence of successive block errors is used.

In particular for $L=PD=2n$ and $\beta\to\infty$ with $\beta=O(\log L)$ the error tends to zero faster than $\exp(-aP)$ for every fixed $a>0$. A law-preserving resampling given these unordered cuts has probability at most twice the decoder error of changing $\sigma\tau$, by comparing its two draws to the same decoder. This also compares the initial and final signs after any fixed number of such resamplings. It does not bound the probability of ever changing the sign during an indefinitely long run. Estimates through larger blocks or through changes of the observed fields are outside the conclusion.

## 3. Comparing the two wirings

Expose the two exterior paths of lengths $t_i-b$ including endpoints. Keep their time links. Write $H$ for the common nonnegative exterior density, with the half-actions at the endpoints as in the transfer convention. With product Haar on the exposed variables,
$$
 \int Hp=z_{t_1}z_{t_2},\qquad
 \int Hq=z_{t_1+t_2}\le z_{t_1}z_{t_2}.
$$
Indeed the crossed wiring gives a single ordinary ring by concatenating the four paths. The inequality follows from the even powers of the eigenvalues of the real symmetric Hilbert–Schmidt kernel. Thus for **any** decision between straight and crossed using the exposed data,
$$
 \mathbb E_{\rm rings}\min(1,q/p)
     =\frac{\int H\min(p,q)}{z_{t_1}z_{t_2}}
     \le \Pr_{\rm straight}(\text{decide crossed})
        +\Pr_{\rm crossed}(\text{decide straight}).                 \tag{5}
$$
The two probabilities use normalized ordinary Wilson rings in the corresponding wiring. A decision in (5) may use extra variables from $H$ because that factor is identical on both sides. This permits a test using the spatial slice just after $y$ and the intervening time links. The bound on the left still concerns the gauge-averaged kernels of the four endpoints alone.

The main ingredient is a bounded local statistic estimating which input plaquette half-trace arrived at the output $y$. The estimate is on **conditional means**, so fresh noise on $y$ does not have to be smaller than the difference of the two possible inputs at a single face.

## 4. A local calculation through a block

Identify $SU(2)$ with unit quaternions. Index spatial links by $e$ and write $u,v$ for two consecutive spatial fields in temporal gauge. Then their temporal half-traces are $u_e\cdot v_e$. Put
$$
 A_e=1-u_e\cdot v_e,\qquad
 J(u,v)=\exp\!\left(\beta\sum_e u_e\cdot v_e\right),\qquad
 W(v)=\sum_{\text{spatial faces } f}\operatorname{Re}v_f .
$$
For a chosen small set of links take a real polynomial $F(u,v)$ on their real coordinates, of total degree at most $h$, and coefficient sum in absolute value at most $M$. We use the following elementary operation. When integrating the variables $v$ in this set against
$$
                J(u,v)\exp(\beta W(v))J(v,z),                     \tag{6}
$$
one may replace $F(u,v)$ by a polynomial $F^+(v,z)$ with an error in the integral bounded by the integral of
$$
        C M(1+h)^4\max_{e}\big(A_e^{3/2}+\beta^{-1}A_e\big)          \tag{7}
$$
against (6), where the maximum need only cover links used from $u$. An empty maximum is zero. The new degree is at most $h+8$, the coefficient sum at most $CM(1+h)^4$ for $\beta\ge1$. Support grows by at most one layer of neighboring spatial plaquettes. All other links may be held fixed.

To prove this, for each link choose $D_{ei}$ to be Haar-skew differentiation of $v_e$ along $I_i v_e$ for the three standard imaginary quaternion units. Write $t_{ei}=u_e\cdot I_i v_e$. The perpendicular component of $u_e$ is $\sum_i t_{ei} I_i v_e$. Moreover
$$
 \sum_i t_{ei}^2=2A_e-A_e^2,\qquad
 u_e=v_e+\sum_i t_{ei} I_i v_e-\tfrac12\sum_i t_{ei}^2 v_e
                         -\tfrac12 A_e^2 v_e .
$$
Taylor expand $F$ in its first argument at $v$ to second order. Retain the linear and quadratic displayed terms in the first derivative and just the two perpendicular factors in the second derivative. The error is bounded by $CM(1+h)^3\max_e A_e^{3/2}$, since segments between unit vectors stay in the coordinate unit cube, $|u_e-v_e|=\sqrt{2A_e}$ and $A_e\le2$. The resulting coefficients of $1,t_a,t_a t_b$, with $a,b$ indexing link and direction, are polynomials of degree at most $h$ and total absolute coefficient sum at most $CM(1+h)^2$. This count follows monomial by monomial by choosing up to two factors and noting that left multiplication by $I_i$ is a signed permutation.

Use the exact identities
$$
 \frac{D_a J}{\beta}=t_a J,\qquad
 \frac{(D_a D_b+D_bD_a)J}{2\beta^2}
   =\left(t_at_b-\frac{\mathbf1_{a=b}}{\beta}(1-A_{e(a)})\right)J .
$$
The second follows from $I_iI_j+I_jI_i=-2\delta_{ij}$. Represent $t_a t_bJ$ by the symmetrized derivative plus $\mathbf1_{a=b}J/\beta$, at cost bounded by the second term in (7). Move all derivatives off $J(u,v)$ by integration by parts. After dividing by the remaining weight in (6), each derivative $D_a/\beta$ moved to the right acts on a coefficient $f$ as
$$
             -\beta^{-1}D_a f-f D_a\left(W(v)+\sum_e v_e\cdot z_e\right).
$$
Only a bounded number of plaquettes contain a given link, so the second term increases degree by at most four and multiplies the absolute coefficient sum by at most a universal constant. The first term increases that sum by at most a factor of the current degree, without increasing degree. There are at most two such operations. This constructs $F^+$ and proves all the stated bounds.

Now take the $b$-tick path ending at $y$, starting at $x$ or $x'$ according to the wiring. With its time links fixed, transport every earlier layer to the frame of $y$ using those links, leaving $y$ itself unchanged. The spatial actions and the input half-traces are invariant. Haar in the integrated variables is unchanged. In (6) at the last step, $z$ is the next exterior spatial field transported to the frame of $y$ by the **exterior** time links. Hence $z$ is available to the test in (5), even though the time links inside the block are hidden.

Start with the input half-trace at a fixed spatial face $f$ as a polynomial in the first layer. Perform (6)–(7) in succession for each of the $b$ transitions, each time integrating by parts in the arriving field with the neighboring fields fixed. At transition $j$ only the action factors of (6) depend on the arriving layer $j$, with $u,v,z$ corresponding to layers $j-1,j,j+1$. All earlier action factors are held fixed. This gives a function $T_f(y,z)$ of the exposed data, the **same** for both wirings. Its support is within $C(b+1)$ lattice spacings of $f$. Condition on all time links and all spatial links except in such a patch around $f$ on the $b$ arriving layers, enlarged by a fixed margin. Denote this conditioning by $\mathcal H$. With $a_f$ the half-trace on the true input and $A_*(f)$ the largest temporal plaquette deficit in the patch on the $b$ transitions, we have
$$
 \begin{split}
      |T_f|&\le C_b,\\
      |\mathbb E[T_f-a_f\mid\mathcal H]|
        &\le C_b\,\mathbb E[A_*(f)^{3/2}+\beta^{-1}A_*(f)\mid\mathcal H],
        \qquad C_b\le [C(b+1)]^{C(b+1)} .                          \tag{8}
 \end{split}
$$
Indeed the initial degree is four, at step $j$ the degree is at most $4+8j$, and the products and sum of the successive coefficient bounds have the displayed growth. Each integration error is estimated in the original Wilson weight. The construction uses the unmodified conditional density at each step, with the spatial action counted once. It does not divide by a rare event probability.

## 5. Two elementary probability estimates

**Large temporal deficits.** Put $\delta=\beta^{-3/4}$. For any $k$ distinct prescribed plaquettes of an ordinary ring with all sides even and at least four,
$$
       \Pr(A_f>\delta\text{ for all }k\text{ faces})
                         \le \exp(-c k\beta^{1/4})                  \tag{9}
$$
for $\beta$ sufficiently large. Here $A_f=1-\operatorname{Re}U_f$. The estimate is independent of the lengths.

For detail, keep a fixed orientation and a fixed parity of the two transverse coordinates, losing at most a factor $24$ in the number of faces. Use unit four-cells with the chosen plaquette on their transverse corner of the specified parity. Reflections through lattice site planes take this decoration to the prescribed decoration in the reflected cell. Each selected face can be assigned to a distinct incident cell. The ordinary chessboard inequality bounds the probability for $k'$ decorated cells by the probability for every cell decorated raised to $k'/\mathcal V$, where $\mathcal V$ is the four-volume. To verify the inequality, a pair of opposite site planes separates the halves conditionally on their common boundary links. Their weights agree under reflection because a reversed plaquette has the same half-trace. Cauchy–Schwarz bounds the squared probability by the product of the two probabilities after separately reflecting each half to fill the torus. This remains true after dividing each probability by the full-array root raised to its occupied cell count. Among arrays maximizing the resulting ratio choose one with the most equal neighboring occupation pairs. If a neighboring pair disagreed, reflect at its interface. Both reflected arrays would still be maximizers, yet their mean count of equal neighbors would strictly increase. Internal neighbors contribute the same on average and every pair across the reflecting planes now agrees. Thus a constant array maximizes, with ratio one. A zero full-array probability can be handled by first adding a positive constant to each decorated indicator and then decreasing it to zero.

Every plaquette occurs at most four times in the full array, so that event requires total deficit at least $\delta\mathcal V/4$. After removing the constant part of the action, the partition function is at least $\exp(-C\mathcal V\log\beta)$ by restricting each link to a ball of radius $\beta^{-1/2}$ about the identity. The plaquette deficit there is $O(1/\beta)$ and each Haar ball has mass at least $c\beta^{-3/2}$. Hence the full-array root is at most $\exp(-\beta\delta/4+C\log\beta)$. This proves (9). The proof also applies to the single longer ring of the crossed wiring.

**Separating input readings.** Choose $m\ge cS/(b+1)^3$ spatial faces, all of one orientation, at mutual distances large enough compared with $b+1$ that the patches in (8) are disjoint and no plaquette touches two patches. A greedy packing gives this count. Write $u_f=\operatorname{Re}x_f$ and $v_f=\operatorname{Re}x'_f$ on these faces. In the straight experiment,
$$
       \Pr\left(\sum_f |u_f-v_f|<\eta m/\beta\right)
                    \le C e^{-cm}                                  \tag{10}
$$
for an absolute $\eta>0$. To see this, hold fixed every link except one spatial link of $x$ per face. The remaining links are conditionally independent. Each has density proportional to $e^{t a\cdot X}$ on $S^3$ for some unit $a$ and $0\le t\le6\beta$. The half-trace is a unit linear functional of $X$.

For any unit vector $l$ the density of $s=l\cdot X$ is bounded by $C(1+t)$. Indeed the sphere normalizer is at least $ce^t(1+t)^{-3/2}$ by integrating a cap about $a$. Set $r=\sqrt{1-s^2}$, $w=a\cdot l$ and $k=\sqrt{1-w^2}$. The spherical section formula bounds the density by
$$
 C(1+t)^{3/2} r e^{-t(1-sw)}
              \frac{\sinh(trk)}{trk}
     \le C(1+t)^{3/2}\frac{r e^{-t(r-k)^2/2}}{1+trk},
$$
with the quotient interpreted continuously. For $k\ge r/2$ use the denominator and for $k<r/2$ use the exponential. This proves the bound also near $s=\pm1$. The conditional probability of $|u_f-v_f|<2\eta/\beta$ is therefore at most $1/4$ for small enough $\eta$. Conditional independence and the elementary bounded-variable tail inequality give (10).

## 6. The decision and its error

Set
$$
      G_f=\operatorname{sgn}(u_f-v_f)
                       \left(T_f(y,z)-\frac{u_f+v_f}{2}\right),
      \qquad D_f=C_b\big(A_*(f)^{3/2}+\beta^{-1}A_*(f)\big).
$$
Decide straight if $\sum_f|u_f-v_f|\ge\eta m/\beta$ and $\sum_f G_f>0$, crossed otherwise. This decision uses only the common exterior from (5). The error variables $D_f$ may use hidden links and enter only the proof. Use $\epsilon=1$ under the straight law and $\epsilon=-1$ under the crossed law. Condition on all links except the specified spatial patches on the $b$ arriving layers. Then the variables $\epsilon G_f+D_f$ are conditionally independent since no action term joins two patches. Bound (8) still holds with this joint conditioning by the tower property, since $a_f$ is fixed. Thus
$$
   \mathbb E[\epsilon G_f+D_f\mid\mathcal H]\ge |u_f-v_f|/2,
   \qquad |\epsilon G_f+D_f|\le C C_b .
$$
Thus except with probability at most $\exp(-c m/(\beta^2 C_b^2))$,
$$
     \sum_f \epsilon G_f\ge
         \frac12\sum_f |u_f-v_f|-\frac{\eta m}{8\beta}-\sum_f D_f . \tag{11}
$$

Choose $c_0$ small enough that $C_b\le\beta^{1/32}$ throughout the claimed range. On a patch with no deficit above $\delta$, $D_f\le C_b(\beta^{-9/8}+\beta^{-7/4})=o(\beta^{-1})$. On every other patch $D_f\le C C_b$. The probability that at least $j=\lceil m\beta^{-5/4}\rceil$ patches are bad is at most
$$
       \binom mj [C(b+1)^4]^j e^{-c j\beta^{1/4}}
              \le C e^{-c' m/\beta}.
$$
Indeed select one witness among at most $C(b+1)^4$ temporal faces per patch and apply (9). For the last bound use $m/j\le\beta^{5/4}$. Outside this event, $\sum_f D_f\le\eta m/(8\beta)$ for sufficiently large $\beta$. In (11) the desired sign therefore holds whenever the input separation test passes. Failure of the separation test is charged only under the straight law, by (10).

Combining these errors in (5) proves (3), since $(b+1)^3 C_b^2\le C\beta^{1/4}$ for large $\beta$. For bounded $b$ this factor is uniformly bounded. The argument did not require the input readings and output scores to be independent.

## 7. Remaining question

Equation (4) gives $V/(2-V)=\mathbb E r_i+O(n e^{-cS/\beta^{9/4}})$ while $\mathbb E|r_i|$ is close to one. It supplies no estimate making the two signs equally frequent to exponential precision. The distinction from a purity test on opposite cuts is the observable here, which is the **relative label of the two extra intervals**. A bound at physical block length would require new control as $b$ approaches order $D$. The constants of (8) provide no such estimate. In particular the obstruction at short scales neither implies a lower bound on $V$ nor rules out a mass gap.
