# A low-strength bound for reflection-odd readings of the two cuts

31 December 2026 · Proof for review · [Observation and moving cuts](WILSON_RADIAL_OBSERVATION.md) · [Sign comparison](WILSON_INTERIOR_PATCH_PRODUCT.md) · [Diagonal comparison](WILSON_PLAQUETTE_SOURCE_ENTROPY.md)

## 1. Statement

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson cube of even side $L$, $S=L^3$, half-traces $W$, probability Haar and all sectors. Take $L$ sufficiently large and $1\le b\le C_0\log L$. Use this same coefficient on the auxiliary tori below. All logarithms are natural.

Use the two simultaneous observations $O_{i,s}$ of [the moving cuts, §1](WILSON_RADIAL_OBSERVATION.md#1-what-can-be-proved-on-the-original-measure). Each observation is $\sqrt s$ times the array of sums of first and transported second spatial links plus independent standard Gaussian noise. Take two distinct first slices with their steps exchanged by a time reflection. Write $W^+_e,W^-_e$ for the temporal plaquettes of the two steps, with corresponding spatial edge $e$. Consider a real, gauge-invariant reading $|F|\le1$ which changes sign under this reflection. A reading odd about the center of the fixed padded slab has this property for every indicated $i$. It has mean zero.

For $0\le s\le s_0$ with $s_0>0$ an absolute constant, we obtain
$$
 \boxed{\displaystyle
 V_i(s)=\mathbb E|\mathbb E[F\mid O_{i,s}]|^2
 \le C S s^4+
   \frac{C s^2}{b^2}\left[L^2+L\left(1+\frac{S s^2}{b^2}\right)\right].} \tag{1}
$$
In particular $V_i(s)=o(1)$ uniformly for $s=o(b/L)$, since with $s=\delta b/L$ the right side is at most $C(\delta^2+\delta^4+\delta^4 b^4/L)$. By the Gaussian derivative identity this controls the integrated response from zero up to that strength. The high-strength result of the moving-cut argument still applies. The interval between these estimates remains open. For general readings the reflection-odd part alone has (1). In particular [the two reflected laws in §7](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time) may use $s_-=o(b/L)$, since $f_{jk}|f_{jk}|$ is again unit bounded, gauge invariant and odd. The bound is uniform in both $j$ and $i$ whenever the specified steps exist.

The proof uses finite transfer identities on ordinary and diagonal strips, the finite transverse inequalities and the simultaneous face bound, as specified below. It needs no hypothesis on a limiting pressure, scalar susceptibility, spatial mixing or spectral gap. In particular the bound on the logarithm of a trace in §2 grows with the area. Constants can depend on $C_0$.

## 2. A trace bound on comparable spatial boxes

Let the three spatial periods be comparable to $L$, and $T$ the ordinary transfer with largest eigenvalue $\rho$. Write $z(t)=\operatorname{Tr}(T/\rho)^t$. We will use
$$
                   \log z(t)\le C L^3,\qquad t\ge4.                \tag{2}
$$
It suffices to use time period four. On this torus the joint law $q$ of the spatial cuts $X_0,X_2$ has pointwise square root kernel $T^2/\sqrt{\operatorname{Tr}T^4}$ in product Haar coordinates, by gluing the two arcs. Its operator norm is $z(4)^{-1/2}$. Test it against the two unit vectors given by the square roots of the marginal densities. The result is the affinity with the product law, at least $\exp[-I(X_0;X_2)/2]$ by Jensen under $q$. Thus $\log z(4)\le I(X_0;X_2)$. This is the operator norm version of the [complete-cut formula](WILSON_AVERAGE_CUT.md#1-what-to-measure).

The conditional law of $X_2$ given $X_0$ depends only on the vertex gauge orbit $A$ of $X_0$. Hence $I(X_0;X_2)=I(A;X_2)$. Observe the two steps from $X_0$ to $X_1,X_3$ at strength $b$, both in the frame of $X_0$. The [Gaussian factorization](WILSON_RADIAL_OBSERVATION.md#2-why-averaging-gives-the-far-endpoint) applies also with the same first slice. At fixed outputs the two crossing weights times their likelihoods factor, with both temporal gauge integrations on the other side. The spatial weights on $X_0$ stay on its side. Thus $X_0$ and $X_2$ are independent given this output $O$, so $I(A;X_2)\le I(A;O)$.

We bound the latter by fixing a frame of $X_0$. Recursively bisect the three half-open coordinate intervals as evenly as possible, keeping singletons, starting with the whole cut. A cell has the lower corner as root. At each descent connect the parent root to the child root by a coordinate-ordered path in the parent. Let $T_v$ be the $X_0$ product along these paths from the global root to $v$. Replace each link from $v$ to $v'$ in both arrays of sums $Z$ by $T_v Z_e T_{v'}^{-1}$, giving $Z^T$. Conditional on $A,Z^T$, the nonroot $T_v$ are independent Haar. Indeed vertex gauges fixed at the root act by independent right translations on them and preserve both conditioning variables. Consequently a receiver of $O^T=\sqrt b Z^T+G$ can simulate the joint law of $A,O$ by independent Haar changes of frame, using isotropy of $G$. By data processing,
$$
           I(A;O)\le I(\mathcal U;O^T),
$$
where $\mathcal U$ is the original four-time-slice field.

Take a nonwrapping edge whose endpoints first share a cell, going up the hierarchy, of maximum side $r$. The two frame paths agree up to the root of this cell. Their remaining lengths are $O(r)$ by geometric subdivision. The path to the first endpoint followed by the edge and the path to the second endpoint have the same lifted displacement. Sorting each into coordinate order uses $O(r^2)$ elementary plaquette interchanges. Each interchange costs in squared chord expectation at most $C/b$ by [the face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound), since a unit quaternion of real part $W$ has squared distance $2(1-W)$ from the identity. The $L^2$ triangle inequality gives $\mathbb E|X_{0,e}^T-1|^2\le Cr^4/b$. Each transported endpoint link differs from $X_{0,e}$ by squared chord $2(1-W_e)$ before or after framing, whence
$$
                   b\,\mathbb E|Z_e^T-2|^2\le C r^4
$$
on each side. Here $2$ denotes twice the identity quaternion. At scales $2^h\le r<2^{h+1}$ at most $CL^3/2^h$ edges cross the child boundaries of these cells. This follows by counting the splitting planes of the cells at a given depth, with at most a bounded number of depths per dyadic scale. The $O(L^2)$ wrapping edges have the direct bound $Cb$ instead.

Conditional on $\mathcal U$ the noises are independent. By entropy subadditivity and Gaussian maximal entropy, a quaternion slot with second moment of the signal about a fixed center at most $x$ contributes at most $2\log(1+x/4)$ to the upper bound on mutual information. Summing gives
$$
     I(\mathcal U;O^T)
        \le C L^3\sum_{h\ge0}(1+h)2^{-h}+C L^2\log(2+b)
        \le C L^3.
$$
This proves (2) by monotonicity in $t$. The estimate uses only this short auxiliary torus.

## 3. Orientation differences with arbitrary coefficients

For distinct axes $0,j,k$ put $D(x)=W_{0j}(x)-W_{kj}(x)$, with faces based at $x$ and positive axes. We need a bound on this particular difference over the **whole four-volume**,
$$
 \boxed{\displaystyle
 \log\mathbb E\exp\sum_x d_xD(x)
       \le C L^3+C b^{-2}\sum_x d_x^2,\qquad \max_x|d_x|\le c b .}  \tag{3}
$$
The contrast cancels the scalar plaquette component. It is important to justify arbitrary coefficients on the contrast, since separating the orientations at the outset would reintroduce the scalar component.

First let $m=L$ be divisible by $64$. Use the [diagonal wall and closing shift identities](WILSON_SOURCE_LIMIT.md#3-the-swap-odd-case-with-the-actual-closing-shift) and the [two changes of clock](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#2-comparing-uniform-orientations). Here is the finite diagonal strip identity needed below. Use height $x_0+x_k$, with the transverse links on a wall of fixed height. A $0k$ face across the wall compares two paths $p,q$ of length two joining the same pair of wall vertices, each path in one of the adjacent strips. Factoring the raw weight gives
$$
 e^{b p\cdot q}=\int e^{\sqrt b\,z\cdot p-b/2}
                       e^{\sqrt b\,z\cdot q-b/2}\,d\gamma_4(z)
$$
with standard Gaussian $\gamma_4$. Keep this Gaussian on the wall and the two factors on their respective sides. The remaining faces can be assigned to a strip or split equally on a wall. Reflection exchanges the paths with the same oriented endpoints and fixes the Gaussian variable. Thus a reflected marked strip with marks strictly inside has adjoint kernel. The kernels are Hilbert–Schmidt at finite volume by bounded marks and at most exponential-linear growth in the Gaussian variables. Identifying even-height walls by translations in $e_0+e_k$ and closing by the actual translation along $e_0-e_k$ gives the cyclic trace with a unitary shift. The factorization includes all constants of the raw weight.

The following steps keep the original face anchors and allow varying coefficients.

* Set $B=8$. Separate the $B^4$ cosets of the axial $B$ grid by scalar Hölder. On one such grid place rows of width $B$ centered at the grid points in one direction. Mark supports lie strictly inside. For the $p=m/B$ row operators $R_a$ the unnormalized trace is bounded by $\prod_a\|R_a\|_{\mathcal S_p}$. Since $p$ is even, the $p$-th power of each norm is the integral repeating that row and its reflection alternately. The ordinary partition of the cube stays the same. Repeat this argument in all four axes. In the resulting average of log moments a single chosen grid site supplies the coefficient at every grid point, multiplied by $B^4$. The coefficient is chosen uniformly over the sites by the successive $1/p$ factors. Reflections can change the two face anchors, but the signs of the half-traces stay fixed. Each coordinate has a consistent reversal or no reversal on each parity subgrid.
* Separate the $2^4$ parity subgrids by Hölder. On each, up to translation and a global coordinate reflection, the uniform mark is
  $$
                 G(x)=W_{0j}(x)-W_{kj}(x-e_k)
  $$
  on the axial grid of spacing $a=2B$. Indeed the two directed squares at a site have common signed direction $j$, and their other directions can be set to $e_0$ and $-e_k$ respectively by global reflections. Further separate the two cosets of the grid generated by $a(e_0+e_k),a(e_0-e_k),a e_j,a e_\ell$ where $\ell$ is the remaining axis. Write $s'$ for the resulting uniform strength, a fixed multiple of the chosen $d_x$.
* Write $x_0=u+v,\ x_k=u-v$. Across $u$ rows of width $a$ with centers on this grid, reflection reverses and interchanges the two axes, taking $G$ to $-G$ at the reflected center. The clock has $m/(2a)$ rows, even, and a closing shift of $m/2$ in $v$ of period $m$. Trace Hölder with this unitary gives the unshifted product of a row and its adjoint repeated alternately. Thus the marked torus has periods $(m/2)(e_0+e_k),m(e_0-e_k),m e_j,m e_\ell$, with signs $(-1)^{u/a}$. This is the unnormalized comparison, with no assertion that the shift has trivial action.
* Apply Cauchy–Schwarz to separate the two faces of $G$ with strengths doubled. For $W_{0j}$ take $x_0$ as clock. The periods in the plane can be written $(m/2,m/2),(0,2m)$. At a row center $x_0=ha$, the $x_k$ centers are $(h+2q)a$ modulo $2m$ with signs $(-1)^{h+q}$. Use trace Hölder across the $m/(2a)$ rows, again including the closing unitary. Each resulting rectangle has sides $m/2,2m,m,m$. The adjoint may shift the temporal base of the face from the row center by one tick. This shift is the same for every $q$ in that row, so the signs still alternate along $x_k$, transverse to $W_{0j}$. For $W_{kj}(x-e_k)$ take $x_k$ as clock, which places the alternation in $x_0$. The same conclusion holds for the negative starting direction.
* Pair opposite signs within each such row and telescope the $2a$ transverse steps. The coefficients in the resulting first differences are bounded by $C|s'|$ and their square sum by $C m^4(s')^2$, since $a$ is fixed. The [small transverse bound (1)](WILSON_SMALL_PLAQUETTE_SOURCES.md#1-a-finite-bound-from-a-different-extension-of-a-loop) costs $C m^4(s')^2/b^2$ in log moment on each ordinary rectangle, provided $c$ in (3) is small enough.

The remaining log partition ratio is at most $C m^3$. In fact lengthening the second axis from $m$ to $2m$ decreases pressure per site by the positive transfer power-norm comparison. Thus the log ratio is at most $2\log Z(m/2,m,m,m)-\log Z(m,m,m,m)\le 2\log z(m/2)$, bounded by (2). All weights in the successive log averages sum to one. Averaging the individual $C m^4 d_x^2/b^2$ costs, including the initial coset choice, gives $C\sum_x d_x^2/b^2$.

For arbitrary sufficiently large $L$ increase each period to $m=64\lceil L/64\rceil$. First group the marks into a bounded number of boxes by partitioning each circle into short intervals, and apply Hölder. The union of the two face supports in a box fits in a strip of width $l\le L/2$ in each axis. Use the [strip inequality (12)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) in each axis with the other periods fixed at their current lengths. For a nonnegative mark $U$ in that strip it gives
$$
           \mathbb E_L U\le
            \frac{\sqrt{z(m)z(2L-m)}}{z(L)}(\mathbb E_m U^2)^{1/2}.
$$
Here $2l\le m$ and $2L-m\ge4$. The logarithmic charge is $O(L^3)$ at each of the four steps by (2). Only fixed factors multiply the coefficients, so decreasing $c$ proves (3) for the actual cube.

## 4. Translating a message through the same field

Let $M$ be any standard Borel random message about the original Wilson field $\mathcal U$ with $I=I(\mathcal U;M)<\infty$. Extra randomization in the message is allowed. For any two times $t,t'$ and spatial direction $j$ we claim
$$
 \boxed{\displaystyle
 \mathbb E\sum_{\mathbf x}
  |\mathbb E[W_{0j}(t,\mathbf x)-W_{0j}(t',\mathbf x)\mid M]|^2
        \le \frac{C}{b^2}\left(L^2+L I\right).}                   \tag{4}
$$
Take $k,\ell$ to be the other two spatial axes. We first prove, on a single layer at $t$,
$$
 \mathbb E\sum_{\mathbf x}|\mathbb E[D(t,\mathbf x)\mid M]|^2
        \le \frac{C}{b^2}\left(L^2+L I\right).                     \tag{5}
$$

For an integer $h=\lceil A\log L\rceil$ let $P$ average the $h$ successive translates starting at zero along $\ell$. The constant $A$ will be sufficiently large. For each $a$ on the time circle generate a message $M_a$ by applying the channel of $M$ to the time translate of $\mathcal U$ that puts time $t+a$ in position $t$. Do this independently conditional on the **same** field. By stationarity and the chain rule the joint message $J$ has
$$
             I(\mathcal U;J)\le\sum_a I(\mathcal U;M_a)=L I .
$$
For example the bound follows by using the product of the individual marginals as reference for the conditional product law. Let $u=\mathbb E[D\mid J]$ on the full four-volume, and $Q$ the conditional field law. For $v=P u$ choose the coefficients in (3) separately at each posterior,
$$
       d=\epsilon b^2 P^*\big(v\,\mathbf1_{\{|v|\le K/b\}}\big),
$$
where $K$ is a fixed large constant. Since $P^*$ is also an average, these coefficients satisfy (3) for $\epsilon$ small, and $P^*$ contracts the Euclidean norm. The variational entropy inequality gives
$$
 \epsilon b^2\sum_{|v_x|\le K/b} v_x^2
 \le D_{\rm KL}(Q\Vert\mu)+C L^3+
            C\epsilon^2 b^2\sum_{|v_x|\le K/b}v_x^2 .
$$
Absorb the last term and average.

For the omitted sites use $|D|\le (1-W_{0j})+(1-W_{kj})$. The $2h$ faces from the line average are distinct. By the [simultaneous face bound (1)](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at $u_f=1/4$ and conditional Jensen,
$$
         \mathbb E e^{b h |v_x|/4}\le 2^{3h/2}.
$$
Choose $K$ and then $A$ so that $\Pr(|v_x|>K/b)\le L^{-12}$. Since $|v_x|\le 2$, this yields
$$
         \mathbb E\|P u\|_2^2\le C b^{-2}(L^3+L I)+4L^{-8}.
$$
For each $a$, the projection onto $M_a$ of $P D$ at $t+a$ has the same squared mean norm as that onto $M$ at $t$. The projection onto $J$ dominates each one on its own layer. Summing over the $L$ different layers and dividing by $L$ bounds the left side of (5) with $D$ replaced by $P D$ by $C b^{-2}(L^2+I)$.

For the missing part use the [unrestricted transverse entropy estimate (2)](WILSON_TRANSVERSE_FACE_BOUND.md#1-finite-result) on the posterior given $M$ alone. Both orientations are transverse to $\ell$. The sum over the cube of squared first differences of the posterior means of each orientation is at most $C D_{\rm KL}(\mathcal L(\mathcal U\mid M)\Vert\mu)/b$. Telescoping and the triangle inequality give
$$
       \mathbb E\|\mathbb E[(1-P)D\mid M]\|_2^2\le C h^2 I/b .
$$
This also holds restricted to one layer. Since $b h^2\le C L$, it proves (5).

Finally write $W_{0j}=D+W_{kj}$. The difference of $W_{kj}$ at $t,t'$ telescopes along the time direction, transverse to $kj$. For arbitrary real $d_{\mathbf x}$ of maximum modulus at most $cb$ the [small transverse inequality](WILSON_SMALL_PLAQUETTE_SOURCES.md#1-a-finite-bound-from-a-different-extension-of-a-loop) gives
$$
 \log\mathbb E\exp\sum_{\mathbf x}d_{\mathbf x}
       [W_{kj}(t,\mathbf x)-W_{kj}(t',\mathbf x)]
     \le C L b^{-2}\sum_{\mathbf x}d_{\mathbf x}^2.
$$
Indeed the coefficients occupy a single directed arc of length at most $L$. In the entropy inequality choose $d$ equal to $\epsilon b^2/L$ times the corresponding conditional mean difference. Its absolute value is at most $2\epsilon b^2/L\le cb$. Absorption and averaging cost $C L I/b^2$ in squared norm. Combine with (5) at the two times to obtain (4).

For the prediction argument let $R$ be an arbitrary record and append a single sign $\sigma$ of conditional mean $F$ given the field, using fresh randomness. Put $M=(R,\sigma)$. Then $I(\mathcal U;M)\le I(\mathcal U;R)+\log 2$. For a difference $\Delta W_e=W^+_e-W^-_e$,
$$
 \operatorname{Cov}(F,\Delta W_e\mid R)
   =\mathbb E[(\sigma-\mathbb E[\sigma\mid R])
                      \mathbb E[\Delta W_e\mid R,\sigma]\mid R].
$$
By conditional Cauchy–Schwarz the square is bounded by the conditional second moment of the inner prediction. The reversed temporal step uses the same plaquette half-trace at the lower time, so (4) applies. Summing the three orientations gives
$$
 \mathbb E\sum_e|\operatorname{Cov}(F,\Delta W_e\mid R)|^2
       \le \frac C{b^2}\left[L^2+L(1+I(\mathcal U;R))\right].       \tag{6}
$$
No symmetry of the posterior given $R$ is assumed.

## 5. Revealing the symmetric information first

Use the [bounded input comparison and the Haar tree computation](WILSON_INTERIOR_PATCH_PRODUCT.md#3-small-observations-become-signs-on-temporal-plaquettes-plus-an-error) simultaneously on both planes. The first-slice vertex gauges are independent under fresh gauge transformations since the slices are distinct. The spatial graphs have no cycles of length less than four. The random label design is independent of the field and has activation probability at most $Cs$ per edge, with independent labels. The probability of some label of degree at least four or some active cycle is $O(Ss^4)$. For the first bound sum the label series, and for the second count connected four-edge subsets, of which there are $O(S)$ at fixed degree. Every active cycle contains such a subset. On this exceptional design grant the field, at squared prediction cost at most its probability.

On all other designs the Haar computation leaves only independent diagonal degree-two signs with conditional means $(1+W^\pm_e)/32$ and fair noise. The diagonal degree-two mask on all designs consists of independent indicators of probability $p_2=2(256s)^2$. Conditional on this mask the remaining label information is independent of the field and of signs sampled with these means. Thus it suffices to bound the squared prediction from the mask and its signs on all designs, adding the exceptional probability. This treatment does not condition the product mask on absence of cycles.

For each original slot, dominate this experiment by a rate-one Poisson process through time $\lambda=-\log(1-p_2)\le Cs^2$, taking the first sign when present. At each event toss a fair independent coin and reveal which of the following signs was sampled. Write $\tau=+1$ for the first plane and $-1$ for the second. The two choices of conditional mean are
$$
                 m_c=\frac{2+W^+_e+W^-_e}{32},
        \qquad   m_d=\frac{\tau(W^+_e-W^-_e)}{32}.
$$
Their average is the required mean on that slot. Independent thinning gives independent event locations for the two lists, and signs at all events are conditionally independent given the field and locations.

Reveal the complete common list first. Its likelihood is invariant under the time reflection even with the design fixed. Since $F$ is odd, its conditional prediction here is exactly zero. Then reveal the difference list up to time $u\in[0,\lambda]$, writing $R_u$ for the entire history including the common list. Uniformly in $u$,
$$
                 I(\mathcal U;R_u)\le C S\lambda/b^2.
$$
Indeed take the independent sign references of means $4/32$ and zero respectively, keeping the actual design law. The KL divergence per trial is bounded by a constant times $(1-W^+_e)^2+(1-W^-_e)^2$ since the means stay in a fixed interior interval. Its prior expectation is $O(b^{-2})$ by the face bound. Sum over the independent trials conditional on the field and locations, then average.

Given the history, a fresh sign of mean $m_d$ adds exactly
$$
           \frac{\operatorname{Cov}(F,m_d\mid R_u)^2}
                {1-\mathbb E[m_d\mid R_u]^2}
$$
in conditional squared prediction. This is orthogonal projection onto the centered sign. Each matched edge has combined rate one over its two slots in the difference list. Integrate the expected gains, using (6) and the entropy estimate above. The integral formula follows also by differentiating the Poisson mixture of the bounded squared predictions after a fixed number of independent uniform event choices. The resulting bound is
$$
            \frac{C\lambda}{b^2}
               \left[L^2+L\left(1+S\lambda/b^2\right)\right].
$$
With the exceptional designs this proves (1). The only use of oddness is to eliminate the prediction from the entire common list, before any difference signs are revealed.
