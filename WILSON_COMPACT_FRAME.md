# Which finite Wilson estimates survive a change of compact gauge group?

31 December 2026 (New York) · Proof for review · [Trace implication](WILSON_COUPLED_CORNERS.md) · [Moving cuts](WILSON_RADIAL_OBSERVATION.md) · [Gaussian change of variables](WILSON_RADIAL_FRAME.md)

## 1. Scope and normalization

Let $G$ be a compact Lie group of positive dimension $d$, with a fixed faithful finite-dimensional unitary realization $G\subset U(m)$. Such a realization exists by the [Peter–Weyl theorem and its linearity consequence](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=295), followed by averaging an inner product. Work in complex matrices viewed as a real Euclidean space of dimension $p=2m^2$ with inner product $\operatorname{Re}\operatorname{Tr}(x^*y)/m$. A link has norm one. Write $W_f=\operatorname{Re}\operatorname{Tr}(U_f)/m$ and use positive Boltzmann factor $\exp(b\sum_f W_f)$ with probability Haar. Constants may depend on the fixed group and representation.

The following are **finite lattice** results.

1. All eight numerical trace implications and the cube pressure conversion of [the corner argument](WILSON_COUPLED_CORNERS.md#1-result) hold unchanged with this action, for every $b>0$.
2. The Markov and Gaussian factorization, scalar contraction and time-difference reductions of [the moving-cut argument](WILSON_RADIAL_OBSERVATION.md) hold in these coordinates. In place of its low-strength estimate one may use $V_i(s)\le C S s^2$ on the even cube. We do not assume the sharper $SU(2)$ estimates here.
3. With $l=1$ or $2$ observed temporal steps, the effective dimension in [the high-strength estimate](WILSON_RADIAL_FRAME.md) is $2ldS$ to leading order. In particular the two-cut estimate holds with every $c<1/\sqrt d$. Section 5 states a consequence for the ordinary one-step periodic experiment.

No continuum construction, approximation of continuum fields, nontriviality, phase selection or uniform dynamical contraction for these groups is asserted.

## 2. Transfer and a simultaneous tail bound

In a common frame the single-link kinetic kernel is $e^{b\langle x,y\rangle}$. Its power series consists of Gram kernels of tensor powers with nonnegative weights. Thus the full product has a feature map of bounded squared norm on the compact cut, and is positive trace class by the Hilbert–Schmidt feature factorization. Gauge compression and identical spatial half weights preserve this property. The averaged continuous kernel is strictly positive. Its top eigenvalue is simple, with a strictly positive eigenfunction, by the positivity improving property. Indeed a real maximizing eigenfunction cannot change sign on two sets of positive measure, by comparing with its absolute value. Applying the kernel gives strict positivity and orthogonality excludes a second independent maximizer.

The spatial translations, individual coordinate reflections, clock permutations and identical periods give precisely the symmetries used for the multiplicities and changes of generators in [the corner proof, §2](WILSON_COUPLED_CORNERS.md#2-changing-one-side). Reflection reverses affected bonds and sends a plaquette word to a conjugate of it or its inverse, preserving $W_f$. Perron pressure comparison and the interpolation of log partition functions use only the positive transfer in each clock. No other information about the link distribution enters that proof. This establishes item 1.

Here is a replacement for the $SU(2)$ simultaneous face bound. Let $X_f=b(1-W_f)$. For $b\ge1$ and any set $F$ of distinct plaquettes on a four-torus with side lengths at least four,
$$
       \log\mathbb E\exp\!\left(\tfrac1{12}\sum_{f\in F}X_f\right)
                     \le C|F|\log(2+b).                             \tag{1}
$$
For one orientation use coefficient $1/2$ and place arbitrary marks $0$ or $X_f/2$ on its slots. Repeat the [row comparison](WILSON_PLAQUETTE_SOURCE_ENTROPY.md) in each direction. If the clock is in the marked face the kinetic coefficient there becomes $b$ or $b/2$, both positive. If the face is spatial the marked rows can be written as $T^{1/2} D_j T^{1/2}$, with $D_j$ the positive multiplier on the slice. These positive rows allow trace Hölder in the clock to replace the log partition by the average upper bound from repeating each row through that clock.

After four repetitions the bound is the marked fraction of that orientation times the log moment for marking it everywhere. If the volume is $V$, this last moment is at most the reciprocal of the partition with density $\exp(-\sum X_f)$ relative to product Haar. The numerator after marking is at most one. The denominator is at least $\exp[-CV\log(2+b)]$ by restricting each link to a ball of radius $b^{-1/2}$ about identity. Indeed the Haar mass per link is at least $c b^{-d/2}$ by smooth coordinates there and every $X_f=b|I-U_f|^2/2$ is bounded by a fixed constant on this event. There are $V$ slots of this orientation. Finally combine the six orientations by Hölder to prove (1). In particular the exception estimate [§4, (7)](WILSON_RADIAL_FRAME.md#4-how-many-directions-remain) holds with the same order of exponential error. The additional $O(\log b)$ per flagged face is dominated by $b^{1/3}/12$.

## 3. Gaussian observations and the weak end

The Gaussian likelihood at strength $b$ cancels the two-cut factor on each observed step because $|x+y|^2=2+2\langle x,y\rangle$. Haar invariance moves the temporal frame change to the far side. The proof of the moving-cut Markov inequality and the Gaussian derivative identities is therefore unchanged. All that is needed for the scalar predictions, affinity and sign arguments is this Markov structure, ordinary reflection symmetry and the two endpoint estimates. Spectral exclusions for bounded local readings use the positive transfer and the time-difference multiplier. Any implication for physical fields needs the relevant continuum hypotheses in the new theory separately.

For the weak end take distinct first slices on the even periodic cube. Let $P=\int_G x\,dx$, the orthogonal projection onto invariant vectors. In every slot subtract the known output shift $2\sqrt s\,P$ and write $z=x+y-2P$ for the centered signal. Then $Pz=zP=0$. Randomize the vertex frames on those slices by fresh independent Haar gauges. For a gauge-invariant reading the joint law with the output is unchanged. Conditional on the entire original field the squared density integral against standard Gaussian measure equals
$$
   \mathbb E_u\exp\!\left(s\sum_{e=vw}\langle z_e,u_v z_e u_w^{-1}\rangle\right)
$$
by two independent gauge draws, Gaussian integration and reduction to their relative gauges.

Orient edges from even to odd by using adjoints as needed. Condition on the odd gauges. Each even vertex contributes an independent centered bounded summand, by $Pz=0$, bounded degree and the bounded signal. The log moment is at most $C S s^2$ by the bounded-variable exponential inequality. As in the [weak end of the two-cut proof](WILSON_RADIAL_OBSERVATION.md#3-a-direct-low-strength-estimate), Jensen, relative entropy and Pinsker give $V_i(s)\le C S s^2$, so any $s_-=o(S^{-1/2})$ suffices. This proof also holds for a gauge-invariant Hilbert feature of norm at most one by the total variation bound on the norm of the change of a mean.

## 4. Removing all directions normal to the group

Let $t=\sqrt b$, let the observed centers be $m_e=t(x_e+y_e)$ and take a nearest point $\bar m_e$ on the rescaled embedded group $2tG$ for each. Use a measurable minimizer, for instance via successive tie breaking by real coordinates on the compact set of minimizers. There is a constant with
$$
    |m_e-\bar m_e|\le C t |x_e-y_e|^2 = 2C t(1-W_e).               \tag{2}
$$
For nearby links write $y_e=x_e\exp A$ with $A$ in a small Lie algebra chart. The candidate $2t x_e\exp(A/2)$ has this error by Taylor expansion and the bounded inverse derivative in the chart. For separated links use the diameter bound. Thus on the good field event of [the frame estimate](WILSON_RADIAL_FRAME.md#4-how-many-directions-remain) the sum of squared deficits is $O(S b^{-1/3})$ by (1).

In Euclidean matrix space take a smooth map $A_1$ equal to $y-\pi(y)$ near $2G$, with $\pi$ nearest-point projection, cut off to zero outside a fixed neighborhood. Such a map exists since the map from a base point and a small normal vector to their sum is locally invertible at the zero section. Compactness gives a common radius and injectivity there, since conflicting pairs with radii going to zero would share a limit and violate the local assertion. At any point of $2G$, $A_1=0$ and $DA_1$ is orthogonal projection onto the normal space. Use $A_t(y)=t A_1(y/t)$ in (3) of the frame proof.

Use the same blocks with pinned boundaries on each observed slice. Build the infinitesimal orbit map at $\bar m$, using $\mathfrak g$ at each free vertex. For a block of $a$ links and $q$ free vertices the image lies in the slotwise tangents and has rank $dq$. Indeed along an edge $e=vw$ the norm of $u_v\bar m_e-\bar m_e u_w$ is at least $2t\,\big||u_v|-|u_w|\big|$, by unitarity. Paths to pinned sites bound the pseudoinverse norm by $C_r/t$. The vertex exponentials act orthogonally on output matrices. Build the cutoff rotation using this pseudoinverse. All blocks may use it.

The proof of (5)–(6) in the frame calculation now uses $N^2=\sum_e |m_e-\bar m_e|^2$ on a block. In the Taylor expansion of the rotation, applying $(U-I)/\epsilon$ to $m-\bar m$ adds at most $C_r(1+|G_{\rm noise}|)N/t$ in value and derivative on the cutoff ball. This is within the displayed errors there. The count in place of $3a-3q$ is
$$
             pa-(p-d)a-dq=d(a-q).
$$
Over $l$ observations of different first slices this sums to $(2ld+O(1/r))S$. All integration by parts and likelihood expansions in [§5 of that proof](WILSON_RADIAL_FRAME.md#5-likelihood-moments-and-the-risk) are Euclidean at fixed block dimension, so they apply unchanged.

Thus assume $b\asymp\log k$, $S\asymp k^3$ and that the full-strength risk of a unit bounded invariant predictor of an invariant unit bounded feature is $O(1/k)$, possibly averaged over a random choice of step. All observed faces must be distinct. For
$$
      s_+=b(1-c\sqrt{\log k/S}),\qquad 0<c<\sqrt{2/(ld)}
$$
the risk at $s_+$ is at most
$$
                   k^{-(1-\sqrt{ld/2}\,c)^2+o(1)} .                \tag{3}
$$
Use the same averaging convention. Indeed the coefficient of $(p'-1)c^2\log k$ for the likelihood $L^{p'}$ norm is $ld/2+O(1/r)+o_r(1)$. Take $p'=(\sqrt{ld/2}\,c)^{-1}$. The change of variables only uses invariance of the full-strength predictor, and its squared loss is bounded by four.

## 5. A numerical target for one ordinary periodic step

Use [the ordinary observation](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures) at time period $N$, spatial periods $2N$, $4\mid N$, $S=(2N)^3$, $b\asymp\log N$, all sectors and the fixed representation above. With $Q$ in Perron units let $z(v)=\operatorname{Tr}Q^v$, $w(x)^2=Q^N(x,x)/z(N)$, and let $\Psi(x)$ be the feature
$$
   \Psi(x)(y)=Q^{N/2}(x,y)/(\sqrt{z(N)}\,w(x)w(y))
           \quad\text{in }L^2(w(y)^2dy).
$$
It is gauge invariant and has norm one. For the sum $Z$ of the two adjacent spatial cuts in the temporal frame put $O_s=\sqrt s Z+G_{\rm noise}$ with independent standard Gaussian coordinates, and
$$
          r(s)=\mathbb E\|\operatorname{Cov}(\Psi(X),Z\mid O_s)\|_{\rm HS}^2 .
$$
Here the prior is always the original periodic field.

Assume $z(N/4)=O(1)$. The proof of [the full-strength recovery bound](WILSON_POSTERIOR_RESPONSE.md#4-recovering-the-bounded-feature-under-the-ordinary-law) uses only the transfer, common-frame Gaussian factorization, conditional independent copies under the auxiliary product of end weights, and the diagonal Cauchy–Schwarz comparison of the return arc. These hold in the above matrix realization. In particular, the relative entropy bound is $\log(z(N-1)/z(N))=O(1/N)$ and the auxiliary loss integral is $\langle w,Qw\rangle-z(N+1)/z(N)=O(1/N)$. The entropy inequality there gives ordinary full-strength risk $O(1/N)$. The posterior mean has an invariant version by the Gaussian density formula.

Apply (3) with $l=1$, $k=N$. For $0<c<\sqrt{2/d}$ and $s_-=o(S^{-1/2})$, or any other proved endpoint with vanishing initial prediction variance, the Gaussian derivative identity gives
$$
     \int_{s_-}^{s_+} r(s)\,ds
       =1-\frac{\langle w,Q^N w\rangle}{z(N)}-o(1)
       \ge 1-\frac1{z(N)}-o(1) .                                   \tag{4}
$$

A sufficient target is therefore
$$
                \limsup\int_{s_-}^{s_+} r(s)\,ds\le .125224 .        \tag{5}
$$
Indeed $.14315-1.14315\cdot.125224=.0000001844>0$, so (4) yields $z(N)-1\le .14315$ eventually. The [first trace row](WILSON_COUPLED_CORNERS.md#1-result) then gives $\gamma(c_{\rm spatial})\ge .017/N$ for every spatial triple with sides at least $2N$ at that coefficient. For $SU(2)$ one may take $c=.8$ in (4). Under the additional [two-replica assumptions](WILSON_COLLECTIVE_PRESSURE.md#1-a-replacement-for-the-temporal-pair-pressure-input) on the specified shapes and divisibilities one may then use $s_-=N^{-.709}$. The bound (5) has **not** been proved even in that case.

In physical units, if the tick length is $1/D$ and $N/D\le R_0<\infty$, the finite gap bound becomes $D\gamma\ge .017/R_0$. Taking $N/D\to\infty$ could lose this lower bound. Even with bounded $N/D$, a proof in the physical theory requires control of the selected family of fields, copy and limit operations, and reconstruction. See the [conditional continuum passage](WILSON_CONTINUUM_AUDIT.md#2-inputs-on-one-extraction) in the original project setting.

## 6. A weaker trace input for the upper interval

The recovery argument above can be localized to the slope of the log trace at the chosen time. Put
$$
        h_N=\log z(N-1)-\log z(N)\ge0.
$$
In the ordinary experiment the entropy term in (7) of [the recovery argument](WILSON_POSTERIOR_RESPONSE.md#4-recovering-the-bounded-feature-under-the-ordinary-law) is at most $h_N$. The auxiliary loss integral is at most $1-z(N+1)/z(N)\le1-e^{-h_N}\le h_N$ by log convexity. Thus the ordinary risk at $b$ is at most $[1+(e^4-1)/4]h_N$. This proof does not need a bound on $z(N/4)$.

For example, if $h_N\le N^{-\alpha+o(1)}$ for some fixed $\alpha>0$, use $0<c<\sqrt{2\alpha/d}$ in §5. In the one-step change of variables the exponent for the new risk is at most
$$
   -\alpha(1-1/p')+(p'-1)c^2 d/2+o(1)
         =-(\sqrt\alpha-c\sqrt{d/2})^2+o(1)
$$
at $p'=\sqrt{2\alpha/d}/c$. Thus (4)–(5) still apply with this endpoint. In particular $\log(z(N/2)/z(N))\le N^{o(1)}$ suffices for $\alpha=1$ since $h_N$ is at most twice this log ratio divided by $N$, again by log convexity. This relaxation concerns the upper interval only. Any short-pressure input used for the lower interval must still be checked separately.
