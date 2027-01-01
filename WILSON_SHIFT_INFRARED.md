# Many separated insertions on the actual Wilson four-cube

31 December 2026 · Conditional physical gap criteria · [Pair proof](WILSON_PAIR_MULTIPLICITY.md) · [Earlier projected test](WILSON_POLYNOMIAL_INVARIANT_TEST.md) · [Diagonal vector](WILSON_THERMAL_DIAGONAL_VECTOR.md) · [Checks](scripts/check_wilson_shift_infrared.py) · [Record](data/wilson_shift_infrared.json)

## 1. What follows on the accepted hierarchy

Use the defining $SU(2)$ reference family, accepted hierarchy, selected physical mass $m$, and conventions of [the pair proof, §§1–3](WILSON_PAIR_MULTIPLICITY.md). The ordinary cube has physical period $P$, $D$ ticks per unit and $L=PD$. In this note write the Perron-normalized traces with **physical** arguments
$$
 z(s)=\sum_i e^{-sE_i},\qquad
 z_{\rm inv}(s)=\sum_{i\ {\rm invariant}} e^{-sE_i},\qquad
 E_i=-D\log\lambda_i .
$$
Invariance means all spatial translations, electric center flips and cubic symmetries, including reflections. Both counts include the Perron state. Let $N_{\rm inv}(g)$ count those invariant energies strictly below $g$. Let $r_\eta$ be the least number of transfer states carrying probability $1-\eta$ or more under $p_j=e^{-PE_j}/z(P)$. Use the same coefficient and spatial transfer at every clock in a comparison.

For each **fixed** $k=2^h$, $h\ge1$, and $b>km$, there are $c,\eta>0$ such that on all sufficiently large retained periods and then all sufficiently late full meshes,
$$
 \begin{aligned}
 r_\eta\, N_{\rm inv}(g)&\ge c_g P^{3(k-1)} &&(g>2b),\\
 r_\eta\, z_{\rm inv}(s)&\ge c P^{3(k-1)}e^{-sb} &&(sD\in\mathbb N_{>0}).
 \end{aligned}                                                     \tag{1}
$$
The second bound uses heat kernels in place of spectral cutoffs. Crucially, $b$ occurs without a factor two.

Put $R_\theta=(z(\theta P)/z(P)^\theta)^{1/(1-\theta)}$ for some fixed $0<\theta<1$. One can replace $r_\eta$ by $R_\theta$ throughout (1), changing the constants, since $r_\eta\le\eta^{-1/(1-\theta)} R_\theta$. Immediate consequences are as follows.

* If $m=0$, then at every fixed $g>0$ the product $R_\theta N_{\rm inv}(g)$ grows faster than every power of $P$. A cofinal upper bound $O(P^A)$ gives $m\ge g/(2k)$ for every such $k$ with $3(k-1)>A$.
* At $s\sim\alpha\log P$ a cofinal polynomial bound on $R_\theta z_{\rm inv}(s)$ gives $m\ge3/\alpha$. Otherwise pick $m<m'<3/\alpha$ and use $b=km'$ in (1). The lower exponent $k(3-\alpha m')-3+o(1)$ is arbitrarily large by choosing **fixed** $k$ first. A polynomial $z(s)$ alone suffices by monotonicity, taking $\theta=1/2$.
* In the last test $z_{\rm inv}(s)$ may be replaced by $Z_{\rm inv}(s)^2/Z_{\rm inv}(2s)$ using raw projected partition functions. This ratio lies between $z_{\rm inv}(s)$ and its square by Perron normalization. $R_{1/2}=Z(P/2)^2/Z(P)$ is likewise free of any vacuum subtraction.

Cofinal means arbitrarily large retained periods with arbitrarily late meshes there. The construction and mesh qualifications of the pair proof apply. The [earlier logarithmic-clock result](WILSON_TWO_CLOCK_LOCAL.md) concerned bounded local readings. Here (1) uses actual smeared primary fields, no approximation by bounded readings and no diagonal transfer estimate. The short clock is used exclusively to bound a **count** after a signal is extracted on the ordinary four-cube.

Section 6 gives a separate improvement for bounded readings, with a weaker pressure input and no factor $r_\eta$ in (1). None of these results establishes an actual polynomial upper bound or a strictly positive Wilson shift rate.

## 2. A finite estimate for several groups

Use any coordinate as time with transfer $Q$ in Perron units. For a slab of integer width $a$ ticks and insertion matrix $B$, choose any fixed even integer $q=2l$ with $qa<L$. Put $e=L/q-a$. Then
$$
       \|B Q^e\|_q^q
          \le \operatorname{Tr}(B^*B)^l Q^{L-qa}.                    \tag{2}
$$
Here $\|\cdot\|_q$ denotes the Schatten norm. For a proof put $X=B^*B$, $Y=Q^{2e}$ and interpolate $X^{lz/2}Y^{lz/2}$ on $0\le\Re z\le1$ between the operator norm and the Hilbert–Schmidt norm. The edge bounds are one and $\|X^{l/2}Y^{l/2}\|_2$, giving the required $2l$-norm estimate at $1/l$. Explicitly, against a dual matrix with singular values $t_i$ of unit $q'$-norm, $q'=q/(q-1)$, keep its two unitaries and replace those values by $t_i^{q'(1-z/2)}$. The edge trace and Hilbert–Schmidt norms of this test are one, and its original value occurs at $1/l$. Three lines and duality give (2), with $l=1$ immediate. Finite spectral truncations of $X,Y$ suffice by norm convergence and lower semicontinuity, or use finite-rank dual tests directly. Zero eigenvalues stay zero.

Suppose finitely many compact groups of independently smeared letters, each internally separated in four dimensions, have pairwise projected separations at least $cP$ in this coordinate. Then their normalized ordinary product is uniformly bounded. Indeed choose a fixed even $q$ so $1/q<c/4$. Give each group a fixed integer physical slab with margins, then extend it **on the right** to $L/q$ ticks by (2). The trace on the right of (2), divided by $z(P)$, is an ordinary compact pattern of $q$ alternating adjoint copies with a single long gap. All insertions are separated. Recenter the pattern and apply ordered convergence. Thus each extended slab costs $Cz(P)^{1/q}$. For each remaining gap $s>0$ ticks use $\|Q^s\|_{L/s}=z(P)^{s/L}$. The reciprocal exponents add to one. The argument also holds uniformly for the rescaled one-tick differences of a fixed smooth smearing, by compactness in the smooth test space and the [ordered uniform boundedness argument](WILSON_SHIFT_CELLS.md#4-true-momentum-cells-through-fourier-inversion).

This argument requires neither $q\mid L$ nor control of a partition function on a slightly shorter circle. Only the added gap in the **norm** may be fractional. All copied marks on the right of (2) sit at integer ticks.

## 3. A large trace at a fixed delay

Choose $m<a_0$, $ka_0<a<b$. As in [the pair proof, §§2–3](WILSON_PAIR_MULTIPLICITY.md), choose a smeared positive-time word combination $A$ and set
$$
         G=\prod_{j=1}^3(1-U_j)^d A,\qquad d=4k ,
$$
where $U_j$ translates by one physical unit. Its reflected continuum correlation at time delay $t$ is at least $c_0 e^{-a_0t}$. This uses totality and the absence of positive-energy spectral weight on the planes $p_j\in 2\pi\mathbb Z$ in each actor. The power $d$ is fixed. All letter templates in each monomial have distinct projections with small independent supports, so the complex displacement bound of the pair proof §2 applies to separated axial letters. All statements use its full-mesh argument for fixed smeared templates.

For $k$ centers $\mathbf x$ take the product $F_{\mathbf x}$ of $k$ translated copies of $G$ or its reflection in spatial axis one, in a common padded slab $wD$ ticks. Specify their orientations below. Put
$$
  v_{\mathbf x}(i,j)=\sqrt{p_j}\lambda_j^{-wD}(F_{\mathbf x})_{ij},
 \qquad
 A_{\mathbf x}(t)=\sum_{ij}|v_{\mathbf x}(i,j)|^2 e^{-t(E_i-E_j)} .
$$
At a fixed even nonnegative physical delay $t$ these are ordinary reflected pairings and are nonnegative. There is a family of tuples numbering $\asymp_k P^{3k}$ with first components separated by $c_kP$ such that
$$
           \sum_{\mathbf x} A_{\mathbf x}(t)
                      \ge c_k' P^{3k}e^{-ka_0t}.                     \tag{3}
$$
The constant is independent of $t$, while the required ordered tail can depend on $t$.

For precision let $H=\lfloor P/(8k)\rfloor$. Start with integer centers satisfying $H\le x_1<2H$ and unrestricted other components modulo $P$. For each center use the product of the positive mark shifted in time by $t/2$ and its time reflection. The expectation of the sum of these products is at least their number times $(c_0/2)e^{-a_0t}$ on the ordered tail. At each of $h$ stages take the current sum $B$, reflect in axis one about zero and form $B\Theta_1 B$. Its expectation is at least $|\mathbb E B|^2$ by spatial reflection positivity against the constant. If the first coordinates currently lie in $[H,R]$, translate the result by $R+H$ in that direction. The new interval is contained in $[H,2R+H]$, with opposite copies separated by at least $2H$. Starting with $R=2H$ the final $R=(3k-1)H< P/2$. The fixed supports fit with strict clearance at every reflection, and all shifts are integral physical units. Spatial reflection commutes with time reflection, hence expansion gives exactly the claimed product pairings with a prescribed orientation per slot and independent choices per slot. This proves (3).

Each $A_{\mathbf x}(t)$ is bounded by $C_{k,t}$ by §2 using first-axis separation. Choose $t$ so large that discarding $E_i-E_j\ge a$ costs at most one eighth of (3), using $e^{-at}A_{\mathbf x}(0)$. Fix $t$ from now on. Discard tuples with any two centers closer than $\epsilon P$ in either other axis, at a cost $O_k(\epsilon+P^{-1}) P^{3k} C_{k,t}$. Choose $\epsilon$ sufficiently small that this costs at most another eighth. Every two remaining centers are macroscopically separated in each axis.

## 4. The Gram matrix at zero delay

Partition the retained tuples into a fixed number of classes by assigning each slot a small spatial cube. In a class the different slots have projected separations $\ge cP$ in every axis, for fixed $c>0$, even between two different tuples. Choose a fixed even $q$ with $1/q<c/8$, and make the cubes much smaller than $P/(100q)$. We show
$$
 |\langle v_{\mathbf x},v_{\mathbf y}\rangle|
     \le C(1+R)^{-d},\qquad R=\max_{a,i}|x_{i,a}-y_{i,a}|_{\rm circ}.   \tag{4}
$$
For bounded $R$ use the diagonal bounds. Otherwise choose the maximizing axis and use it as the axial clock. The ordinary time Gram entry has $k$ groups
$$
                   M_i=(\Theta_0 G_{x_i})G_{y_i}
$$
including the prescribed orientation. In the chosen axis enclose each group in an integer-tick slab centered about its slot cube, with width $u$ differing from $L/(2q)$ by at most two ticks. Arrange both projected positions in its central half. The slab extended to $L/q$ on the right still fits disjointly from all others. Apply Schatten Hölder as in §2.

For a nonmaximizing slot the right side of (2) now has $q$ copies of $M_i$ separated by distances comparable to $P$ in the chosen axis, with both marks of a copy in its central half. Its normalized trace is bounded by ordinary **time** reflection Cauchy–Schwarz. Indeed the negative marks and positive marks are separate products of $q$ translated or reflected $G$ templates. Each squared norm has $q$ compact groups, each a positive mark and its own time reflection. Distinct groups have projected separation at least $P/(5q)$ eventually. Apply the compact-group result of §2 with a new, larger fixed exponent. This handles coincident projections inside $M_i$, without treating a noncompact $M_i$ as a fixed template.

For the maximizing slot the right side of (2) has $2q$ patterns separated in projection by at least $c'R$. Keep the $d$-th axial difference on **each** of these patterns and expand the other differences. For each of the $2q$ independent displacements, the polydisc of radius $c'R/10$ around all prescribed steps preserves positive real external gaps once $R$ is sufficiently large, reducing $c'$ if needed. Internal gaps of the separated letters of a monomial remain fixed. The [complex gap estimate](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound) bounds the normalized product on these polydiscs by a constant. For adjoint copies first use the reflected template and then vary a new complex parameter, so there is no conjugate dependence. Cauchy's formula followed by integration over the unit difference steps bounds the normalized trace by $C R^{-2qd}$. The $q$-th root gains $R^{-2d}$, more than (4) needs. The reciprocal exponents and all factors of $z(P)$ cancel as in §2.

The dimension of the tuple grid is $3k<d$, hence the Gram operator has bounded norm in each class. Consequently
$$
            \sum_{\mathbf x}\|\mathcal P v_{\mathbf x}\|^2
                        \le C\operatorname{rank}\mathcal P             \tag{5}
$$
for every finite-rank projection on the matrix-entry Hilbert space, summing over all the classes.

## 5. Low-energy counting

For fixed $t$, let $B=F_{\mathbf x}^*Q^{tD}F_{\mathbf x}$ and $l=(2w+t)D$. Then
$$
  \sum_j p_j |\lambda_j^{-l} B_{jj}|^2
      \le z(P)^{-1}\operatorname{Tr}(B Q^D B Q^{L-2l-D})\le C_{k,t}.
$$
The first inequality retains the diagonal in a sum of squares. For the second apply §2 in spatial axis one to $k$ compact groups, each containing four time-separated copies. Thus discarding source columns of probability at most $2\eta$ costs at most $C'_{k,t}\sqrt{2\eta}$ per tuple at delay $t$. Choose $\eta$ small enough to lose at most another eighth of (3).

If $r_\eta\ge P^{3(k-1)}$ both bounds of (1) are immediate. Otherwise keep the $r_\eta$ largest probabilities and discard any of these smaller than $\eta/r_\eta$. For each retained source
$$
      E_j\le P^{-1}\log(P^{3(k-1)}/\eta)=o(1).
$$
Thus on the retained part with $E_i-E_j<a$ we have $E_i\le b$ and the delay multiplier is at most two eventually. The total squared norm at zero delay in these columns and at $E_i\le b$ is at least $cP^{3k}$.

We can further restrict to a fixed bounded range of the principal physical momentum difference $p=2\pi(m_i-m_j)_{\rm pr}/P$, where $m_i$ are the translation labels. Translating all positions by one tick along axis $a$, subtracting and multiplying by $D$ multiplies the matrix entries by $D(e^{ip_a/D}-1)$ up to sign convention. Each new vector has bounded squared norm. Indeed telescope the difference of the translated products and then of individual smooth tests. Apply §2 to the diagonal reflected pairings at the same separated groups. On the principal zone $|D(e^{ip_a/D}-1)|\ge 2|p_a|/\pi$, hence restricting to $|p|_\infty\le C_0$ for some sufficiently large fixed $C_0$ retains squared norm at least $c'P^{3k}$.

By (5) the retained projection has rank at least $c''P^{3k}$. For some source column and one of the $O(P^3)$ relative momentum labels there are at least $c''' P^{3(k-1)}/r_\eta$ terminal states through energy $b$. The [finite invariant comparison](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) at a linear energy threshold strictly between $2b$ and $g$ gives the first bound in (1), as in the pair proof §6. For the second, write $z_\chi(s)$ for the trace at that one momentum. Each twisted trace $\operatorname{Tr}(U_h Q^{sD})$ for a spatial symmetry is nonnegative by kernel positivity at integer ticks. Fourier inversion over translations and then extension of the group average to the full group of index at most 384 give
$$
   c''' P^{3(k-1)}e^{-sb}/r_\eta\le z_\chi(s)\le384 z_{\rm inv}(s).
$$
This completes the argument for the actual accepted fields.

## 6. Removing the source count for bounded local readings

There is an independent useful improvement to [the diagonal vector estimate](WILSON_THERMAL_DIAGONAL_VECTOR.md). Require only the following condition on the cofinal indices of interest, for each **fixed** integer $u>0$,
$$
                     z(P-u)/z(P)\longrightarrow1.                    \tag{6}
$$
For example $\log z(P/2)=o(P)$ suffices by convexity. No polynomial bound on $z(P/2)$ is required. No window growing as a power of $P$ enters (6).

Assume a uniformly bounded family of local positive-time readings $A$ with fixed support bounds and uniformly bounded rescaled one-tick spatial differences has, after the spatial differences of §3, reflected correlations with ordered lower limit at least $c_0 e^{-a_0t}$ for every fixed even $t\ge0$. It suffices to work on a subsequence on which these inequalities hold. Then for $b>ka_0$ both inequalities in (1) hold **with $r_\eta$ replaced by one**, under (6).

The rescaled one-tick differences are used for momentum truncation. One may first smooth a bounded reading under common spatial translations by a fixed compact smooth density if the signal persists. For a bounded family carrying positive joint limiting spectral weight in a compact momentum band below $a_0$ away from the difference zero planes, any sufficiently narrow fixed positive smooth convolution preserves a positive lower bound, since its multiplier is uniformly close to one on that compact set.

The lower construction and diagonal bounds of §3 apply directly, using the uniform sup bound. The proof of (4) also applies. For clarity, its complex estimate here can be obtained without a primary-field assumption. Give each bounded compact pattern in the maximizing trace an axial width $aD$ with a fixed integer $a$ large enough for the pattern. Let $q_0=2\lfloor P/(4a)\rfloor$. Pad to $b_0=\lfloor L/q_0\rfloor$ ticks. The $q_0$-th norm power of this padded operator is at most $C^{q_0} z(q_0b_0/D)$ by the ordinary alternating trace and pointwise boundedness. Add the fractional gap $L/q_0-b_0$ by contraction. Since $q_0/D<1$ eventually at each fixed period, (6) gives a bound $C' z(P)^{1/q_0}$ on its $q_0$-norm. These enlarged widths stay bounded physically. The complex free-gap estimate follows by Schatten Hölder. Nonmaximizing traces in (2) are bounded directly after normalization by the sup bounds. This proves (5) for the thermal vectors.

Here is the main change. Set $a_L(x)=\sqrt{Q^L(x,x)/z(P)}$, a unit vector invariant under the whole symmetry group, and let $u_{\mathbf x}=F_{\mathbf x}a_L$. Denote by $K(t)$ the thermal Gram matrix with entries formed from $v_{\mathbf x}$ and delay multiplier $e^{-t(E_i-E_j)}$. Let
$$
      K_a(t)_{\mathbf x,\mathbf y}=
          \langle u_{\mathbf x},Q^{tD}u_{\mathbf y}\rangle .
$$
For fixed $t$,
$$
              \|K(t)-K_a(t)\|_1=o(P^{3k}) .                        \tag{7}
$$
Indeed the two measures on a slab of duration $d=2w+t$ have variation distance in the dual sup norm at most
$$
     [z(P-d)-z(P)]/z(P)+1-z(P+d)/z(P)=o(1).
$$
This is [the diagonal vector inequality (2)](WILSON_THERMAL_DIAGONAL_VECTOR.md#1-an-inequality-at-the-original-cutoff) with zero extra padding. The second term tends to zero by log convexity. Equivalently, insert $Q^L/z(P)$ as the exterior instead of $Q^{L-dD}/z(P)$ at the cost of the first term by the positive spectral difference and the operator norm bound for a unit slab reading. Replacing the new exterior by $a_L(x)a_L(y)$ adds a nonnegative measure of mass at most the second term by kernel Cauchy–Schwarz. At each field the matrix of readings is an outer product of the vectors of negative-half and positive-half readings. Its trace norm is bounded by $C P^{3k}$. Integrating against the signed difference proves (7). An entrywise error estimate alone would be insufficient here.

Consequently $\operatorname{Tr} K_a(t)$ retains the lower bound of §3 up to a vanishing relative error at that fixed $t$. Its high terminal energies cost at most $e^{-bt}\operatorname{Tr}K_a(0)$, so for sufficiently large fixed $t$ the squared norm of the $u_{\mathbf x}$ in terminal energies below $b$ is at least $cP^{3k}$. The same momentum truncation works with **absolute** terminal momentum since $a_L$ is invariant, and bounded rescaled test differences now suffice by pointwise domination. Let $U$ be the matrix of these column vectors $u_{\mathbf x}$ before truncation and $\Pi$ the terminal spectral and momentum projection. Let $R$ project on the range of $U^*\Pi$ in tuple space. Then
$$
 c'P^{3k}\le\operatorname{Tr}(U^*\Pi U)
     \le\operatorname{Tr}(R K_a(0))
     \le C\operatorname{rank}R+o(P^{3k})
     \le C\operatorname{rank}\Pi+o(P^{3k}).
$$
Here (7) is used once against a projection. The thermal Gram norm follows from (4) on each of finitely many classes and Cauchy–Schwarz across classes. Counting the bounded momentum window as in §5 proves the claim.

The passage from this last bounded-reading version to a particular physical theory needs access to the low physical signal by such bounded local readings on the same cofinal indices. One sufficient input is low-band joint weight away from the difference zero planes for a fixed uniformly bounded family, with ordinary spatial smearing as above. For a single approximant, having accurate correlations at some short delays alone would not ensure a delay large enough relative to its own bounds. The [bounded approximation route](WILSON_LOCAL_TO_SELECTED.md) has additional hypotheses. This note does not infer that approximation from separated ordered primary convergence alone. Sections 1–5 do not use it.

## 7. Remaining Wilson question

The latest [stress polynomial proposal](wilson_swarm/results/continuum-20261231T182938867743Z.md) seeks a low-mass channel of small capacity. The argument here does not depend on its analytic continuation or filtered commutator claims. It instead forces arbitrarily high fixed powers in the required thermal count if the selected mass is zero. A count of local field labels does not bound the many-body trace in (1). Neither (6) nor the polynomial bounds are known from the construction inputs used here. These tests would imply a physical gap, with no converse asserting exponential decay of a specific shifted deficit.

~~~sh
python3 -B -W error scripts/check_wilson_shift_infrared.py | diff -u data/wilson_shift_infrared.json -
~~~

The checks exercise scalar arithmetic, the projection comparison on finite matrices, integer slab geometry and thermal truncation. They do not supply a Wilson spectral or pressure estimate.
