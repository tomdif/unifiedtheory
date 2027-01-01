# A one-box test using only ordinary Wilson cuts with center flips forgotten

28 December 2026 (New York) · [Side eighteen](WILSON_SHIFTED_NEUTRAL_TRACE.md) · Finite inequalities for review · [Single cube](WILSON_TWIST_CUBE_PROPAGATION.md) · [Checks](scripts/wilson_quotient_overlap_checks.py) · [Scalar Lean steps](UnifiedTheory/Audit/WilsonQuotientOverlapBounds.lean)

## 1. The criterion

Take the ordinary periodic Wilson law on a spatial rectangle with **even** temporal period $j\ge2$. On each of the cuts at $0$ and $j/2$ retain all spatial links modulo spatial vertex gauge transformations and the three spatial center flips, independently for each cut. Write $q$ for the joint law and $\mu$ for either marginal. Define
$$
                 \delta=\|q-\mu\otimes\mu\|_{\rm TV} ,
$$
using half the $L^1$ distance. In a fair classification problem between paired cuts and independent cuts this is twice the optimal success probability minus one. An upper bound requires control of **every** decision rule using those records.

Let $z_0(t)$ be the neutral trace in ordinary Perron units and $R$ the [same-character distinct-pair excess](WILSON_TWIST_PAIR_DEFICIT.md#1-a-test-without-a-twisted-double-length-partition). For every such Wilson lattice we obtain the following implication.
$$
 \boxed{\quad \delta\le 1/32\quad\Longrightarrow\quad
    z_0(mj)-1\le(17/50)^m\ \ (m\ge2),\qquad R(6j)<1/12.\quad}     \tag{1}
$$
Here and below $m$ is an integer. The second estimate uses all eight characters. No twisted ensemble or eigenfunction is part of the test. There is no assumption about the size of the ordinary thermal trace.

For spatial side $L=96j$, the first bound alone supplies **all** of the early time inputs used in [the shorter disc argument](WILSON_ASPECT_NINETY_SIX.md#1-which-estimates-change). They are $m=2,3,96$, including the bound on the second weight at $96j$. Thus for sufficiently large even $j$ it implies [both conclusions (2)](WILSON_TWIST_CUBE_PROPAGATION.md#1-the-input-and-the-output) under those analytic comparisons. For the explicit version $L=290j\ge2^{1024}$ use $m=145$ directly. One does not need $R(j)\le1/12$ on the tested cube in this version.

[The converse](WILSON_TRANSVERSE_OVERLAP.md) recovers the ordinary cut estimate at a larger box from either symmetric trace. The estimate $\delta\le1/32$ at bounded physical size on the refining Wilson trajectory is **open**. No extrapolation from finite samples is used here.

## 2. How overlap controls the total neutral weight

Use a symmetric nonnegative transfer kernel and product Haar reference on the cut space. Put $k=K^{j/2}/\sqrt{Z(j)}$ for the normalized half-period kernel. Write $p_i=\lambda_i^j/z(j)$, with $\lambda_i$ in Perron units, $a=\sqrt{p_{\rm vac}}=1/\sqrt{z(j)}$, and $w=\sum_{i\ {\rm neutral}}p_i$. Thus $a$ is the largest eigenvalue of $k$ and the eigenvalues of $k$ are $\sqrt{p_i}$. Wilson positivity, symmetry and the center action are the structural inputs here.

Lift the quotient densities back to the Haar space. The two arcs give the unaveraged joint density $k(x,y)^2$. By gauge invariance and simultaneous center invariance it is enough to average the second cut over the eight flips $g$. With $h$ the neutral kernel and $\rho$ the density of the one-cut marginal, set
$$
     t(x,y)^2=q(x,y)=\tfrac18\sum_g k(x,gy)^2,\qquad
     h(x,y)=\tfrac18\sum_g k(x,gy),\qquad
     v(x,y)=\sqrt{\rho(x)\rho(y)} .
$$
The lifted densities are invariant under independent actions, so their total variation equals the quotient total variation. In particular $\int(t^2-v^2)_+=\delta$. We have $\|h\|_{\rm HS}^2=w$ and $\int hv\le a$ by testing the operator on $\sqrt\rho$. Nonnegativity and Cauchy give $ct\le h\le t$ for any $0\le c\le1/\sqrt8$.

The following two estimates exploit both ends of this interval.
$$
        \boxed{\quad a\ge c(1-\delta),\qquad
             w\le (1+c)(a+\delta)-c .\quad}                        \tag{2}
$$
Indeed $\int tv\ge\int\min(t^2,v^2)=1-\delta$. Also $h^2+ct^2\le(1+c)ht$ pointwise, and $h(t-v)\le(t^2-v^2)_+$. Integrate to get (2). In particular with $c=353/1000$ and $\delta\le1/128$ one already gets $w<1.34a^2$ by the negative discriminant of the difference. This gives $z_0(j)-1<17/50$ without a covariance argument. For the larger tolerance $1/32$ we need the next step.

## 3. Every pair in a character costs variation

Let $u\ge r>0$ be the square roots of two thermal probabilities in the **same** character. Let $f,g$ be real orthonormal eigenfunctions for those labels. The following two-component reading is defined on a single quotient cut, with zero used at a common zero.
$$
           B=\frac{(f^2-g^2,\,2fg)}{f^2+g^2}.
$$
Its length is at most one because the squared numerator is $(f^2+g^2)^2$. Both components are invariant even when the individual states are charged. We claim
$$
        \left(\frac{2ur}{u+r}\right)^2\le
            \int B(x)\cdot B(y)\,(q-\mu\otimes\mu)(dx,dy)
                           \le 2\delta .                            \tag{3}
$$
The right side is the definition of variation. For the left use the [opposite-cut spectral expansion](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum) componentwise. For a centered bounded scalar $b$ it is $\sum_{i,l}\sqrt{p_i p_l}|\langle f_i,b f_l\rangle|^2$, by multiplying the two half-period kernels in the trace. The sum is absolutely convergent by the Hilbert–Schmidt inequality. Centering is under the full marginal. This expansion applies since the test is invariant and can be evaluated before the averaging in §2.

Set $b_1=\int B_1(f^2-g^2)$ and $b_2=\int B_2(2fg)$ against the one-cut reference, so $b_1+b_2=2$. Keeping the two diagonal terms for the first component and minimizing over the centering constant gives $u^2r^2 b_1^2/(u^2+r^2)$. The two off-diagonal terms of the second component give $ur b_2^2/2$, unchanged by centering. Weighted Cauchy gives (3). This argument retains both terms in one test.

## 4. Two clocks and six clocks

Assume $\delta\le1/32$. By (2) first at $c=353/1000$ and then at $7/20$,
$$
     a\ge0.341,\qquad
     w\le(27/20)(a+1/32)-7/20 < \tfrac32a^2 .
$$
By (3), $(8u-1)r\le u$. In the neutral sector pair each excited label with the vacuum. Consequently every excited neutral ratio $p_i/a^2$ is at most $x=(8a-1)^{-2}<17/50$. In fact
$$
        z_0(2j)-1\le \frac{w-a^2}{a^2}x < (17/50)^2.              \tag{4}
$$
For the last step,
$$
        (27/20)(a+1/32)-7/20 <
                    a^2+(17/50)^2(8a^2-a)^2.
$$
To check this replace $y^2$ on the right, $y=8a^2-a$, by its tangent $(5/4)y-25/64$. The resulting difference is a positive quadratic with negative discriminant. Multiplication of each term of (4) by at most $x^{m-2}$ proves the first part of (1).

For the six-clock comparison every same-character pair as above satisfies
$$
                    ur\le a^2/(8a-1).
$$
If $u\le1/4$, the product is at most $1/16$, the minimum of $y^2/(8y-1)$ for $y\ge1/4$. Otherwise apply $(8u-1)r\le u$ and monotonicity of that function up to $a$. The sum of all ordered distinct-pair products $p_i p_l$ in matching characters is at most $\sum_\sigma w_\sigma^2\le w$ where $w_\sigma$ is the total thermal weight of the character. Here $w_\sigma\le w$ by Fourier inversion of the nonnegative twisted Wilson integrals and $\sum_\sigma w_\sigma=1$. Therefore
$$
 R(6j)=\frac{\sum_{\sigma}\sum_{i\ne l\in\sigma}(p_i p_l)^6}
                       {\sum_i p_i^{12}}
         \le \frac{w}{a^4}x^5
         < \frac{3(17/50)^5}{2(0.341)^2}<\frac1{12}.
$$
The denominator estimate retains the vacuum. No positive separation of a charged leader from it is required.

## 5. A version with only adjoint observations

In the refining application suppose $L=96j$ with $j$ even, $\beta\to\infty$. Instead of the two quotient cuts retain the raw $SO(3)$ adjoints in two slabs of half-width $8k$ around them. Take $k\ge3$, $64k\le j$. Denote their ordinary joint-to-product variation by $\delta_{\rm adj}$. Then, for sufficiently large $\beta$,
$$
           \delta\le \delta_{\rm adj}+2 C L^3 k e^{-\beta k/2}.    \tag{5}
$$
Use the [conditional exchange estimate](WILSON_CENTER_RECOVERY.md#2-the-disagreement-set) separately on each slab. Its argument on the even rectangle only changes the number of roots to $6 L^3(16k+1)$ and the volume in the cell reflection bound to $L^3j$, which cancels in taking cell roots. The geometry of the local primitives fits inside the shortest side $j$. Replacing each middle cut by the true kernel given its own slab thus costs at most $C L^3 k e^{-\beta k/2}$ in joint variation. This replacement preserves the marginals. Contraction of variation through the two independent kernels proves (5).

For example if $\beta\ge c_0\log L$ eventually with $c_0>0$, choose any fixed integer $k>\max(3,6/c_0)$. Then $\limsup\delta_{\rm adj}<1/32$ suffices. More generally one can take $k=\max(3,\lceil 10\log L/\beta\rceil)$ for $\beta\to\infty$, $j\to\infty$. Only a bound at one shape per mesh is required. The slabs still span the entire spatial volume. Failure to learn a good classifier on a sample does not imply this upper bound.

## 6. Checks and scope

The [finite replay](scripts/wilson_quotient_overlap_checks.py) tests (2) and (3) in 720 positive semidefinite, entrywise nonnegative center-equivariant models, including near-degenerate center sectors. There are 60,480 pair tests. Of the models, 304 met the variation threshold. The code also evaluates twisted traces directly on 12 full matrices against the character calculation. These are floating-point diagnostics. The [record](data/wilson_quotient_overlap_checks.json) includes separate rational comparisons. The [Lean file](UnifiedTheory/Audit/WilsonQuotientOverlapBounds.lean) proves 14 scalar identities and implications, including the polynomial bounds. The spectral argument, exchange and analytic continuation remain mathematical arguments for review. This result does not construct the continuum theory or prove the physical Wilson input.

