# Periodic Gibbs states and the diagonal mirrors in four dimensions

29 December 2026 · Analytic argument for review · [Bulk covariance](WILSON_BULK_COVARIANCE.md) · [Scalar response](WILSON_BULK_SUSCEPTIBILITY.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

This is the four-dimensional adaptation of an argument in the [Sussman–Alpöge repository, part I](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/5b90577c/YM3/YM3_I.tex#L77869-L78585), especially IV-29-36, IV-29-40 and IV-54-13 through IV-54-17. Their argument for three dimensions is the source of the unitary perturbation, the recovery from two layers and the comparison by folding. We give the details needed here because a bound on twisted partition ratios would be an extra hypothesis in our finite-volume argument. [Reperta Laboratory and Jehu Lara](https://hexagonmath.org/pdf/2612.10218v1) pointed to that repository in their discussion of infrared estimates in three dimensions.

## 1. Claim and scope

Use the infinite lattice $\mathbb Z^4$ with probability Haar on $SU(2)$ links, inversion on reversal, $X_f=1-\frac12\operatorname{Tr}U_f$ and the Wilson specification at $b>0$. Thus in every finite link set the conditional law has density proportional to $\exp(-b\sum X_f)$ over faces meeting the set, with exterior links held fixed. Call a Gibbs state periodic if translations by $N_0\mathbb Z^4$ preserve it for some positive integer $N_0$.

Every such state is translation invariant and invariant under signed permutations, and has reflection positivity in each of the planes
$$
 x_i=c,\quad 2c\in\mathbb Z,\qquad
 x_i\pm x_j=c,\quad c\in\mathbb Z,\quad i\ne j.                 \tag{1}
$$
The test may use all links with both endpoints in one closed half-space. In particular this applies at **fixed coupling** to any local limit of ordinary periodic cubes with sides tending to infinity. Compactness, continuity of each finite conditional kernel and translation symmetry give this last assertion. Diagonal positivity of the finite ordinary cube is not assumed.

Each Gibbs state is invariant under finite-support vertex gauges by applying the specification to links incident to the changed sites. Thus agreement on continuous local gauge-invariant functions suffices for equality, by averaging over the vertices of each finite test. At $b=0$ the product law gives the conclusion directly.

## 2. A pressure comparison for a sparse array

For a real local $A$ translate it by a full-rank sublattice $\Gamma'$ of periods of the state. On increasingly large quotient boxes with period subgroup $\Gamma_i\subset\Gamma'$ write $\mathcal A_i$ for the sum over $\Gamma'/\Gamma_i$, with $m_i$ summands. Use fundamental domains of volume $V_i$ with fixed-thickness boundary $o(V_i)$. We need only coordinate boxes and boxes in coordinates $x_j+x_k,x_j-x_k$ with two ordinary spectators, with the two displayed coordinates of equal parity. For each fixed real $t$,
$$
 t\,\nu(A)\le\liminf_i m_i^{-1}
     \log\frac{Z_i[t\mathcal A_i]}{Z_i[0]}.                      \tag{2}
$$
Here $Z_i$ is on the quotient and the bracket denotes an extra term in the exponent. Assign the positive bonds to their initial vertices. Replace the exterior in the finite conditional law by periodic identification. Only faces near the boundary change, with a bounded cost per term. The same holds for the added terms since the support is fixed. Both log integrals, before and after adding the terms, change by $o(V_i)$ uniformly in the exterior. In the conditional ratio use Jensen, then average the conditional expectation against $\nu$. Each original translate has expectation $\nu(A)$, and $m_i=V_i/[\mathbb Z^4:\Gamma']$. This proves (2).

## 3. Exchanging adjacent layers

Take an ordinary time coordinate. Write $u_t$ for the spatial links and $g_t$ for the layer of temporal links to the next slice, with
$(g_t\cdot u_{t+1})_{ab}=g_t(a)u_{t+1,ab}g_t(b)^{-1}$. In the unit quaternion notation the temporal factor is a product of $k(x,y)=e^{b x\cdot y}$ up to a constant. The integral operator of $k$ has positive eigenvalues on every spherical harmonic. This follows also by the tensor power series, since the powers of coordinate functions span the polynomials.

For any finite set $S$ of spatial links the pair
$$
               (u_t|_S,(g_t\cdot u_{t+1})|_S)                   \tag{3}
$$
has law invariant under interchange in every periodic state. To prove it let $K_S$ be the product operator and $k_S$ its kernel. Choose a real skew operator $D$ with matrix supported on a finite real harmonic basis block. Replace $K_S$ by $K_S^{1/2}e^{sD}K_S^{1/2}$. The new kernel divided by $k_S$ is $1+s\,\Phi/k_S+O_D(s^2)$ uniformly, where $\Phi$ is the kernel of $K_S^{1/2}DK_S^{1/2}$. The ratio is positive for small $|s|$ since $k_S$ has a positive minimum. Insert its logarithm in (2) with $t$ there equal to one. Choose a fixed multiple of $N_0$ in every axis large enough to keep the copies in each layer disjoint.

For clarity, on the spatial torus let $P$ average all site gauges, $K$ be the product over the slice and $w$ the square root of the spatial weight. These latter two operators each commute with $P$. Each integration over temporal links places $P$ on the right of the modified kernel. The trace cyclically places a projection on the left of each strip too, since $w$ commutes with it. The strip on the invariant space therefore has form $L U L^*$ with $L=P w K^{1/2}$ and $U$ the tensor product of the inserted orthogonals and identities. With time length $n$, Schatten Hölder gives
$$
 \|L U L^*\|_n\le\|L\|_{2n}^2=\|LL^*\|_n .
$$
Hence the modified trace is at most the ordinary one in absolute value. Scalar constants on faces cancel. Equation (2) for both signs of $s$ gives $\nu(\Phi/k_S)=0$ in the coordinates (3). Any antisymmetric real polynomial kernel can serve as $\Phi$, by dividing its harmonic coefficients by the two positive square roots. Uniform approximation of $k_S$ times the antisymmetric part of a continuous test, followed by antisymmetrization, proves the exchange.

## 4. A common period group

Use temporal gauge based at the first layer in (3). Namely put $h_t=1$, $h_{l+1}=h_l g_l$ in both directions and $v_l=h_l\cdot u_l$. Each coordinate is a continuous local function of the original variables. For any finite spatial link set $S$, the replacement rule at layer $l$ for $x=v_l|_S$ has density proportional to
$$
 k_S(v_{l-1}|_S,x)\,W_S(x;v_l|_{S^c})\,k_S(x,v_{l+1}|_S),           \tag{4}
$$
where $W_S$ includes the spatial faces meeting $S$. Indeed the temporal links stay fixed in that conditional integration. These rules are preserved by reversing the layer order.

Two laws satisfying the rules and agreeing on two full consecutive layers agree on the whole sequence. If they agree on $m,\ldots,l$, $m<l$, keep as $c$ those layers except $x$, and put $y=v_{l+1}|_S$. Write (4) as $\Psi(x,c)k_S(x,y)$ and its integral in $x$ as $N(y,c)$. Both are bounded below by positive constants for this fixed $S$. Let $\sigma$ be the difference of the two $(y,c)$ marginals divided by $N(y,c)$. Test the known layers by $\varphi(x)\chi(c)/\Psi(x,c)$. Applying (4) shows
$$
                  \int (K_S\varphi)(y)\chi(c)\,d\sigma=0 .
$$
The range contains the finite harmonic sums. Continuous local products determine signed measures, so $\sigma=0$. The rule now identifies $(x,y,c)$ jointly. Vary $S$ and extend also in the reverse direction.

By (3) the temporal-gauge law agrees on two layers with its reflection reversing those layers. It is therefore invariant under that reversal. Gauge-invariant local tests can be evaluated on this gauge, with every temporal link equal to one. Their values under the bond reflection are precisely those under the layer reversal. By gauge averaging the original state is invariant under this bond reflection. Applying the argument at every bond height in every direction yields invariance under $2\mathbb Z^4$. In particular the class of periodic Gibbs states is compact convex, being the Gibbs states invariant under that common group.

## 5. Folding in a chosen plane

Fix one of (1), normal $n$ in the indicated integer normalization, and a continuous real $A$ on the closed positive side with finite support. We claim there is a periodic Gibbs state $\rho$ positive in that plane with $\rho(A)\ge\nu(A)$.

Choose an even integer height $h$ large enough for the support to be in the closed slab of heights $[c,c+h]$. Take $h$ divisible by four, $v=hn/|n|^2$, and take a full transverse period lattice $T$ generated by twice the ordinary spectator units and, for a diagonal, twice the complementary diagonal. Use $\Gamma'=T+\mathbb Z v$ and $\Gamma_i=iT+\mathbb Z(2iv)$ for large $i$. These are periods of $\nu$. Fundamental boxes from §2 have all dimensions of order $i$, with even diagonal periods preserving parity. In every slab of height $h$ the array sums over the transverse translations of the same test.

Here is the finite folding inequality. Use identical wall variables for each cut, identifying opposite faces of a slab by orthogonal reflection. A site wall shares the links lying in it, with the wall action split equally. At a coordinate bond wall integrate the crossing links. The resulting crossing operator on the adjacent spatial links is $KP$, a positive operator, and split it with its real square root. The copies of $A$ use no crossing links at such a wall. At a diagonal wall the only straddling faces are squares in the two active directions with opposite vertices on the wall. The two two-link paths between those vertices have transports $a,a'$ interchanged by reflection, in the same endpoint order. Their weight is proportional to
$$
 e^{b a\cdot a'}=\sum_{m\ge0}\frac{b^m}{m!}
                     \langle a^{\otimes m},(a')^{\otimes m}\rangle .
$$
Use these tensor coordinates, and the shared links in the wall. No marked function has a straddling link in its support. These constructions give a real slab operator $R$ with the positive exponential of the slab marks inserted. Reversal gives $R^*$. The operators are Hilbert–Schmidt by bounded weights, finite volume, the finite squared feature norm $e^b$ at each diagonal face and the finite trace of the bond wall operator. A mark on a shared wall is assigned to its own slab, so repeated marks on the wall are counted with their actual multiplicity.

For parallel copies, after the transverse sum, the same $R$ occurs at every step. Indeed translation by $v$ agrees on the wall coordinates with the reflection across the midplane between the walls. Hölder gives
$$
 Z_i[t\mathcal A_i]=\operatorname{Tr}R^{2i}
       \ \le\ \operatorname{Tr}(R R^*)^i
       = Z_i[t\mathcal A_i^{\rm fold}].                           \tag{5}
$$
The right side repeats the first slab by successive reflections. At $t=0$ the two coincide. Reflection across the original wall and the opposite wall gives a square norm for any test in the intervening closed half, by the same factorization. In the folded probability law all terms of the folded array have the same expectation by transverse shifts and successive wall symmetries.

Take $t>0$. Convexity bounds the logarithm of the folded ratio by $t m_i$ times the expectation of $A$ in the folded law. Use (2) and pass to a local limit at fixed $t$, then along $t\downarrow0$. In the first limit each finite conditional law uses the original faces plus the fixed, locally finite folded family of marks. Each link meets only boundedly many marks for this fixed slab and test. This follows by counting supports in one repeated cell, with periods $T+\mathbb Z(2v)$. Thus the second limit satisfies the unperturbed specification by uniform convergence of each finite conditional kernel. The same period group and the reflection inequalities pass to both limits. This gives the claimed $\rho$.

## 6. All states inherit the reflection

The subclass positive at the chosen plane is compact convex by §4 and closedness of the inequalities. If it omitted $\nu$, separation would give a real continuous local test whose value in $\nu$ strictly exceeds its supremum over the subclass. One may use finite-dimensional separation on finitely many marginals and uniform approximation. Translate the test by a sufficiently large even multiple of $n$ to put its support in the positive side. All the expectations are unchanged by §4. This contradicts §5.

The positive form is Hermitian. Pairing with the constant proves invariance under the reflection for tests in the positive side. Translate by an even normal multiple as before to get invariance on every local test. Site and bond reflections generate unit translations, and the coordinate and diagonal mirrors give all signed permutations. This proves §1. It gives neither uniqueness of the periodic state nor decay in the scalar channel.

