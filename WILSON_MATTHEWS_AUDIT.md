# A stronger gap on the weighted ladder and the missing four-dimensional comparison

24 December 2026 AST · Proof for review · [Exact replay](scripts/wilson_matthews_audit.py) · [Numbers](data/wilson_matthews_audit.json) · [Scalar Lean checks](UnifiedTheory/Audit/WilsonMatthews.lean)

## 1. The claim on the image

I checked Stephanie L. Onweller's [December manuscript](https://doi.org/10.5281/zenodo.25580159), chapter 4 and the Yang–Mills theorem near the end, against the [revised master](https://doi.org/10.5281/zenodo.25585834), especially YM.98, YM.153 and YM.178–179. Both December sources are available as author-supplied TeX. Their Zenodo file checksums are 83483752f0c00cdc463bc5e3fe26d378 and 504065f6d258e171ba14ac45160b705e, respectively. The [November companion](https://doi.org/10.5281/zenodo.23931629), merged PDF p. 156, printed p. 100, states the physical comparison as Open Problem 25.1.

| Number on the image | Operator | Independent result here |
|---|---|---|
| $6.7923378519$ | A tridiagonal matrix indexed by neighbouring primes | All 7,980 integer minors pass |
| $4.08680968255$ | An open $SU(2)$ ladder with summable magnetic weights | A different calculation gives **$>5.4388$** even uniformly in $s\in[0,1]$ |
| $0.253$ | A two-link conditional Dirichlet form with even parity | The displayed formula exceeds $0.25482$. A short local argument gives $>0.3047$. The revised master gives a stronger local estimate in YM.179 |

The December continuum theorem takes exponential decay with a positive **mesh-independent physical rate** as a hypothesis. The concluding comparison also assumes that rate dominates the auxiliary gap. This leaves the main physical estimate to be proved. Section 5 gives direct tests of the proposed identification. The [Jaffe–Witten problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) requires a nontrivial four-dimensional theory on flat space for each compact simple group, as well as a gap.

## 2. The prime matrix

Let $p_0=0$ and let $p_1,p_2,\ldots$ run through the primes from 2. For finitely supported $u$ with $u_0=0$, write $b_i=p_{i+1}u_i-p_{i-1}u_{i-1}$. Completing the square gives
$$
 |b_i|^2\ge (6p_{i+1}-9-3p_{i-1})|u_i|^2-3p_{i-1}|u_{i-1}|^2 .
$$
Sum over $i>J\ge3$. The coefficient remaining at every $i>J$ is at least 9 by the two odd prime increments. The boundary loss at $J$ is $3p_J$. To bound $\sum_i |b_i|^2$ below by $c\|u\|^2$, $c=67923378519/10^{10}$, one therefore needs the first $J$ squares with this loss and $cI$ subtracted. The last diagonal before subtracting $c$ is $p_{J+1}^2-3p_J$. The script uses scaled tridiagonal determinants, multiplying the matrix by $10^{10}$ first. At $J=7980$ the final determinant has 499,606 bits. This works also for support shorter than $J$ by zero extension.

This argument uses a growing sequence of weights. On a translation-invariant periodic line with all $p_i$ replaced by one common $p>0$, the same first difference gives the nonconstant minimum $4p^2\sin^2(\pi/N)$. The missing lower bound for the ordinary gauge theory cannot follow just from the factorization as a Gram matrix.

## 3. Weighted ladder theorem

Take the precise open one-square-wide ladder, finite with $m\ge1$ faces or semi-infinite with one open end, product Haar and the gauge-invariant subspace. Let $C_e$ have eigenvalues $j(j+1)$ for $j=0,\tfrac12,1,\ldots$. For $W_i$ the **unnormalized** fundamental face trace put
$$
 k=\frac{8\pi}{13},\qquad
 w_i=\frac{169}{4\pi(p_i^2+p_{i+1}^2)},\qquad
 V=\sum_i w_i W_i,\qquad H=k\sum_e C_e-sV .
$$
We dropped the scalar $2s\sum_i w_i$, which cancels in energy differences. Set $M=\sum w_i$, $S=\sum w_i^2$, $a=3k$. The free operator is the diagonal self-adjoint spin-network operator and $V$ is a bounded multiplication operator with norm at most $2M$. On the infinite graph, products of a finite number of link matrix entries are dense, and averaging over site gauge transformations projects onto the physical vectors without increasing the supporting edge set. This gives the finite spin networks as a form core. Thus all estimates below hold in the infinite system directly.

**Theorem.** The physical ground state is simple and isolated and the spectral gap exceeds $5.4388$ for every $0\le s\le1$, including at infinite length.

### 3.1. Four electric subspaces after removing the constant

Multiply each top rail by the nontrivial central element of $SU(2)$. This defines an involution commuting with the free energy. Every $W_i$ is odd. A physical spin network has an even number of half-integral edges at each vertex. Its half-integral edges are the boundary modulo two of a unique finite face set $A$, as is also clear by reading the top rails. For $A\ne\varnothing$ that boundary has $2|A|+2\,\#\mathrm{runs}(A)$ edges. The parity is $(-1)^{|A|}$.

In the complement of the Haar constant, decompose as follows.

| Space | Parity | Electric energy at least |
|---|---|---:|
| $P$ spanned by single face traces $W_i$ | odd | $3k$ |
| $R$ spanned by the traces $R_i$ around neighbouring pairs $i,i+1$ | even | $9k/2$ |
| $U$ remaining even space | even | $6k$ |
| $O$ remaining odd space | odd | $6k$ |

To justify the last two rows, eight half-integral edges already suffice. A six-edge boundary must be a neighbouring pair. Any extra nonzero integer edge costs at least $2k$, and raising a half-integral spin above $1/2$ adds at least $3k$. For a four-edge boundary the only further case to exclude below $6k$ is a single extra integer edge. There is no chord across a square and a free endpoint cannot be charged. A spin network with only integer edges and positive energy must contain a cycle, costing at least $8k$. Finally a simple fundamental cycle has a one-dimensional space of intertwiners. These observations identify the indicated low spaces, including their multiplicities.

### 3.2. Exact Haar matrix elements

Write $f=\sum_i x_i W_i$ in $P$. The $W_i$ are independent under Haar since each face has its own top rail. Their first four moments are $0,1,0,2$ from character orthogonality and the decomposition of two fundamentals. The $R_i$ are orthonormal by spin labels. With $\Pi$ the projection off the constant,
$$
 \|\Pi V f\|^2=x^*D x,\qquad
 D=S I-\operatorname{diag}(w_i^2)+ww^*,
 \qquad
 (Jx)_i=\langle R_i,V f\rangle=\frac{w_{i+1}x_i+w_ix_{i+1}}2.        \tag{1}
$$
Indeed the unprojected square has two cross pairings and projection removes one of them. For the rectangular projection only the two indicated faces can supply the right top-rail parities. Integrating their common rung in the product of the two traces gives half the outer trace, by fundamental matrix orthogonality. Consequently $0\preceq J^*J\preceq D$ and the squared norm of the projection on $U$ equals $x^*(D-J^*J)x$.

### 3.3. A finite scalar test for all lengths

Put $t=s^2$ and seek a lower bound $a-qt$ on the compression to the complement of the Haar constant. The odd space $O$ has reserve at least $a+qt$. Its coupling to $R\oplus U$ has norm at most $2Ms$. Completing the square in $O$ costs at most
$$
             d(t)=4M_*^2t/(a+qt),\qquad M_*\ge M ,
$$
on the joint even space. There is no coupling from $O$ to $P$. The two even reserves are now $a/2+qt-d(t)$ and $a+qt-d(t)$. Use the following strict lower bounds $B,C$ on them.

| Length | $M_*$ | $q$ | $B$ | $C$ | $u$ |
|---|---:|---:|---:|---:|---:|
| 1 or 2 | 1.44 | 0.52 | 2.1 | 5 | 0.178 |
| at least 3 or infinite | 1.865 | 0.57 | 1.285 | 4.185 | 0.209 |

Here $5.7998<a<5.8$. For the endpoint check, **the loss satisfies** $d(t)\ge t\,d(1)$, so a linear interpolation using this inequality would go in the wrong direction. Instead differentiate. The function $d(t)-qt$ increases on $[0,1]$ since
$$
     \frac{4M_*^2 a}{(a+q)^2}>q
$$
at the tabulated constants. One can equivalently use
$d(1)-d(t)=4M_*^2 a(1-t)/((a+q)(a+qt))$. Taking $a=5.7998$ for the lower estimate proves the table.

Completing the two even squares now requires only
$$
             D/C+(1/B-1/C)J^*J\preceq q I .                            \tag{2}
$$
This matrix has nonnegative entries. Use positive test coordinates $h_i w_i$ where
$$
 (h_1,h_2,h_3,h_4,h_5,\ldots)=(0.63,2.385,1.265,1.036,1,\ldots).
$$
With $T=\sum h_iw_i^2$ the two row ratios are
$$
       D_i'=S-w_i^2+T/h_i,\qquad
       R_i'=\tfrac14\sum_{j=i\pm1}(1+h_j/h_i)w_j^2 .
$$
Use the full infinite sequence for all upper bounds, padding $w_0=0$ and using missing neighbouring weights as zero on finite intervals. For a shorter interval the full $S,T$ bound applies by positivity. The checks give $S<1.270$, $T<1.100$. At $i\ge6$ omit the negative term and bound the two neighbours by $w_5,w_7$. The largest row bound for (2) is $0.5677446484$ in the long case and $0.4745687484$ in the short case. The weighted Schur test follows by applying $2|x_i x_j|\le(y_j/y_i)|x_i|^2+(y_i/y_j)|x_j|^2$ with $y_i=h_iw_i$. This proves the compression bound.

All series estimates use the first 1,024 primes and the next one. For the tails use $p_{1024+j}\ge8161+2j$ and integrate decreasing powers $-2,-4$ from zero. The script encloses $\pi$ using the alternating Machin series. No fit to finite ladder gaps enters (2).

### 3.4. Ground state and the infinite-volume conclusion

In the span of $1,V/\sqrt S$ the trial matrix has diagonal $0,a$ and off-diagonal $-s\sqrt S$. Its smaller eigenvalue is at most $-ut$, since $u(a+ut)<S$ by the first weight alone in the short case and the first three in the long case. Conversely the compression lower bound forces the spectral projection of $H$ below $a-qt$ to have rank at most one. Otherwise a vector in that spectral subspace could be chosen orthogonal to the Haar constant. The trial bound forces rank at least one, also in the infinite system. This proves simplicity, existence and the claimed gap since
$$
             a-(q-u)t\ \ge\ a-(q-u)>5.4388 .
$$
No convergence of individual finite eigenvalues or compact resolvent in infinite volume was assumed.

## 4. A two-shell proof for the homogeneous conditional gap

Here use the finite open ladder and allow arbitrary face coefficients in $[0,13/(4\pi)]$. In electric units put $\lambda_0=169/(32\pi^2)$. The unreduced scalar Schrödinger operator $-\Delta+U$ on the product has a simple smooth strictly positive ground $G$ by compactness, ellipticity and positivity improvement. Gauge invariance of $G$ follows by uniqueness. Put $q=\log G$, $L=-\Delta-2\nabla q\cdot\nabla$. Use the radius-two normalization, so $-\Delta_e=C_e$. For an exclusive top or bottom rail $e$ let $F$ be the three derivatives of $q$ in the invariant frame transforming at one endpoint $o$. Invariant derivatives commute with the free Laplacian and their flows are isometries. Differentiating the ground equation gives
$$
       L F=-Y_e U,\qquad \tfrac12 L|F|^2
       =-\langle F,Y_e U\rangle-\sum_g\|Y_g F\|_{\rm HS}^2 .
$$
The single containing face has trace gradient norm at most 1 since its trace is twice a coordinate on the radius-two sphere. Thus $|Y_e U|\le\lambda_0$.

Here is a local version of the charge estimate used in YM.178. At a point let $z_g=\|Y_g F\|_{\rm HS}$ and $c=\sqrt2|F|$. At $o$ the derivatives of $F$ along the three gauge generators are the infinitesimal adjoint rotations, with combined norm $c$. Hence the incident $z_g$ sum to at least $c$. The skew part of $Y_eF$ has entries $\pm\epsilon_{abc}F_c/2$ by the bracket, so $z_e\ge c/2$. By Cauchy–Schwarz the sum of squared incident norms is at least $3c^2/8$. For example the minimum for three legs is at $c/2,c/4,c/4$, padding by a zero for smaller degree.

Each neighbour of $o$ is neutral for this frame. Its gauge derivative sums to zero with orthogonal changes of derivative frames, hence its remaining at most two incident edges have squared norms summing to at least half the incoming square. These sets are disjoint because there are no triangles. Including this second shell gives a total at least $9c^2/16=9|F|^2/8$. At the maximum of $|F|^2$ the equation implies $\|F\|_\infty\le8\lambda_0/9$.

Freeze the exterior of a pair of rails at the same column. The center gauge transformation on one side of the open cut flips exactly this pair. The conditional ground and all physical tests are even. The free even Haar gap is $3/2$, since two fundamental spins cost that much and a single integral spin costs at least 2. Multiplication by the normalized conditional ground is unitary from the conditional ground-squared law to Haar. In these coordinates the energy is $\|\nabla g-g\nabla q\|^2$. On the codimension-one Haar mean-zero space it is at least
$$
          \left(\sqrt{3/2}-\sqrt2\,8\lambda_0/9\right)^2\|g\|^2
                  >0.3047\|g\|^2 .
$$
The term inside parentheses is positive. Min–max gives the claimed conditional estimate even though orthogonality to the conditional ground differs from Haar centering. This argument explains why a conditional bound is credible. It supplies no tensorization estimate for the full interacting system.

## 5. What changes in the Wilson problem

1. **The graph.** Choose two parallel links of a spatial plaquette on a three-dimensional cubic torus with sides at least 4. A plaquette through the first link in the third direction avoids the second. Its fundamental trace is gauge invariant and changes sign under flipping just the selected pair. Thus this flip is not a gauge transformation. Each spatial edge also belongs to four spatial faces, in contrast to the exclusive rail in §4. An exact parity rule on the ladder cannot be imposed on the full Hilbert space by temporal gauge fixing.
2. **The transfer operator.** Even for one kinetic link, the ordinary $SU(2)$ Wilson convolution at fixed positive $b$ has normalized spin-$n/2$ multiplier $I_{n+1}(b)/I_1(b)$, by the class-angle Haar integral. Its negative logarithm divided by $n(n+2)$ tends to zero by the factorial series for $I_n$. The heat semigroup generated by a positive multiple of $C_e$ has a strictly positive constant ratio. Setting temporal links to one locally gives no exact equality between these operators. On a periodic clock a temporal holonomy also remains.
3. **The interactions.** The proof in §3 pays $2\sum w_i$ once. In the homogeneous three-dimensional spatial theory that bound grows with volume. The constants in the Schur test then fail even at fixed bare coupling. The prime index and a physical position cannot be identified by a uniform comparison in this proof.
4. **The scaling hypothesis.** Even assuming existence of a positive transfer operator with $\gamma(a)/a\to\Delta>0$ does not give a bound $C e^{-\Delta\tau}$ uniform in $a$ for every $\tau$. For example take two levels, transfer eigenvalues $1,e^{-a(\Delta-a)}$, and a unit transition matrix element. At any fixed $0<a<\Delta$ the ratio of the connected correlator to $e^{-\Delta\tau}$ is $e^{a\tau}$ for $\tau$ a multiple of $a$. A smaller exponent and uniform control of the matrix elements repair this particular implication. In the other direction a fixed set of tests may miss entire low-energy sectors. A physically normalized dense family after reconstruction matters.

A bound on the entire vacuum complement could be moved to a second Hamiltonian by a uniform comparison of quadratic forms and norms, with the vacuum and the physical clock tracked. In this case the cited estimates do not provide those maps. Even a uniform decay estimate needs nontriviality, identification of the limiting fields, and the hypotheses for reconstruction. The lattice results above do not settle the continuum problem.

## 6. Check scope

Run [the Python script](scripts/wilson_matthews_audit.py) with Python 3 and compare stdout to the [stored result](data/wilson_matthews_audit.json). The [Lean file](UnifiedTheory/Audit/WilsonMatthews.lean) checks the scalar tail inequality, Schur comparison, coupling dependence, trial and charge inequalities. [Axiom queries](scripts/CheckWilsonMatthews.lean) are included. The spin-network classification, Haar projections, elliptic argument and infinite-dimensional spectral reasoning are mathematical arguments for review.
