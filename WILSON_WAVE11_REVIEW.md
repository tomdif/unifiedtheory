# What Gemini's open-box data can test

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Gemini's lab note, §2.4](mass_gap_swarm_20261221/route_f_formal_comp/WAVE11_OPENAI_AUDIT_AND_MC_LAB.md) · [Saved measurements](mass_gap_swarm_20261221/route_f_formal_comp/wave11_openai_mc_results.json) · [Regrouping script](scripts/wilson_wave11_review.py) · [Separate audit](data/wilson_wave11_review.json)

## 1. Which work to reuse

Gemini's [pressure calculations](mass_gap_swarm_20261221/route_a_pressure/wave11_joint_pressure_exit.py), [sector calculation at 0.820](mass_gap_swarm_20261221/route_c_crossover/verify_b0820_tight_sectors.py), [signed polymers](mass_gap_swarm_20261221/route_c_crossover/wave11_signed_mayer_result.json) and [simulation code](mass_gap_swarm_20261221/route_f_formal_comp/wave11_openai_mc_lab.py) cover separate parts of the search. The parallel [affinity calculation](mass_gap_swarm_20261221/route_b_affinity/verify_wave11.py) addresses a small-coupling contraction and a Maxwell comparison. The [new purity comparison](WILSON_PURITY_ANGLE.md#3-a-sharp-bound-using-the-cycle-inequality) builds directly on Gemini's [Theorem 11B](mass_gap_swarm_20261221/route_a_pressure/WAVE11_JOINT_PRESSURE_EXIT.md). This review reads their saved results. It does not rerun their jobs or endorse unfinished certificates. Our complementary questions are how to bound **every** omitted cut function below, and how little a [periodic observer](WILSON_WALL_BIT.md) must detect if physical energies accumulate at zero.

### A correction to two summary columns

The [C kernel](mass_gap_swarm_20261221/route_f_formal_comp/_wave11_openai_lab_kernel.c#L1122) places the four components of the sum of open lines at indices $8,7,9,10$. In [the Python analysis](mass_gap_swarm_20261221/route_f_formal_comp/wave11_openai_mc_lab.py#L248), the common grouping $5,6,7$ versus $8,9,10$ counts `line_a1` in `rho_flux_max` and omits it from `rho_line_max` for $SU(2)$. For this group use $5,6$ for the two anisotropies and $7,8,9,10$ for the lines.

* Among 209 open-box entries, 87 use $SU(2)$ and 72 of those retain individual channels. Regrouping increases the line maximum on **13** rows and decreases the maximum restricted to anisotropies on **34**. No corrected line maximum changes sides of $1/8$. The per-channel values, best channel and fitted canonical correlations are unaffected.
* The other 15 $SU(2)$ entries aggregate multiple exteriors. Their exported summaries alone do not recover the regrouped maxima. The [audit output](data/wilson_wave11_review.json) includes all changed entries with named channels. Run `python3 -B scripts/wilson_wave11_review.py` to reproduce it.
* The [buffer test](WILSON_BUFFER_GAP.md#1-concrete-target) takes $d\ge2$ and needs four cross sections in units of $d$, for every exterior. Nineteen $SU(2)$ entries match the smallest, with $L=6,d=3$. None cover the three with a transverse length $65d$. Even the smallest needs more than the sampled pins.

### What the values mean

Here are two entries for flat exterior and transverse side 6, with the uncertainties printed by the lab.

| $d$ | $\beta$ | Two-fold held-out score | Largest individual absolute correlation | Feature |
|---:|---:|---:|---:|---|
| 1 | 2.30 | $0.09407\pm0.02975$ | $0.19318\pm0.02428$ | `line_a2` |
| 2 | 2.60 | $0.07443\pm0.02253$ | $0.14289\pm0.02532$ | `line_a1` |

The scores straddle $1/8$ in both examples. For the second entry the saved line summary is $0.12712$. The lab's table already lists the larger individual score correctly. A *population* correlation on any fixed pair of features gives a lower bound for maximal correlation. Finite estimates have sampling error, and selecting the largest after examining the data adds selection uncertainty. The table proves neither passage nor failure. The open pinned experiment also has a different law from the [periodic fair-bit test](WILSON_WALL_BIT.md#1-the-estimate-to-prove).

## 2. An upper bound including omitted signals

Fix a pinned box. Let $\mu,\nu$ be the true laws of the two cuts $X,Y$, and $\ell$ their joint density relative to $\mu\otimes\nu$. Write $B:L^2(\nu)\to L^2(\mu)$ for the integral operator with kernel $\ell-1$. The [positive finite integrals](WILSON_BUFFER_GAP.md#5-a-test-using-ordinary-open-integrals) make $\ell$ continuous and bounded. Thus $B$ is Hilbert–Schmidt and $\rho=\|B\|$. For $k=1,2,\ldots$ put
$$
 H_k=\operatorname{Tr}(BB^*)^k
   =\int\prod_{i=1}^k \ell(x_i,y_i)\ell(x_{i+1},y_i)\,
                    d\mu^{\otimes k}(x)d\nu^{\otimes k}(y)-1 ,
                  \qquad x_{k+1}=x_1 .                             \tag{1}
$$
This follows by multiplying the joint operators around the cycle and removing their constant singular vector. It uses independent integration variables. A product of adjacent measurements on one simulated history does not implement this integral.

For any finite feature subspaces on the two sides, center and orthonormalize under their respective true laws, discarding dependencies. Denote the compressed matrix by $C$. If its singular values are $c_1\ge c_2\ge\cdots$, padded by zeros, then
$$
 \boxed{\displaystyle
      c_1\le\rho\le\left(H_k-\sum_{j\ge2}c_j^{2k}\right)^{1/(2k)} .} \tag{2}
$$
Indeed compression can only decrease each singular value by the min-max principle. Subtract the guaranteed contributions of the second and later modes from the total. This upper bound approaches $\rho$ as $k\to\infty$, by domination by $H_k^{1/(2k)}$ and square summability. A rigorous upper enclosure of $H_k$ and lower enclosures of the subtracted terms suffice. The held-out score is not $c_1$ and does not bound the remainder.

## 3. A threefold saving for central pins

Both `flat` and `ustar` in the [lab initialization](mass_gap_swarm_20261221/route_f_formal_comp/_wave11_openai_lab_kernel.c#L1309) fix only central $SU(2)$ elements. The measure is invariant under simultaneous conjugation. This acts on the imaginary components of every open line as the ordinary rotation representation. In the population the three components of the lab's summed line have identical variances within each cut. Their cross-covariance matrix is scalar, and every cross-covariance with a conjugation-invariant scalar is zero. Indeed these matrices commute with all rotations and a rotation-invariant vector vanishes. In particular the three reported component scores estimate one parameter. If its absolute population correlation is $c$, (2) gives $\rho^{2k}\le H_k-2c^{2k}$ by using just the triplet. Unequal sample correlations are compatible with this symmetry.

There is also a bound independent of any feature choice. Let $H_k^0$ be (1) with the last $x_{k+1}$ replaced by $g x_1 g^{-1}$ and integrated against one normalized Haar $g$. Retain the subtraction of one. This inserts the orthogonal projection to conjugation-invariant functions in the trace. Then
$$
       \boxed{\displaystyle
       \rho^{2k}\le\max\left\{H_k^0,\ (H_k-H_k^0)/3\right\}.}       \tag{3}
$$
Indeed $BB^*$ commutes with conjugation. On the orthogonal complement of the invariant subspace each positive eigenvalue occurs with multiplicity at least three. Its finite-dimensional real eigenspace carries an orthogonal action of $SO(3)$. A continuous action on one or two real dimensions would be trivial by connectedness and the absence of nontrivial abelian quotients of $SO(3)$, contradicting orthogonality. The two traces sum the powered eigenvalues in their respective spaces, proving (3). At $k=1$ this uses the squared density integral and just one additional conjugation average.

For example, upper bounds $H_k^0\le8^{-2k}$ and $H_k-H_k^0\le3\cdot8^{-2k}$ would certify that pinned case. The second difference requires its own upper bound or a lower bound on $H_k^0$ when subtracting. Generic boundary pins break the symmetry. Equation (2) remains valid there. The [finite checks](scripts/wilson_wall_bit.py) test these comparisons on small matrices. Neither the necessary trace enclosures nor the uniform Wilson estimate follow from the saved simulations.

## 4. Allowing arbitrary pins

One can keep the multiplicity saving at the cost of a measurable error. Conjugate $BB^*$ from $L^2(\mu)$ to raw cut Haar space by multiplying functions by $\sqrt{d\mu/dx}$. Work on all raw variables, where $dx$ is product Haar and simultaneous conjugation is always unitary. Let $A$ denote the $k$th power of this conjugated positive operator, $R_g$ the action on functions and $P_0=\int R_g\,dg$. Define
$$
 U=\int\operatorname{Tr}(A R_g)\,dg,\qquad
 V=\int\operatorname{Tr}(A R_g A R_g^*)\,dg .
$$
Use the **centered** operator before taking powers. With noncentral pins the transformed constant $\sqrt{d\mu/dx}$ need not be invariant, so simply twisting the uncentered cycle and subtracting one would be incorrect. For every pin,
$$
 \boxed{\displaystyle
 \rho^{2k}\le
   \max\{U,(H_k-U)/3\}+\sqrt{H_{2k}-V}.}                           \tag{4}
$$
To see this, average $A$ to $\bar A=\int R_g A R_g^*\,dg$. This preserves positivity, trace $H_k$ and invariant trace $\operatorname{Tr}(P_0A)=U$. Apply the multiplicity argument to $\bar A$. Averaging is an orthogonal projection in Hilbert–Schmidt space, whence $\|A-\bar A\|^2_{\rm HS}=H_{2k}-V$. The operator norm is bounded by this Hilbert–Schmidt norm. Add the error by the triangle inequality. One can take the smaller of (2) and (4). The additional term vanishes for the central pins. A large term can remove the saving altogether. These expressions identify integrals to bound across arbitrary exteriors and make no assumption that the sampled exteriors are worst cases.

## 5. A finite version with four rotations

There is a way to avoid both Haar integration over rotations and the higher moment $H_{2k}$ in (4). It works at every pinned box. Use the two raw cut Haar spaces as in §4 and denote the transformed centered operator again by $B$. Put
$$
 D_k=\begin{cases}
      (BB^*)^{k/2},& k\text{ even},\\
      B(B^*B)^{(k-1)/2},& k\text{ odd}.
     \end{cases}
$$
Then $\|D_k\|=\rho^k$ and $\|D_k\|_{\rm HS}^2=H_k$. On each space use the four conjugations by $1,i,j,k_{\mathbb H}$ in unit quaternions. The central sign cancels, giving the Klein four-group $G$. For each of its four real characters let $Q_a=\frac14\sum_{g\in G}a(g)R_g$ on the relevant cut. These are mutually orthogonal projections summing to identity. Form the nonnegative four by four matrix $W$ from
$$
 W_{ab}^2=\|Q_aD_k Q_b\|_{\rm HS}^2
     =\frac1{16}\sum_{g,h\in G}a(g)b(h)
             \operatorname{Tr}(R_gD_k R_hD_k^*).
$$
Thus **16 twisted integrals at the same cycle length** give all entries. We have
$$
 \boxed{\displaystyle
       \rho^k\le \|W\|_{2\to2}\le\sqrt{H_k}.}                       \tag{5}
$$
Indeed the length of output component $a$ is at most $\sum_b W_{ab}\|Q_b f\|$. Square and sum, then bound the matrix norm by its Frobenius norm. One may take entrywise upper enclosures for $W$ by monotonicity on nonnegative matrices. To certify $1/8$ it suffices to check $8^{-2k}I-W^\top W\succeq0$ for that upper matrix. For $k=1$ one can additionally replace each squared entry by its upper bound minus certified lower bounds for the sum of squares of the second and later singular values of any feature compression of that block, by the proof of (2).

For central pins $D_k$ intertwines the actions, so $W$ is diagonal. The three nontrivial entries agree by rotations permuting the axes. Only **two integrals** are needed. Write $J=\operatorname{Tr}(R_i D_kD_k^*)$ for a single half-turn twist. Then
$$
 \rho^{2k}\le\max\{(H_k+3J)/4,\ (H_k-J)/4\}.                        \tag{6}
$$
The first term includes functions invariant under the three half-turns even when they are not invariant under all rotations. For instance the line triplet occupies three separate diagonal blocks. In the untwisted and once-twisted cycle integrals for central pins the constant contributes one in both. For general pins use the transformed centered kernel throughout (5).

This gives a finite list of scalar targets for the lab geometry. The [matrix tests](scripts/wilson_wall_bit.py) include broken symmetry and a hidden mode above $1/8$. They do not evaluate the Wilson integrals.
