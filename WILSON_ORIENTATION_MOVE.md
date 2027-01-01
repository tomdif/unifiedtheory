# A global orientation update for the compact O(2) Wilson control

25 December 2026 AST · [Initialization check](WILSON_TRANSVERSE_MODES.md#5-independent-finite-checks-and-starting-fields) · [Implementation](scripts/wilson_orientation_move.py) · [Local steps](scripts/wilson_orientation_move.c) · [Record](data/wilson_orientation_move.json)

## 1. Purpose

A local link update has difficulty changing the four determinant windings of an almost orientation-flat $O(2)$ field. In the [Wave 52 follow-up](WILSON_TRANSVERSE_MODES.md), the mean fraction of negative spatial windings at $b=2.30$ differed by about 40 and 49 percentage points between identity and Haar starts on $4^3\times12$ and $6^3\times12$. Here is one additional Metropolis update, with the volume factor and acceptance formula derived below. It is used alongside the existing local sampler. It is an auxiliary check on a control model and has no implication by itself for a Yang–Mills gap.

## 2. Sector coordinates

Represent a link by $(s,\theta)$ acting on a complex number as $e^{i\theta}z$ for $s=1$ or $e^{i\theta}\bar z$ for $s=-1$. The angle group law is $\theta+s\theta'$. On the four-torus of $V$ sites require every plaquette to have determinant $+1$ for this proposal. If the condition fails, keep the configuration. For each orientation winding vector $w\in\{0,1\}^4$ a sign gauge fixed to $+1$ at the root sends the link signs to the canonical array $s_i(x)$ which is $-1$ only on the wrapping links of axes with $w_i=1$. Propagate along coordinate paths. The flat plaquette condition and the four periods ensure consistency. The removed sign gauges have the same count $2^{V-1}$ in every sector.

In this frame write
$$
     d_i a(x)=s_i(x)a(x+\hat i)-a(x),\qquad
                      (D_w\theta)_{ij}=d_i\theta_j-d_j\theta_i .
$$
The differences commute. The plaquette angles $a$ are the principal representatives of $D_w\theta$ modulo $2\pi$. Further restrict the proposal to $a\in\operatorname{im}_{\mathbb R}D_w$. If this fails, do nothing. In particular real harmonic flux or a nonzero principal Bianchi defect is not removed by this proposal. The ordinary local updates still act on all links.

For an integer matrix $D$ of rank $r$, Haar on the link torus maps to normalized Haar on the image torus. Its real range modulo $2\pi(\mathbb Z^P\cap\operatorname{im}_{\mathbb R}D)$ gives this image, where $P$ is the number of rows. The principal cube intersected with the real range maps injectively up to boundary sets. The resulting volume density on this intersection is
$$
           \frac{1}{(2\pi)^r\,\operatorname{vol} L},\qquad
              L=\mathbb Z^P\cap\operatorname{im}_{\mathbb R} D ,
$$
with Euclidean lattice covolume in the range. The conditional fibre is a translate of Haar on the kernel torus group, including its discrete components. In sector $w=0$ we can draw this kernel by uniform angle gauges and four independent uniform harmonic-period phases on the wrapping sheets. For $w\ne0$ use the same angle gauges and independent phases in $\{0,\pi\}$ instead. To see the latter, remove gradients along a tree from a compact flat difference of two lifts. On the four basic periods the residual angles $h_i$ satisfy
$(1-(-1)^{w_j})h_i=(1-(-1)^{w_i})h_j$ modulo $2\pi$. One twisted period can be set to zero by a constant angle change. All other periods are then zero or $\pi$. The procedure generates Haar because the choices are uniform on the groups and the induced homomorphism is onto.

## 3. Volume factors

Put $\Delta_w=\sum_i d_i^*d_i$ on sites. A prime omits its scalar zero mode. For the four-dimensional rectangular torus,
$$
 \begin{array}{c|c|c}
       & r_w & \operatorname{vol} L_w\\ \hline
   w=0 & 3(V-1) & \det{}'\Delta_0/\sqrt V\\
   w\ne0 & 3V & \det\Delta_w/4 .
 \end{array}                                                         \tag{1}
$$
Here is a derivation. For an integer matrix $D$, the projection of the integer domain lattice to the orthogonal complement of its real kernel has covolume reciprocal to that of the integer kernel. This follows by completing a basis of the primitive integer kernel to an integer basis and taking volumes. Multiplying by the product of the nonzero singular values of $D$ gives the volume of its integer image. Divide by the index of that image in the primitive range lattice. For $D_w$ the product of singular values is $(\det{}'\Delta_w)^{3/2}$, using the frequencies $(2\pi j_i+\pi w_i)/L_i$. At each nonzero frequency exterior multiplication by the difference vector has three nonzero singular values equal to its length.

When $w=0$ the integer gradient lattice has covolume $\sqrt{\det{}'\Delta_0/V}$ by deleting one redundant site column. Four independent integer periods complete it to the integer curl kernel. Their orthogonal projections off the gradients are constant fields of lengths $\sqrt V/L_i$, with product $V$. This gives integer kernel volume $\sqrt{V\det{}'\Delta_0}$. The integer image index is one. For $w\ne0$ the integer gradient lattice has covolume $\sqrt{\det\Delta_w}$. Its index in the integer curl kernel is two and the curl image index is eight.

For a direct check of the indices, the integer cochain complex is the tensor product of four one-dimensional incidence complexes, with a closing sign on each cycle. Integer row and column operations in one dimension use the nonclosing edges as unit pivots, leaving a last entry $0$ or $\pm2$ according to the sign. The identity-pivot summands are contractible over the integers and stay contractible on tensoring (the contracting map on that factor with the cochain sign cancels the other differentials). What remains is exterior multiplication by the four-entry vector of last entries on the integer exterior algebra. For zero vector there is no torsion. Otherwise an integer basis change takes that vector to $(2,0,0,0)$. The torsion at degree one has order two and at degree two order $2^3$. These are the required indices because an integral vector with a multiple in the image lies in the next kernel and represents precisely a torsion class there. This proves (1).

## 4. A change of sector in fixed dimension

Write $J_w=D_w\Delta_w^{-1/2}$ with the inverse zero on zero modes, acting componentwise on the domain before the curl. It is a partial isometry, as follows in the same Fourier basis. Let $P_w=J_w^*J_w$. Augment the state with a real ambient vector $v$ of dimension $4V$ by drawing
$$
          v=J_w^*a+(I-P_w)g,\qquad g\sim N(0,\kappa^{-1}I).
$$
Hence $J_wv=a$. Relative to the common Gaussian probability measure on $v$, the joint density of $w,v$ is proportional to
$$
     R_w\ \mathbf1_{\|J_wv\|_\infty<\pi}
        \exp\left(\sum_p [\kappa a_p^2/2-b(1-\cos a_p)]\right),
              \qquad R_w=(2\pi\kappa)^{-r_w/2}/\operatorname{vol}L_w .  \tag{2}
$$
The factor is the Haar density in §2 divided by the Gaussian density on the $r_w$ real curl components, removing its exponential. Orientation-flat signs give the same number of positively oriented faces in every sector.

Propose $w'$ independently with probabilities $p_j=0.8 R_j/\sum_i R_i+0.2/16$, holding $v$ fixed. Reject if the new angle vector leaves the cube. Otherwise use the ratio of the two densities (2) times $p_w/p_{w'}$. On acceptance, $\theta'=\Delta_{w'}^{-1/2}v$ gives one real lift. Add the conditional Haar fibre in §2 and restore an independent root-fixed sign gauge. The resulting transition preserves Wilson probability by ordinary Metropolis balance on the augmented space and the two disintegrations. It is the identity outside the indicated domain. The numerical implementation uses double precision, a $10^{-8}$ residual tolerance for the real-image check and the existing C sampler for the other steps. The proof is for the exact-arithmetic kernel.

## 5. Tests

The [runner](scripts/wilson_orientation_move.py) independently builds the integer curl, chooses a full-rank column set, divides its Gram determinant by the square of its integer Smith index and compares to (1) using an exact site Laplacian determinant. All 16 sectors on each of the two grids $2^4$ and $3\times2^3$ passed. On two other shapes the maximum discrepancy in the projection, lift, norm, gauge restoration and C-plaquette checks was $3.56\cdot10^{-15}$.

The run used $b=2.30$, $\kappa=2.03$, one chain from a flat field in each of the 16 determinant sectors, 400 initial rounds and 1,500 retained rounds. Each round attempted the global update and ran three local sweeps. The final readings average over sites, directions and time. Errors below use the standard error across the 16 separately seeded chain means.

| Spatial side at $T=12$ | Skipped for determinant curvature | Skipped for principal curl | Accepted sector changes | Negative spatial winding fraction | Transported squared transverse lag-one ratio |
|---:|---:|---:|---:|---:|---:|
| 4 | 2,394 | 24 | 3,336 | $0.00682\pm0.00062$ | $0.0685\pm0.0023$ |
| 6 | 7,504 | 57 | 2,116 | $0.03597\pm0.00151$ | $0.1377\pm0.0017$ |

Each row has 24,000 retained attempts. Every chain changed sector at least 114 times. The ranges of individual negative spatial winding fractions were $0.00347$ to $0.01258$ and $0.01978$ to $0.04310$. The second-half means were $0.00706$ and $0.03859$. The results show actual intersector movement and substantially closer agreement across initial sectors than the two contrasting local-only starts. They are finite simulation checks. The initial fields here were sector-specific flat fields. The new move does not by itself solve local equilibration, and elapsed Monte Carlo time is unrelated to physical transfer time.
