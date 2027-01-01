# A local Wilson curl limit on arbitrary growing rectangular periods

27 December 2026 · Proof for review · [Growing box estimate with rates](WILSON_COULOMB_BOX_LAW.md) · [Projected frames](WILSON_PROJECTED_PATCH_FRAMES.md)

## 1. Statement

Let $b\to\infty$ and let the shortest period of the homogeneous four-dimensional $SU(2)$ Wilson torus tend to infinity, with no parity or relative growth assumption. On every fixed finite list of plaquettes of $\mathbb Z^4$, use a common fixed root and deterministic finite paths $P_x$ to their bases. Read the plaquettes as
$$
                  Z_{b,p}=\sqrt b\,\operatorname{Ad}_{P_x}
                                             \operatorname{Im}U_p .
$$
Regard a path as its product of links. Let $d_j$ be the ordinary exterior forward difference on lattice $j$-forms, with one representative of each orientation and the counting inner product. Write $\mathcal P$ for the orthogonal projection of square-summable real two-forms onto the closure of the range of $d_1$. In the limit just specified
$$
      \boxed{\displaystyle
                      Z_b\ \Longrightarrow\ N(0,\mathcal P\otimes I_3)}
                                                                         \tag{1}
$$
on every fixed finite list, including convergence of polynomial moments. The notation on the right specifies the finite-dimensional distributions. This proof gives a qualitative limit. In particular the arguments on fixed tiles below can use odd spatial periods.

## 2. The rooted identities in the limit

On any fixed finite patch containing the needed paths, use the frames $P_x$ to replace links by $P_x U_{xy} P_y^{-1}$. Their deviations from identity times $\sqrt b$ have uniformly bounded moments of every fixed order. Indeed each such loop has a fixed finite filling by elementary face moves in a larger finite patch on the cover, and the chord triangle inequality and [the simultaneous Laplace bound (1)](WILSON_FACE_LAPLACE_ORDER.md#1-bound) apply. This also shows that changing fixed paths with the same root changes $Z_b$ by $o(1)$ in every fixed moment norm.

Pass to a diagonal weak limit of all countably many coordinates, using their uniform moment bounds. It suffices to identify every such limit $Z$. In the chosen frames the imaginary part of a plaquette equals the signed sum of imaginary link parts up to quadratic errors in the chords by expansion of the four quaternion factors. Thus $d_2 Z=0$ almost surely, since $d_2 d_1=0$ and the scaled errors on each finite patch vanish in moments.

For every finitely supported real three-color one-form $u$ and smooth bounded cylindrical function $g$ of the rooted faces with bounded derivatives, the limit satisfies
$$
            \mathbb E\,\partial_{d_1 u}g(Z)
                =\mathbb E\,g(Z)\langle d_1 u,Z\rangle .              \tag{2}
$$
To verify it, vary the original link $e=xy$ by left multiplication with velocity $\operatorname{Ad}_{P_x^{-1}} u_e/\sqrt b$ in imaginary coordinates. Treat this as a vector field on the product, allowing $P_x$ to depend on the same link. Its product Haar divergence is bounded by $C_u/\sqrt b$, since each left multiplication generator preserves Haar and the derivative of the path factor costs at most a fixed multiple of its length. Apply integration by parts against the density with negative log $b\sum_p(1-\operatorname{Re}U_p)$, ignoring its normalizing constant.

On a given face first hold its common outer frame fixed while differentiating the word. In the rooted coordinates each forward insertion is $u_e/\sqrt b$ times the transformed link on the left, and a reverse occurrence gives the negative generator on the right of the reversed link. All other factors are close to identity in the stated moment sense. Thus the derivative of the scaled imaginary part is $(d_1u)_p+o(1)$. The derivative of its outer conjugation contributes at most $C|\operatorname{Im}U_p|$ and vanishes too. For the price use the squared chord formula $1-\operatorname{Re}U_p=|1-U_p|^2/2$. Differentiation of $b$ times this price gives $Z_{b,p}\cdot(d_1u)_p+o(1)$, since the real component of the scaled chord tends to zero. These error statements hold in $L^2$ by the bounded moments on any fixed patch. Sum the finitely many terms and take the limit to get (2).

For a real finite linear combination $Y=\langle d_1 u,Z\rangle$, apply (2) to the real and imaginary parts of $\exp(itY)$. The characteristic function has derivative $-t\|d_1u\|^2$ times itself, giving the centered normal with this variance. The family therefore extends by $L^2$ isometry to a linear Gaussian family $J$ on the closed range with the three color copies. Define $Z^0_{p,c}=J(\mathcal P \mathbf 1_p\otimes e_c)$ using the color units. Then $d_2 Z^0=0$ and $d_1^*(Z-Z^0)=0$ by testing against finite cochains. It remains to show that no harmonic term is present.

## 3. Removing the harmonic term using a line of faces

Componentwise $Z-Z^0$ is harmonic for the scalar lattice Laplacian, since $d_1d_1^*+d_2^*d_2$ acts by that Laplacian on two-forms, by cancellation of mixed differences. It is uniformly bounded as an $L^2$-valued field, by the single-face moment and the projection bound. Hence it is constant in space at each orientation. To see this, apply the continuous-time lattice heat semigroup to a bounded harmonic field. The semigroup fixes the field by the operator series. Its kernels from neighboring vertices have total variation difference tending to zero. For example in the one differing axis start independent rate-one-per-direction walks until they meet, then use identical jumps. Their difference hits zero almost surely by the elementary one-dimensional gambler's ruin formula. Use identical jumps in the other coordinates. The difference of the two semigroup averages therefore tends to zero in the same norm.

For a fixed orientation $\mu\nu$, use a line of $k$ faces at bases $j\hat\lambda$, $0\le j<k$, with $\lambda$ different from both axes. Take $\mu$ as time. Use the rooted paths along the $\lambda$ links of the initial slice, first choosing the origin as root. Replace them by normalized noisy midpoint links on this crossing. These are untested slots for the [conditional bound (2)](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) with just the indicated $\nu$ slots tested. The second moment of the resulting scaled sum in each root direction is at most $k$, by the directional sub-Gaussian estimate. For each fixed $k$ the changes in the scaled sum vanish in $L^2$ as $b\to\infty$, by (3) of that bound, the product triangle inequality and the scaled face fourth moments. A different common root can be joined to the origin first, which leaves the norm unchanged, followed by the fixed path replacements of §2.

Thus the $L^2$ norm of the vector sum of these $k$ entries of $Z$ is at most $\sqrt{3k}$, and the same holds for $Z^0$ by contraction of the projection. The constant difference has norm at most $2\sqrt{3/k}$ by division by $k$. Sending $k$ to infinity gives $Z=Z^0$. This proves (1) including the convergence of moments by uniform integrability.

## 4. The real edge covariance

For the applications one can realize this limiting curl by three independent centered Gaussian one-forms of Fourier covariance
$$
               S(p)=(I-gg^*/\omega)/\omega,\qquad
        g_i=e^{ip_i}-1,\quad\omega=g^*g .
$$
The kernel is integrable at zero in four dimensions, hence defines finite covariances. Indeed $d_1^*d_1=\omega I-gg^*$ in these phases, so $d_1 S d_1^*$ is the orthogonal projection on the image of $d_1$ at each nonzero frequency. This identifies $\mathcal P$ by Fourier transform. A Gaussian here means a lattice field before taking any continuum limit.
