# One common zero of local energy densities suffices

27 December 2026 (New York) · Proof for review · [Rotation identity and density](WILSON_ROTATION_DENSITY.md) · [From a box to the selected theory](WILSON_THREE_PROBABILITIES.md) · [Continuum inputs](WILSON_SELECTED_HOLE.md)

## 1. Statement

Take the four-dimensional unselected OS hierarchy, word domain and Euclidean rotation and derivative laws of the [density proof](WILSON_ROTATION_DENSITY.md). Fix a nonempty open box $B$ with compact closure in positive time. Use **all** nonempty primary words $A$ with points in $B$ and strictly ordered times. For $M>0$ consider any one of the following hypotheses, the same choice for all those words.

1. $\rho_A(M)=0$.
2. For one fixed spatial direction $i$, $\rho_{P_i A}(M)=0$.
3. For one fixed spatial direction $i$, the energy density of the mixed measure $\langle A,\Pi(dE)P_i B'\rangle$ vanishes at $M$ for every pair $A,B'$ of the words.

The densities take their continuous representatives on the open positive axis. In the second test $iP_i A$ (with the initial $i$ here meaning the imaginary unit) is just the common spatial derivative. It is a sum of derivative insertions available on the same domain. Each of the three hypotheses implies
$$
      \boxed{\quad \mu_A((0,M])=0\qquad\text{for every such }A.\quad} \tag{1}
$$
Under the phase, contour and relativistic realization inputs of [the selected-spectrum argument](WILSON_SELECTED_HOLE.md), the selected Wightman mass gap is therefore at least $M$. The converse from (1) to each **unselected** test follows by continuity, Cauchy–Schwarz and the fact that the derivative words use the same placements. No converse from a single selected phase to all unselected words is needed.

In particular a common zero at **one** positive energy, on a box of arbitrarily small fixed size, would suffice. We do not have such a zero for the Wilson hierarchy. The result does not claim a gap from any finite list of channels, from a small strictly positive density, or from zeros at different energies for different words.

## 2. Removing the boundary term at the cutoff

Write $P$ for the spatial momentum in the fixed direction and $K$ for the corresponding Euclidean rotation derivative. Let $D=\mathbf1_{[0,M]}(H)$. Denote
$$
       G_{A,B'}(t,x)=\langle A,D e^{-tH+i xP}B'\rangle ,
                              \qquad(t,x)\in\mathbb R^2 .
$$
This uses the bounded multiplier with the cutoff, also for **negative real** $t$. Spatial displacements may be arbitrary. We claim
$$
  -G_{K A,B'}+G_{A,K B'}-x\,\partial_t G_{A,B'}
                                +t\,\partial_x G_{A,B'}=0 .        \tag{2}
$$
For hypotheses 1 and 2 use (3) of the [density proof](WILSON_ROTATION_DENSITY.md#2-the-infinitesimal-identity-on-the-word-domain) with
$$
      F(E,p)=\chi_\epsilon(E)e^{-tE+i xp_i}.
$$
Here $\chi_\epsilon=1$ up to $M$, decreases smoothly to zero on $(M,M+\epsilon)$, is zero from there on and has derivative bounded by $C/\epsilon$. These functions are admissible for each fixed $t$ of either sign. The only extra term is
$$
    \int \chi'_\epsilon(E)\,e^{-tE+i xp_i}\,p_i\,d\nu_{A,B'} .
                                                                    \tag{3}
$$
For $I=(M,M+\epsilon)$ its absolute value is at most
$$
    \frac{C_t}\epsilon\sqrt{\mu_A(I)\mu_{P B'}(I)}.
$$
Both factors under the square root are $O(\epsilon)$ by continuity and at least one is $o(\epsilon)$. No assumption of a uniform rate over words is used. All other terms converge by bounded energy support and finite spatial moments. The sign in (2) uses the rotation $R_\theta(t,x)=(t\cos\theta-x\sin\theta,t\sin\theta+x\cos\theta)$.

For hypothesis 3 use linearity to take $A=P B'$ in that hypothesis. It is a finite linear combination of allowed words. This gives hypothesis 2. Also 1 implies 2 directly by the derivative insertion rule and Cauchy–Schwarz. In particular these tests are equivalent under the stated hypotheses.

## 3. Rotation followed by the reverse comparison

For every word $A$ choose $\theta\ne0$ so small that $|\theta|<\pi/4$ and the rotated words $A_\alpha$ have placements still in $B$ and in the same strict time order for $|\alpha|\le 2|\theta|$. The labels rotate along with the points. Use (2) at each intermediate placement. The derivative of
$$
       G_{A_{-\alpha},A_\alpha}(R_\alpha(t,x))
$$
with respect to $\alpha$ vanishes identically, by the group law for the labels and the ordinary chain rule. The differentiations are legitimate in Hilbert norm for the vectors, and in the spatial coordinate by their finite moments. For a time derivative the energy is bounded on the cutoff. Thus for every $s>0$ and $c=\cos\theta$,
$$
     \int_{[0,M]} e^{sE}\,d\mu_A(E)
      =G_{A_{-\theta},A_\theta}(-s c,-s\sin\theta).                \tag{4}
$$
Only the **placements of the original words** and their small rotations need to stay in $B$. The displacement argument in (2) is a spectral multiplier. In particular there is no Euclidean point correlation outside its domain of time ordering in (4).

Let $e(A)$ be the upper end of the support of $\mu_A|_{[0,M]}$, with value zero for the zero restriction. The right side of (4) has absolute value at most
$$
             \|A_{-\theta}\|\,\|A_\theta\| e^{s c\, e(A_\theta)}.
$$
Indeed the cutoff on the ket can also cut at $e(A_\theta)$, and the spatial translation is unitary and commutes with it. On the left any positive mass above $b$ gives a lower bound of a positive constant times $e^{sb}$. Sending $s$ to infinity proves $e(A)\le c\,e(A_\theta)$, including the case of a vanishing restriction. Apply the same comparison to $A_\theta$ with angle $-\theta$. The other rotated word is now $A_{2\theta}$ and the ket is $A$. Thus
$$
              e(A)\le c\, e(A_\theta)\le c^2 e(A).
$$
Since $0<c<1$ and $e(A)\le M$, this forces $e(A)=0$. The comparison needs the support of just the ket each time. Replacing it by a supremum over all nearby words would lose the argument since admissible angles need not be uniform. This proves (1).

## 4. Passing to the selected theory and countable tests

For each word in the box, the phase argument of [the selected-spectrum proof](WILSON_SELECTED_HOLE.md#2-from-the-mixture-to-every-character) gives absence of $(0,M)$ at every phase, using the full support of the phase measure and weak continuity of the energy measures after the change to $e^{-E}$. One does not need continuity of their densities in the phase variable. Then apply [the spatial and temporal continuation](WILSON_THREE_PROBABILITIES.md#5-why-one-spatial-box-is-enough). It turns the local absence into vanishing of every smooth energy filter supported in $(0,M)$ on the entire selected Hilbert space. This is where the selected Wightman covariance, forward spectrum, cyclicity and contour assumptions enter. A spectral threshold exactly at $M$ is allowed.

To reduce to a countable set in hypothesis 1 it suffices to choose rational placements and a countable spanning set of labels at every weight, in the finite-dimensional setting above. Indeed, the square root of the density at $M$ is a seminorm on the word span by polarization, and
$$
    |\sqrt{\rho_A(M)}-\sqrt{\rho_C(M)}|
                \le M^{-1/2}\left(\sum_i\|K_i(A-C)\|^2\right)^{1/2}.
                                                                    \tag{5}
$$
This follows from (2) of the density proof. The right side tends to zero when the placements and finite-dimensional labels of $C$ approach those of $A$ with fixed length and strict order. This follows from smooth separated kernels and the formula for the rotation derivative. Multilinearity and positivity cover all finite linear combinations. One can impose hypothesis 2 on a countable list by the same reasoning for the derivative insertions.

The common zero property tests the density at a **specified** positive energy. The subscript $M$ is independent of the point word, the phase and the field degree. In particular, the failure of a selected gap of size $M$ forces strictly positive unselected density there in at least one rational local word, in every such box.

