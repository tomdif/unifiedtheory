# Two independently moving copies of one spectral point

26 December 2026 · Conditional proof for review · [Projected words and rotations](WILSON_INVARIANT_VACUA.md) · [Earlier occupation test](WILSON_OCCUPIED_MOMENTA.md#5-many-distinct-values-in-each-cell)

## 1. An addition rule with several vacua

Use the Euclidean point-word hypotheses, positive-time reconstruction and notation of [the projected word argument §§1–2](WILSON_INVARIANT_VACUA.md#1-a-projected-word). The normalized empty word is $\Omega$. Use symmetric bosonic products at distinct Euclidean points. Write $U(t,x)=e^{-tH+i\mathbf P\cdot x}$, $t\ge0$, and $h(L)$ for the projection of a translated word onto zero energy. In particular $h$ is invariant under translations and proper Euclidean rotations with labels transformed. Let $D$ be a positive contraction commuting with translations and boosts and satisfying
$$
     \langle [F],D[G]\rangle=\langle\Omega,D h((\theta F)G)\rangle     \tag{1}
$$
for all positive point words. This holds for $I$ and for every operator from [weighting the thermal columns](WILSON_INVARIANT_VACUA.md#3-arbitrary-weights-on-transfer-columns). Indeed in the weighted case the form on composites depends only on the projected word. Translate the composite into positive time and use the identity in the first slot, then use commutation with the zero-energy projection. The extension to all positive placements is by continuity.

Let $\mathcal P$ be the joint spectral resolution of $(H,\mathbf P)$, and $\Sigma_D$ the support of the positive operator-valued measure $D\mathcal P$. Equivalently, a neighborhood is absent if its projection is killed by $D$. We write $\mu(p)=\sqrt{p_0^2-|\mathbf p|^2}$ in the closed future cone.

**Theorem.** For each $p\in\Sigma_D$ and any two proper orthochronous Lorentz transformations,
$$
                       \Lambda_1 p+\Lambda_2 p\in\Sigma_D .            \tag{2}
$$
In particular, if $p\ne0$, every future timelike shell of mass $M>2\mu(p)$ belongs to $\Sigma_D$. Use two momenta on the orbit of $p$ with opposite spatial parts of magnitude $\sqrt{M^2/4-\mu(p)^2}$ and energy $M/2$, then apply a common boost. This works also for $\mu(p)=0$.

There is no assumption of a unique vacuum, clustering, bounded local real-time operators or a factor decomposition. Distinct spectral points might reside in disjoint components. We only assert addition after independently moving two copies of the **same** point. This is sufficient for the many-energy test.

## 2. Sending a pair of Euclidean words to spatial infinity

Put $S_D(L)=\langle\Omega,D h(L)\rangle$. For words $J,L$ and a unit spatial vector $e$,
$$
         \lim_{R\to\infty}S_D(J\,\tau_{Re}L)
                          =\langle h(\theta J),D h(L)\rangle.          \tag{3}
$$
To prove it, rotate the separation into the positive time direction. The whole scalar is invariant since $h$ is invariant. Translate one finite word into negative time and the other into positive time, leaving a growing time gap. By (1) and the spectral theorem the limit is the projected pairing in that orientation. The projected words are individually rotation invariant, including $h(\theta J)$ since conjugating a proper rotation by the reflection gives a proper rotation.

On symbols $F\otimes G$ for positive-time words define a form by
$$
 \begin{aligned}
    \langle F\otimes G,F'\otimes G'\rangle_*
       &=\lim_{R\to\infty}\langle [F\,\tau_{Re}G],
                                          D[F'\,\tau_{Re}G']\rangle\\
       &=\langle h((\theta F')F),D h((\theta G)G')\rangle.             \tag{4}
 \end{aligned}
$$
In the second line use (3) with $J=(\theta F)F'$. The order on the left inside $h$ is essential. For finite linear combinations these limits are simultaneous at all sufficiently large $R$ before taking the limit, with no coincident points. Thus the form is positive. Quotient its null space and complete to a Hilbert space $\mathcal K$. The symbols do not presuppose any tensor product factorization of the physical Hilbert space. Smoothness under small changes of placements follows from (4) and the projected word norm kernels.

Independent spatial translations on the two symbols preserve (4) and are strongly continuous unitaries. Each positive-time translation $T_i(t)$ on one symbol is symmetric by translation invariance of $h$. It is well defined on the quotient by symmetry. To prove the contraction bound, write
$$
           w_F(t)=h((\theta F)\tau_{t,0}F).
$$
For $L=(\theta F)\tau_{t,0} F$ one has $h(\theta L)=h(L)$ by a time translation. By (3) with $D=I$,
$$
        \|w_F(t)\|^2
         =\lim_{R\to\infty}\langle[F\,\tau_{Re}F],
                                   e^{-tH}[F\,\tau_{Re}F]\rangle
         \le \|w_F(0)\|^2 .                                           \tag{5}
$$
Consequently $\|T_i(t)v\|_*$ is bounded over $t\ge0$ for every finite sum $v$, by (4), (5) and the triangle inequality. Symmetry gives $\|T_i(t)v\|_*^2\le\|v\|_*\|T_i(2t)v\|_*$. Iteration gives the contraction bound. Strong continuity follows from the form, first on finite sums. The resulting two time semigroups and spatial groups commute, with nonnegative time generators $H_1,H_2$. Write $\mathbf P_1,\mathbf P_2$ for their momenta and $\mathcal P_*$ for the joint spectral resolution of the eight generators.

## 3. Independent boosts and the cone

Each symbol can be rotated in its own time-space plane at small angles retaining positivity. The form of two such rotations on that symbol depends only on the **sum** of the two angles. This follows from (4) by the invariance of $h$ on that composite and $\theta R_r=R_{-r}\theta$. The vector on a real angle interval is smooth by the mixed-difference norm argument for (4). Thus the analytic-vector proof in [§2 of the rotation argument](WILSON_INVARIANT_VACUA.md#2-the-rotations-on-the-unprojected-vectors) applies: the squared norms of the $n$th derivatives are the nonnegative derivatives of order $2n$ of the scalar function at twice the angle. Taylor bounds at the two ends of a small interval give a fixed analytic radius that persists up the imaginary axis. Simultaneous imaginary shifts preserve the scalar product. Hence imaginary rotation gives a unitary group for each symbol separately. It commutes with translations on the other symbol by the real identities and continuation.

Here is a way to obtain covariance **before** knowing the individual cone bounds. For one symbol use $H',P'$ for its generators, a unit spatial direction $a$ and $V_y$ for the continued rotation. Let $E_C$ be the joint projection for these generators onto any compact set $C$. For $t>0$ apply $E_C$ on the left of the identity rotating a translated symbol by a small real angle $r$. On the right the translated rotated symbol is multiplied by
$$
  E_C\exp\big(-(t\cos r-x_a\sin r)H'
       +i(x_a\cos r+t\sin r)P'_a+i x_\perp\cdot P'_\perp\big).
$$
This multiplier is entire in $r$ as a bounded operator on each compact spectral window. Continue the vector identity to $r=iy$. By density it gives
$$
 E_C V_y U'(t,x)V_y^*
    = E_C\exp\big(-t(H'\cosh y+P'_a\sinh y)
                 +i x_a(P'_a\cosh y+H'\sinh y)+i x_\perp\cdot P'_\perp\big).
$$
The left norm is at most one for every $C$. Thus the support satisfies $p_0\cosh y+p_a\sinh y\ge0$ for all $a,y$. This proves the future cone bound. Exhaust the spectrum by compact sets to obtain the unrestricted boost identity. Uniqueness of joint transforms gives covariance, and the two boosts act on separate spectral coordinates. In particular the support of $\mathcal P_*$ is invariant under independent Lorentz transformations. Spatial rotations can also be made directly in (4).

## 4. The diagonal and the repeated point

Put $\Sigma_*=\operatorname{supp}\mathcal P_*$. We need the following two inclusions:
$$
      (p,q)\in\Sigma_*\ \Longrightarrow\ p+q\in\Sigma_D,\qquad
            p\in\Sigma_D\ \Longrightarrow\ (p,p)\in\Sigma_* .         \tag{6}
$$
On the future cone the linear span of $e^{-t p_0+i x\cdot\mathbf p}$ for $t>0$ and all real $x$ is uniformly dense in the continuous functions vanishing at infinity. It is a self-adjoint algebra separating points and nowhere simultaneously zero. These functions vanish at infinity by the cone bound.

For the first inclusion, realize any finite sum $v$ as $v_R$ in the ordinary space by separating the two symbols as in (4). The $D$-norms of $v_R$ are bounded as $R\to\infty$. Translation of both symbols together is ordinary translation of $v_R$. Thus for every continuous function $\psi$ vanishing at infinity on the cone,
$$
      \langle v,\psi(p+q)v\rangle_*
        =\lim_{R\to\infty}\langle v_R,D\psi(H,\mathbf P)v_R\rangle ,
$$
first on the indicated algebra and then by the uniform bound. Here and below expressions in $p,q$ on $\mathcal K$ use joint functional calculus. Take $\psi$ supported off $\Sigma_D$ and use density of the finite sums. This gives the first inclusion.

For the second, let $d=\langle\Omega,D\Omega\rangle$. By (1), $d=0$ implies $D=0$ by positivity and density. Otherwise for every positive word combination $F$,
$$
 \|F\otimes F\|_*^2=\langle w_F(0),D w_F(0)\rangle
       \ge \frac{\langle [F],D[F]\rangle^2}{d}.                      \tag{7}
$$
Indeed apply Cauchy-Schwarz in the positive form of $D$ with $\Omega$, using (1). Replace $F$ by any finite linear combination of its translates with positive time shifts. By the same uniform approximation this gives
$$
   \|\psi(p)\psi(q)(F\otimes F)\|_*^2
       \ge d^{-1}\|D^{1/2}\psi(H,\mathbf P)[F]\|^4
$$
for every continuous $\psi$ vanishing at infinity. Given $p\in\Sigma_D$ and any neighborhood $O$ of $p$, choose $\psi$ supported in $O$ and $F$ with right side positive. This is possible by the definition of support and density. Hence $\mathcal P_*(O\times O)\ne0$. Shrinking $O$ proves the second inclusion.

Now move the two spectral coordinates independently by §3 before applying the first inclusion of (6). This proves (2). No estimate on the actual location of the first positive spectral point follows from this addition rule alone.

