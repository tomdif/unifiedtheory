# The entire lower mass shell in a scaling limit

29 December 2026 · Proof for review · [What is being scaled](WILSON_CLOCK_CONE_LIMITS.md) · [Change of clock](WILSON_TWISTED_PLANE_MASS.md) · [Implications for a gap](WILSON_LATTICE_DISPERSION.md)

## 1. Statement

Take the closed union of limiting spectral supports defined [here](WILSON_CLOCK_CONE_LIMITS.md#1-measures-and-assumptions) for an allowed family of local marks. The lattice laws have the specified axial and diagonal reflection symmetries and positivity. These hypotheses are available for the stated periodic Wilson Gibbs laws. There is no assumption of a continuum rotation group, covariant particle states or a spectral density.

Suppose the union has some finite positive energy and let
$$
       m=\inf\{\mathcal E:(\mathcal E,P)\in\mathcal S_t^+\}.
$$
Then the following two assertions hold:
$$
 \boxed{\begin{aligned}
     \mathcal E^2&\ge m^2+|P|^2 &&\text{throughout }\mathcal S_t^+,\\
     (\sqrt{m^2+|P|^2},P)&\in\mathcal S_t^+
                      &&\text{for every }P\text{ with }m^2+|P|^2>0 .
 \end{aligned}}                                                     \tag{1}
$$
Thus a mass inferred from the **support threshold** at any one nonzero momentum is exactly $m$. In particular, if a single point $(|P|,P)$ at nonzero momentum is missing from this closed support, $m>0$. Conversely any $m>0$ excludes every such point. Neither a pole nor nonzero measure *on* the shell is claimed. A continuous spectrum starting at the shell suffices. An extra sector at zero energy is allowed in this theorem.

## 2. Keeping two spectator momenta fixed

Fix a spatial axis $x$, diagonal $d=t+x$ and an exact spectator momentum $p_\perp$ on the two remaining axes. Use the positive parts of the supports only. Write the axial variables as $(E,p)$ for $(\mathcal E_t,P(x))$ and the diagonal ones as $(D,q)$ for $(\mathcal E_d,P'(t-x))$. Here $D$ is the scaled diagonal energy, not the number of lattice steps. A nonempty slice on one side has a nonempty slice on the other by [the representation (1)](WILSON_TWISTED_PLANE_MASS.md#1-a-positive-representation-on-a-fixed-spectator-slice). Denote the energy infima on these slices by $m_t,m_d$.

For any axial point the input in [the integrated bound (2)](WILSON_TWISTED_PLANE_MASS.md#2-an-integrated-bound-on-the-mass) is $(X,Y)=(D,q)$ with output $V=E-ip$. For a diagonal point the input is $(X,Y)=(2E,2p)$ with output $V=D-iq$. First we give the lower bounds with the **infimum of energy**, as opposed to an infimum of $X^2-Y^2$. Using the first moment and (2) alone would not directly give these bounds.

Suppose the other clock on the exact positive slice has $X\ge A>0$. Use the analytic function
$$
                  G_s(v)=\cosh(s\arccos(v/A)),\qquad s>0 .
$$
Use the inverse cosine with real part in $[0,\pi/2]$ on the closed right half-plane. At $v/A$ real greater than one the two branches differ by sign. The even cosh gives analytic continuation across this ray and through $v/A=1$ by the local square-root expansion. Equivalently $\cos(\theta+i u)$ with $0\le\theta\le\pi/2$ parametrizes this half-plane, with the two values at $\theta=0$ identified. We have $|G_s(X)|\le1$ and $|G_s(iY)|\le e^{s\pi/2}$. To get the **product** estimate we use the localized powers identity [in the proof of (3)](WILSON_CLOCK_CONE_LIMITS.md#2-an-inequality-on-the-actual-limiting-supports), testing powers of $P(v)=vG_s(v)/(1+v)$. This also handles exact spectators.

Indeed, at fixed $s$ use open spectator balls of radius tending to zero and the identity with the zero atoms removed. We have
$$
         |P(V)|^2\le e^{s\pi/2}
             \sup_{\text{input in the ball}}|P(X)| .
$$
The limiting supremum is at most one. For $X\ge A$ this is immediate. Any violating sequence with $X<A$ has a subsequence converging in $[0,A]$. At zero $P$ vanishes. At a positive limit the spectator restriction becomes exact, since $|Y|\le X$ gives compactness and the support is closed at positive energy. Thus the limit is at least $A$. This verifies the assertion even if there is weight collapsing to zero as the spectator tends to zero. Since $V\ne0$, letting $s\to\infty$ and using $|\cosh(\xi+i\eta)|\ge|\sinh\xi|$ gives $\theta=\Re\arccos(V/A)\le\pi/4$. Consequently
$$
             \Re V^2=A^2(1+\cos(2\theta)\cosh(2u))/2\ge A^2/2 .
$$
At $A=0$ the same conclusion follows from the component cones. Applying the two rows gives
$$
         E^2-p^2\ge m_d^2/2,\qquad D^2-q^2\ge 2m_t^2 .
$$
Taking infima of energies squared forces $m_d^2=2m_t^2$. Thus
$$
           E^2-p^2\ge m_t^2,\qquad D^2-q^2\ge m_d^2.               \tag{2}
$$

## 3. Equality fills a whole line of momenta

Suppose first that $m_t>0$. The diagonal slice has a point with $D=m_d$ by closedness and the bound $|q|\le D$. At this point $q=0$ by (2). Apply the probability representation of this diagonal point by the axial slice. The inequality for the same law is
$$
         4m_t^2\le\int 4(E^2-p^2)\,d\lambda
                                   \le 2m_d^2=4m_t^2 .
$$
So the representing probability is concentrated on $E^2-p^2=m_t^2$. Since $X=2E\ge2m_t>0$, [the real analytic marginal](WILSON_TWISTED_PLANE_MASS.md#3-a-first-moment-and-an-odd-part) gives positive weight to **every** nonempty open interval of $Y=2p$. By closedness the axial slice contains
$$
           (\sqrt{m_t^2+p^2},p)\quad\text{for every real }p.       \tag{3}
$$
The other direction gives the corresponding assertion in the diagonal clock. No choice of conditional density of the physical states at an individual momentum was made.


## 4. If the bottom is zero

Work on the same nonempty slices with $m_t=m_d=0$. Define
$$
    k_t=\lim_{r\downarrow0}\sup_{0<E<r}|p|/E,\qquad
    k_d=\lim_{r\downarrow0}\sup_{0<D<r}|q|/D .
$$
Both lie in $[0,1]$. In either row denote these numbers by $k_c$ for the output and $k_{\rm in}$ for the input. We claim
$$
                    1-k_c^2\ge 2(1-k_{\rm in}^2).                  \tag{4}
$$
It suffices to consider $k_{\rm in}<1$. Fix $k_{\rm in}<k<1$ and $H>0$ so small that $|Y|\le k X$ for $X\le H$. The representation at $V=a+ib$ and [its moments (2)–(3)](WILSON_TWISTED_PLANE_MASS.md#2-an-integrated-bound-on-the-mass) give
$$
 \begin{aligned}
     2(a^2-b^2)&\ge(1-k^2)\int_{X\le H}X^2\,d\lambda\\
          &\ge(1-k^2)\left(2a-12a^{3/2}/\sqrt H\right)_+^2.
 \end{aligned}
$$
Use Cauchy–Schwarz for a subprobability and bound the missing first moment by $H^{-1/2}\int X^{3/2}d\lambda$. Divide by $2a^2$, take a sequence with $a\to0$, $|b|/a\to k_c$ and then $k\downarrow k_{\rm in}$. This proves (4). Using both rows shows that both $k$'s equal one.

Take diagonal points $V=a+ib$ with $a\downarrow0$ and $|b|/a\to1$. For any fixed compact interval $I\subset(0,\infty)$ of positive length, [the odd part (5)](WILSON_TWISTED_PLANE_MASS.md#3-a-first-moment-and-an-odd-part) gives
$$
  \lambda\{|Y|\in I\}\ge c_I a|b|,\qquad
        \int(X^2-Y^2)\,d\lambda\le2(a^2-b^2)=o(a^2).
$$
Thus the infimum of $X^2-Y^2$ at $|Y|\in I$ on the axial slice is zero. Here $X=2E,Y=2p$. Shrinking the interval to any prescribed positive $2|p|$ and using closedness gives $(|p|,p)$ for at least one sign. Axial spatial reflection, preserving the spectator momenta and allowed family, gives both signs. This proves (3) for $m_t=0$, $p\ne0$. Interchanging the two clocks gives the diagonal conclusion too, using the reflection exchanging $t$ and $x$ for the sign.

## 5. From lines to all three spatial components

To get the first part of (1), start with $E^2\ge m^2$. For each successive axis keep the other two momenta fixed at an actual point. All terms already acquired depend on spectators alone. Apply (2) to add the square of the new component, since $m_t^2$ on this slice is at least the sum already acquired. Three steps prove the bound.

If $m>0$, compactness and the bound give the rest point $(m,0)$. Apply (3) in the first axis with the other two momenta zero. At any point so obtained the next slice has energy infimum exactly the energy of this point, by the lower bound just proved and the fact that its second momentum is zero. Apply (3) again, then repeat with the last axis. This fills the whole shell.

If $m=0$, take positive-energy axial points tending to the origin. Use (3) along any chosen first axis at their respective spectator momenta. The corresponding $m_t$ tend to zero. Fix any nonzero value for that first momentum. The resulting points approach a positive-energy point on its light ray. That point belongs to the support, and the other two directions can now be filled as before, with strictly positive slice minima. Every nonzero target momentum has at least one nonzero component to choose first. This proves (1).

## 6. Scope of the conclusion

The theorem identifies the lower edge of the union of the surviving spectra. It does not assert that $m>0$ for the Wilson theory on a given sequence of spacings. For example a free massless field has the permitted lightlike edge. An actual strict lower bound in one momentum channel is still needed. The choice of family also matters. Closure under the stated translations and reflections allows the mixed limits to be controlled by positive measures in the same family. Applying the result to a smaller family alone says nothing about an orthogonal sector that the chosen family cannot create. A claim about a reconstructed theory requires that the tested vectors are dense there and that the invariant component, normalization and continuum construction have been handled.

