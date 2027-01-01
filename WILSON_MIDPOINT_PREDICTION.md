# Predicting from a spatial midpoint with just one remote cut

29 December 2026 · Conditional implications for review · [One crossing](WILSON_MIDPOINT_TRANSFER.md) · [Other test with two local pins](WILSON_BRIDGE_STIFFNESS.md)

## 1. One time window under the grid inputs

In the setting of [the pair prediction limit](WILSON_PAIR_CUT_FREQUENCIES.md#1-the-two-sets-of-spectral-weights), use the original Wilson cubes, $D$ ticks per unit, $PD$ ticks per period divisible by four. Retain its one-reference and grid assumptions. For the mass conclusion assume also the field, approximation, phase and reconstruction hypotheses of [the lifetime criterion](WILSON_ONE_LIFETIME_CRITERION.md#1-the-new-input). Write $X_j$ for the full spatial cut at tick $j$, and $I=X_{PD/2}$. Fix a nonempty open observation box with closure strictly in positive time and of bounded extent. Use $F$ any real reading with $|F|\le1$ supported in the box. For $0\le j\le D$ put
$$
       f_j=\mathbb E[F\mid X_{-j},I].
$$
For the crossing from $-j$ to $-j-1$ form $M_j$ in the common frame. Use a standard Gaussian $W$ independent of the field to set $Z_j=M_j+W/(2\sqrt b)$. Define
$$
 g_j(z,I)=\mathbb E[F\mid Z_j=z,I],\qquad
 G_j(m,I)=\mathbb E_{W'}\,g_j(m+W'/(2\sqrt b),I)
$$
with fresh standard noise. Only $G_j$ is differentiated. These definitions give the same $g_j,G_j$ as applying [the two projections](WILSON_MIDPOINT_TRANSFER.md#2-the-two-projections-and-the-sharp-constant) to $f_j$, since given $X_{-j},I$ the observation is separated from the crossing. Temporal gauge on the crossing and reflection of its orientation preserve the invariant predictions, as in [the strip calculation](WILSON_BRIDGE_STIFFNESS.md#2-the-accumulated-cost-has-no-mesh-factor).

For one $c>0$ put $q=(1+c/D)^{-2}$. A sufficient **open** test is
$$
 \boxed{\displaystyle
 \limsup_{P\to\infty}\limsup_{D\to\infty}
  \sup_F\sum_{j=0}^{D-1} (1-q)q^{D-1-j}
   \left[\mathbb E\operatorname{Var}(G_j(M_j,I)\mid I)
         -\frac{D}{2bc}\mathbb E|\nabla G_j(M_j,I)|^2\right]\le0 .} \tag{1}
$$
If it holds, the selected mass is at least $c$. It suffices to use just events for $F$, or one can test all bounded invariant smooth readings of $(M_j,I)$ separately at each position. No second nearby pin is used.

## 2. Isolating the static part

Set $U_j=\|f_j\|_2^2$ and $B=\|\mathbb E[F\mid I]\|_2^2$. Projection of $f_j$ onto $(X_{-j-1},I)$ gives $f_{j+1}$ exactly. The signed version of [the one-step inequality](WILSON_MIDPOINT_TRANSFER.md#2-the-two-projections-and-the-sharp-constant) with $\kappa=2bc/D$ gives, after telescoping,
$$
             U_D-B\le q^D(U_0-B)+\text{the sum in (1)}.             \tag{2}
$$
Now take a converging extraction of bounded readings with limiting reflected measure $\nu$. Write $C(t)=\int e^{-tE}d\nu(E)$. We have
$$
             U_0\to C(0),\qquad U_D\to C(2),\qquad
                                  \limsup B\le\nu(\{0\}).          \tag{3}
$$
For the first assertion reflect at 0 given both cuts. For any fixed integer $t>0$ the prediction from the antipodal pair $(X_{-tD},X_{PD/2-tD})$ has squared norm equal to the reflected pairing at lag $2t$. Adding $I$ gives no further information, by the separation of the arcs. Keeping only $(X_{-tD},I)$ gives an upper bound on $B$ no larger than this reflected pairing. Taking $t\to\infty$ **after** the two limits proves the last assertion. This step does not claim the remote cut captures the entire zero-energy part.

For the middle assertion fix $t=1$, put $L=X_{-D}$, $R=X_{PD/2-D}$ and let $F'$ be the mirror of $F$ in the plane at $L$. Write $c_D=\mathbb E[F F']\ge0$. The ring has **two different separations**. Given $(L,R)$ the readings come from independent identically distributed arcs after reflection, so both predictions have squared norm $c_D$. Given $(L,I)$ they are independent but the arcs have different lengths. Hence
$$
     c_D=\langle\mathbb E[F\mid L,I],\mathbb E[F'\mid L,I]\rangle .
$$
For the reflected reading on the shorter arc, adding $R$ to $(L,I)$ changes nothing. Thus
$$
   \|\mathbb E[F'\mid L,I]\|^2
      =c_D+\|\mathbb E[F'\mid L,R,I]-\mathbb E[F'\mid L,R]\|^2
      =c_D+o(1).                                                   \tag{4}
$$
For the last equality use [the conditional overlap bound](WILSON_PAIR_TRANSLATION.md#2-a-conditional-overlap-bound-at-fixed-spatial-spacing) with the antipodal pair $L,R$ **in reversed time**. The extra cut $I$ lies one unit before the far end of this reversed half. For the vector of $O(P^3)$ translated observations, the conditional information is $O(P^2)$ by [the two-pin estimate](WILSON_PAIR_TRANSLATION.md#3-how-much-conditioning-can-the-other-cut-add) with outer lengths $D,wD$, where $w$ is a fixed integer enclosing the translated support from $L$, and inner distance $PD/2-D-wD$. This is exactly the geometry required there and yields $O(P^{-1/2})$ in upper mesh limit for the squared error. On the original side $U_D\le c_D$ by first adding $R$. Cauchy–Schwarz now gives $c_D^2\le U_D(c_D+o(1))$, proving (3) including the case $c_D\to0$. This proof makes no assumption of an identity between forecasts with differently placed far ends.

Consequently (2) implies
$$
                 \int_{E>0}\big(e^{-2c}-e^{-2E}\big)\,d\nu(E)\ge0.
$$
The multiplier assigned zero at $E=0$ is upper semicontinuous in $e^{-E}$, and negative on $0<E<c$. [The primary approximation argument](WILSON_ONE_LIFETIME_CRITERION.md#3-passing-a-possibly-discontinuous-test-to-primary-words) passes this sign to the selected spectrum. Complex readings use the sum of the two real inequalities. For the event version a private vertex inside the unused margin of the box generates a uniform variable independent of the smaller reading and all crossing and pin data, by Haar invariance. Thus events realize the predictions of $(1+F)/2$ and constants disappear from both terms.

## 3. A variant without the grid estimate

Use the transfer and field inputs of [the pinned prediction argument](WILSON_PINNED_PREDICTION.md#1-four-cuts-on-the-original-periodic-wilson-cube). Retain the same opposite cut $I$, and test each fixed integer $k\ge1$ in turn. For the observation $F_k=\tau_k F$ shifted by $k$ physical units, start at tick $kD$ and move backwards one tick at a time **to zero**, keeping $I$ fixed. Use (1) with this observation, crossings from $kD-j$ to $kD-j-1$, and $D$ replaced by $kD$ in the **upper index and exponent only**, so $q$ is unchanged. Require a vanishing upper limit at each fixed $k$ and a common $c>0$.

Projection contracts the variance above the mean given $I$ to at most $q^{kD}+o(1)$. The final uncentered squared norm is the reflected pairing of $F$ at lag $2k$, by the exact antipodal positions. The squared mean given $I$ is bounded above by the pairing at $2k+2$, by adding the two antipodal cuts at ticks $-D,PD/2-D$. Hence for every fixed $k$ the limiting positive measure obeys
$$
                 \int e^{-2kE}(1-e^{-2E})\,d\nu(E)\le e^{-2kc}.
$$
A compact subinterval of $(0,c)$ with positive weight contradicts this as $k$ grows. Use the same primary passage, or [the difference test](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight), for the selected consequence. Thus the stronger family of static inputs suffices without the estimate (4). Both versions still require a Wilson bound uniform through refinement.
