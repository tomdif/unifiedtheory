# The layer between two Wilson block conventions

28 December 2026 (New York) · Proof for review · [Relative frames](WILSON_COMPATIBLE_WILSON_FRAMES.md) · [Observation law](WILSON_STARTING_LINK_OBSERVATION.md)

## 1. A pinned tangential layer

Use a four-dimensional homogeneous periodic $SU(2)$ Wilson law with $B=\sqrt b$, $B\le m-1$, $m\le B^{1+1/2000}$ and periods greater than $400m$. Write
$$
 \begin{aligned}
   I&=\{1,\ldots,m\}^4,\qquad I_-=\{2,\ldots,m\}^4,\\
   \Omega&=\{0,\ldots,m+1\}^4,\qquad \Omega_-=\{1,\ldots,m+1\}^4.
 \end{aligned}
$$
Let $F$ and $F_-$ be the links touching $I$ and $I_-$ respectively. Write $U$ for the positively oriented links **starting** in $I$. We have
$$
                 F_-\subset U\subset F,\qquad T=U\setminus F_- .
$$
A link $e=(x,k)$ belongs to $T$ exactly when $x\in I$ and at least one coordinate $x_j=1$ with $j\ne k$. Indeed when all transverse coordinates exceed one, either $x$ is in $I_-$ or the head is. Every link of $T$ is tangential on the boundary of $\Omega_-$. For each such transverse coordinate equal to one, the plaquette with vertices
$$
                      x,\quad x+\hat k,\quad
                   x+\hat k-\hat j,\quad x-\hat j
$$
contains $e$ and three links off $U$, since the three other positive links all start at coordinate $j=0$. Call these faces the pins, and let $p_e\in\{1,2,3\}$ be their count at $e$.

All faces meeting $U$ are either in $\Omega_-$ or are these pins. Indeed all faces meeting $F_-$ are in $\Omega_-$, and to leave $\Omega_-$ from a link of $T$ the transverse step must take a coordinate equal to one down to zero. The pins are distinct since each has just one link from $U$. We retain all faces in $\Omega_-$, including those meeting only tangential links there. Some contribute constants.

The same construction works for
$$
                    U'=F_-\cup T',\qquad T'\subset T                 \tag{1}
$$
with any deterministic subset. Use the above pins for $e\in T'$ and absorb any other pins into exterior constants. We give the proof simultaneously, writing $U',T'$ even when no links are omitted.

## 2. Boundary frames depending only on the exterior of $U'$

Write $h=B^{-1}$, $A=B^{10^{-9}}$, $\beta=5/8$, $M=B^{1/5000}$. Use the [exterior choice on $\partial\Omega$](WILSON_COMPATIBLE_WILSON_FRAMES.md#1-an-exterior-only-choice) from the links off $F$. At a boundary vertex $x\in\partial\Omega_-$ already on $\partial\Omega$ keep this choice. At every other such $x$ choose the least $j$ with $x_j=1$. For the positive incoming link $e_x=(x-\hat j,j)$ set
$$
                    g_x=g_{x-\hat j}U_{e_x}.
$$
The incoming link is off $U$ and therefore off $U'$. This prescription uses only the exterior of $U'$ and puts the chosen incoming links at identity.

Except for probability $O(B^{-\infty})$ in the full law, the following facts hold together.

* The chosen gauges admit an interior extension with straight paths in $\Omega_-$ bounded by $C h A r^\beta$ in distance of the product from one, for paths of length $r$.
* All fixed links of the pins in these frames are within $C h A$ of identity.
* All tangential scaled principal logs $Y$ of $\Omega_-$, including the coordinates on $T'$, have $[Y]_\beta\le C A$.

Indeed use the extension on $\Omega$ of the exterior-only frames given by the path estimate there. The new choices change a vertex rotation by at most $C h A$, since in that extension the incoming link has this bound from identity. Products change only at endpoints, giving the first and second assertions. Use [the dyadic logarithm estimate](WILSON_COMPATIBLE_WILSON_FRAMES.md#2-scaled-logarithms) for the third. This proof changes no frame at the common upper corner.

Fix any measurable interior extension of the boundary gauges to express the original data. At fixed exterior these rotations are fixed isometries. We may also use interior gauge transformations at $I_-$ without changing the pins or tangential links. For the relative logs $X$ of $F_-$ use the [same Coulomb section](WILSON_RELATIVE_COULOMB_SLICE.md) at side $m-1$ with these boundary values. The proof of [the entry estimate (3)](WILSON_COMPATIBLE_WILSON_FRAMES.md#3-solving-the-relative-coulomb-condition) applies to the first assertion and gives
$$
        d_0^*X=0,\qquad [X]_\beta\le C_* A\log(2m)
$$
on the same event. The section and its uniqueness on $[X]_\beta\le M$ are independent of the actual values of the tangential links in the chosen frames. In particular they depend on the free $F_-$ input and the exterior of $U'$ alone.

## 3. A product domain at fixed exterior

Use $R_e=B\log(g_x U_e g_y^{-1})$ on $T'$ in the principal chart, and write $Y(R)$ for the full tangential list of $\Omega_-$ with these entries and the other, fixed, tangential logs. Choose an absolute $C_0$ greater than twice the constant from §2 for this list and for the unscaled pin bound. Work on
$$
      \mathcal D=\{X\in\mathcal H:[X]_\beta\le M\},\qquad
      \mathcal R=\{R:[Y(R)]_\beta\le C_0 A\},\qquad
                   \mathcal H=\ker d_0^*\text{ on }F_- .
$$
The second condition is convex, since $Y(R)$ is affine in the real coordinates. Declare exteriors unsuccessful if the outer boundary choice fails, any required fixed logs or the pin bound with $C_0$ fail, or $\mathcal R$ has no interior in its coordinates. In zero dimension use the one-point space. Otherwise the two sets are compact convex bodies. All conditions are measurable by finite inequalities in continuous coordinates, with measurable boundary choices. In particular a point strictly satisfying the segment bounds for $Y(R)$ gives interior. Both principal charts are valid on these sets for large $B$.

The joint probability of unsuccessful exteriors or failure of the product section is $O(B^{-\infty})$ by §2. In fact the bounds there hold with the smaller stated allowances outside an event of that size. There is no assertion for arbitrary atypical boundary data.

