# Which states a translated reflection can see on the doubled cut

29 December 2026 · Finite Wilson identity for review · [First folded reading](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient) · [Rank test](WILSON_SELECTED_SCREW.md)

## 1. The spatial quotient

Take periods in ticks. Use $x$ as time, of length $t$, reflect the even period $s$ in $y$ by a site reflection, and translate the transverse two-torus $z=(u,v)$ by a lattice vector $a$ at this time closing. Write $K(t,s;a)$ for the ordinary $SU(2)$ Wilson trace with this closing and projection onto all electric center invariants. Use common volume subtractions or none. Choose the displacement convention in which a forward time seam sends $(y,z)$ to $(-y,z+a)$.

On the folded spatial cut $D$ take $2t$ layers in $x$ with a jump by $a$ after each of the two strips of length $t$. In continuous cover coordinates the period generator can be taken as $(2t,-2a)$, with ordinary transverse periods. The operation $J$ pairing the strips is translation by $(t,-a)$ in those coordinates. In strip labels it exchanges the sheets, fixing the local coordinates. The quotient $C=D/J$ has $t$ layers and the same jump by $a$ at the join. Denote the cover by $\pi:D\to C$. Choose periods large enough for the usual cubical plaquettes.

Let $S_D$ be the ordinary positive Wilson transfer on $D$, with the same scalar normalization per site. In particular there are no spatial sign defects on this cut. Then
$$
        K(t,s;a)=\sum_\ell b_\ell\lambda_\ell^{s/2},
                       \qquad b_\ell\ge0 ,                         \tag{1}
$$
where $b_\ell$ are independent of $s$ and the eigenvalues of $S_D$ may be restricted to

* the electric-neutral space,
* invariance under all translations of $D$,
* even parity under simultaneous inversion of all three coordinates on $D$.

The same list works for every choice of the two transverse electric bits. A different sign convention for the period generator gives a unitarily equivalent cut by transverse reflection. All these assertions are at a fixed regulator.

## 2. Eliminating the join signs

Fold the original field onto $0\le y\le s/2$ by using the sheets $y=w,-w$. This gives the [positive folded kernel](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient), with each fixed tangential wall duplicated, including the links going through the joins. Normal links are reversed on the second sheet. The price of a fixed tangential face is split equally on its two copies. Other faces occur once. It remains to check what happens to the center signs when the two joins *translate*.

Choose the two transverse bits and represent them by a flat sign cochain $\eta$ on the transverse torus. Take the original temporal twists on the **arrival** edges. On $C$ extend $\eta$ to a flat cochain $\lambda$ by using $\eta$ in every transverse layer, $+1$ on the interior $x$ links and $w(z)$ on the joining $x$ link based at $z$, with
$$
               w(z)w(z+e)=\eta(z,e)\eta(z+a,e).
$$
Such $w$ exists because translation preserves the two transverse holonomies. This equation is precisely join flatness. Put $\lambda'=\pi^*\lambda$ on $D$.

Multiply each positively oriented tangential link based on the **second** strip by $\lambda'$ of that link, leaving the first strip and the normal links alone. Use the reversed prescription for negative orientations. At a crossing from first to second the plaquette sign introduced is $\eta(z+a,e)$. At the crossing from second to first it is
$$
                    w(z)w(z+e)\eta(z,e)=\eta(z+a,e).
$$
Thus the two arrival signs cancel. Interior plaquettes are unchanged, as are the normal plaquettes since the substitution is repeated on every $y$ wall. This gives the ordinary transfer. At either endpoint the new paired wall law is one independent Haar variable per link pair with
$$
                          V(Je)=\lambda'(e)V(e).
$$
The formula is consistent on both partners since $\lambda'$ is pulled back. The remaining $y$ bit can be put on one normal layer by a fixed plane, giving the flat $x$-cycle flip $\Omega$ of the doubled cut at one end exactly as in [the untwisted calculation](WILSON_KLEIN_TUBES.md#31-the-two-readings). Equivalently the affected $xy$ faces move the signs to all joining $x$ links of a single join at this endpoint. This flat cochain has odd holonomy on the doubled period and even transverse holonomies. Averaging the bit inserts $(1+\Omega)/2$ on both ends, since it is an orthogonal projection commuting with transfer.

## 3. Restrictions on the endpoints

Every pullback of a flat sign on $C$ acts on paired partners together, preserving their Haar law. Its two transverse holonomies are arbitrary and its doubled holonomy is trivial since the long period covers the short one twice. Together with the projection just described this proves neutrality.

Translations and simultaneous inversion on $D$ commute with $J$, the latter since $J=J^{-1}$. They descend to the corresponding operations on $C$. Each preserves the mod-two holonomies of $\lambda$ on $C$ and hence changes it at most by $d w_0$ for a vertex sign $w_0$ on $C$. To remove this change on physical functions, take a vertex gauge $g$ on $D$ equal to one on one representative of each pair and $w_0$ at the other. Then $g(Jp)g(p)=w_0(\pi p)$, giving exactly the sign correction on every paired edge, joins included. Permutations of pairs, reversal of link orientations and fixed signs preserve the independent Haar choices. The $x$-cycle projection commutes with these operations modulo gauge. This proves all restrictions, without assuming that a single transverse reflection preserves the screw.

Finally the two projected endpoints are identical. Their diagonal spectral weights are nonnegative squares. One ordinary transfer on each end first turns the singular wall measures into bounded densities on a fixed finite lattice. Absorb the corresponding spectral powers back into the coefficients on the positive spectrum to obtain (1) for the lengths used here. The area $st$ in the planar subtraction agrees on both sides. No claim on the gap of $S_D$ is needed for this identity.

