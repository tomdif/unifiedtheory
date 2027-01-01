# Integer momentum at a fixed rational screw displacement

28 December 2026 · Proof for review under the rectangular extraction hypotheses · [Consecutive shifts](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) · [Single crossing](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_cross.md) · [Spectral test](WILSON_SCREW_SPECTRAL_TEST.md)

## 1. Statement

Use the isotropic $SU(2)$ Wilson transfer and the compact rectangular bounds at every fixed positive ratio of [the invariant test](WILSON_INVARIANT_TUBES.md#1-statement). In scaled coordinates $(y,u,v)$ take spatial periods
$$
                 (s,\theta_1,\theta_2),\quad(0,1,0),\quad(0,0,1)
$$
at fixed rational $s>0,\ \theta_i\in\mathbb Q$. Use the same coefficient and meshes as on the rectangles. For a spatial transfer eigenvalue write $\eta$ for its log exponent per unit clock after ordinary bulk and planar subtraction. Here $\eta$ is absolute in this convention. It need not be expressed relative to the vacuum on this quotient.

For every fixed $C<\infty$, the phases of the three **unit tick** translations on eigenstates with $\eta\ge-C$ are $O(1/n)$ modulo $2\pi$, where $n$ is the number of ticks in the scaled unit. In particular every self-inverse character among them is trivial for sufficiently fine mesh. More precisely the three integer labels dual to the displayed periods, taken as centered representatives, stay bounded. No estimate uniform in the denominator of $\theta$ is claimed.

## 2. Moving one generator to the front

For a chosen coordinate $j$ put the spatial generators in triangular form
$$
           (L,b),\qquad (0,U,c),\qquad(0,0,V)
$$
in coordinate order starting with $j$, where $b$ is a pair. For $j=y$ this is immediate. For $j=u$, write $\theta_1=p/q$ in lowest terms, $q>0$. Take $A p+D q=1$ and use $A$ times the original long period plus $D$ times the $u$ period. The first component is $1/q$. Take $q$ times the long period minus $p$ times the $u$ period next. The two by two change has determinant $-1$, the second length is $q s$, and the third remains $1$. Interchange $u,v$ for the other case. These are exact integral basis changes at every sufficiently refined mesh. Write $N=nL$ for the first length in ticks.

Let $\mathcal Z$ have only bulk subtracted in this paragraph. At clock $N$ insert the $j$ translation by $m$ ticks and normalize by the rectangular $\mathcal Z(N,N,nU,nV)$. Denote the result by $f(m)$. It is a characteristic sum of **nonnegative**, possibly unnormalized weights of total mass at most one. Indeed drop the closing at the first time trace. Read the length $N$ of the first spatial generator as time to drop $b$, then the next one to drop $c$. These are commuting translation closings on their respective spatial quotients. The same upper bound works at other clocks with their corresponding rectangles. A state above the specified exponent cutoff contributes weight at least $\rho>0$ at clock $N$, uniformly at fixed geometry, since $L$ is fixed, the planar subtraction is fixed, and the bulk-subtracted rectangle is bounded above. No lower bound for the entire skew trace is being assumed.

## 3. The even sequence of crossings also starts on the skew side

For every even $d\mid N$ tending to infinity let $h=N/d$. For each fixed integer $m\ge4$ we claim
$$
             |f((m+1)h)-f(mh)|\le C_1/m+C_m/d.                    \tag{1}
$$
The constants may depend on the fixed geometry, and $C_1$ is independent of $m$. We give details to specify the extension of [the unit-increment argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) to this case.

The spectator quotient with periods $(nU,nc),(0,nV)$ is fixed throughout. Use the two-dimensional axial plane of time and coordinate $j$. Start in case $\sigma=1$ of [the crossing calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_cross.md#2-the-directed-comparison), so $b$ in scaled units is in the spatial period. At a crossing the active generators in ticks have first two components
$$
                  (T,a),(0,X),\qquad T=\ell X/k-a,\qquad (\ell,k)=1.
$$
The spectator vector $nb$ travels with whichever generator currently carries it. The combination $k$ times the first minus $\ell$ times the second is a diagonal spatial period $kT(1,-1)$ with a spectator translation. The diagonal clock changes from $X/(2k)$ to $X/(2k)-a/\ell$, with closing fixed. This subtracts $a(1,1)$ and $(ak/\ell)(1,1)$ from the two planar generators. Exchanging axes gives
$$
           X'=\ell X/k-2a,\qquad T'=X-ak/\ell,\qquad a'=ak/\ell,
$$
with the spectator vector now in the other type of generator. Reversing the sign of the new displacement is harmless by axis reflection for an ordinary first spatial period, or by reality and symmetry of the commuting transfer on the spatially skew side.

The [diagonal positive transfer](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights) uses the same local reflection of the two active axes. It fixes the tangent periods and the spectator quotient, whose only use is summing the corresponding sites and links. At diagonal reference clocks near half and three halves of $X/(2k)$ drop the diagonal spatial translation by exchanging the two diagonal axes. Bracket its length by adjacent multiples of the reference clock by log convexity. As in the unit-increment proof, subtracting that many copies of the clock generator gives an axial period. Drop the axial closing, and finally read $nU$ as time to drop $nc$. The resulting bounds use ordinary rectangles only. Thus for each fixed $\ell,k$ the diagonal absolute derivative estimate after bulk subtraction is $C_{\ell,k}/N$ in this range. Explicitly bound $|\xi|e^{w\xi}$ for each real log eigenvalue by $C_{\ell,k}/N$ times the sum of its exponentials at the two bracketing clocks. Likewise on each axial piece use the same inequality with reference clocks on either side, dropping $b,c$ as in §2. All bounds may use the single fixed positive rectangular normalizer in §2. The compact pressure bounds and comparability of the fixed positive ratios suffice.

For clarity choose nonnegative $i,l$ with
$$
             d/2=(m+1)^2 i+m(m+1)+m^2 l,\qquad i+1+l\text{ even}.
$$
Solve for $i$ modulo $m^2$, adding $m^2$ if needed for parity. This works eventually for each fixed $m$. Use $i$ ratio-one crossings, the exceptional ratio $(m+1)/m$, and $l$ ratio-one crossings. Before the exception the width is $2hm[(m+1)i+(m+1)+ml]$ and $a=h(m+1)$, so the required integral diagonal clocks hold. The width returns to $N$, displacement to $hm$, and the even count restores the initial spectator placement. The total absolute axial clock change and total ratio-one increments are $O(N/m)$, from $i+l\le d/(2m^2)$ and the explicit clocks above. The single exceptional change costs $O_m(h/N)$. This proves (1).

## 4. Lifting

For a chosen state's unit phase $\phi$ in radians apply a Fejér kernel of order $J$ centered at $h\phi$ to the weighted distribution of multiplied phases. Its contribution alone is at least $\rho J$. The Fourier sum of the kernel is bounded by $C(1+\log J+O_J(1/d))/|1-e^{ih\phi}|$ when the denominator is nonzero, by summing the triangular coefficients by parts using (1) and $|f|\le1$. Take the mesh limit and then $J\to\infty$. Thus $h\phi\to0$ modulo $2\pi$ for every such sequence of divisors, including $h=1$.

To see the stated rate, write $\phi=2\pi z/N$ with $z$ real centered modulo $N$. Uniformly for even divisors $d$ above a fixed threshold, the centered residue of $z$ modulo $d$ has magnitude below $d/8$, by the preceding limit and contradiction. As in [the ordinary lift](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube), $N=2^j M'$ with $M'$ even and $M'\le2^j$ eventually by fixed rational compatibility. Descend $N,N/2,\ldots,M'$ to the threshold or to $M'$, then if necessary descend the powers from $2^j$. Each halving above threshold retains the same centered residue. This uses real residues only and gives $|z|=O(1)$. Apply on all three axes. Pairing these unit phases with the three original period vectors in ticks gives bounded integer multiples of $2\pi$, as claimed.

