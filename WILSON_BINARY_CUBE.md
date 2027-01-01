# A finite Wilson cube test with one ordinary rectangle and one square

24 December 2026 AST · Proof for review · [Kernel rows](WILSON_THERMAL_ORBITS.md) · [Diagonal transfer](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md) · [Crossing geometry](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_cross.md) · [Checks](scripts/wilson_binary_cube.py) · [Lean](UnifiedTheory/Audit/WilsonBinaryCube.lean)

## 1. A single finite size

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law at one bare coefficient $b\ge0$. Use ticks throughout, with $N=2^k\ge16$ and $a=N/2$. Keep two periods fixed at $N,N$ and write $Z_b(t,x)$ for the **unnormalized** partition at $(t,x,N,N)$ with probability Haar. Write $\Lambda_x$ for the ordinary Perron eigenvalue per tick on spatial sides $(x,N,N)$. Define
$$
       E=\log\frac{Z_b(a,a)\,\Lambda_a^{\,3a}}{Z_b(N,N)}\ge0 .       \tag{1}
$$
Changing the plaquette normalization by a common constant cancels exactly. No infinite-volume pressure is needed in (1).

Let $P$ be the transfer on the $N$ cube in Perron units, $S=P^a$, $z=\operatorname{Tr}S$. Denote the moving weight by $z_{\rm mov}$, summing over states with at least one nonzero translation label. Fix a group $H$ of signed spatial permutations of order $h\le48$. In the simultaneous invariants of all translations, the three electric center flips and $H$, let $\lambda$ be the $(K+1)$st eigenvalue of $P$ counting multiplicity and including the Perron state at index one. Take $K\ge1$, use zero for a missing eigenvalue, and write
$$
             A=1-\lambda^a,\qquad d=1-\operatorname{Tr}S^2/z .
$$
The strict positivity of the ordinary kernel at finite volume gives $A>0$.

**Claim.** The following bounds hold on the original lattice:
$$
 \boxed{\qquad
   0\le d\le E,\qquad
   \frac{z_{\rm mov}}{z}\le 8000 K\,\frac{E}{A},\qquad
   z\big(1-8400 K E/A\big)\le8hK .
       \qquad}                                                      \tag{2}
$$
In particular if $K=1$ and $H$ is trivial or the group of the three coordinate site reflections, a sufficiently small **absolute** $E/A$ at one sufficiently large $N$ gives a positive gap of order $1/N$ on arbitrarily large even cubes in the neutral or the neutral fully reflection-even space, respectively. No spectral assumption on another size is used apart from the ordinary vacuum in (1). No continuum or compactness hypothesis is used for (2). The final amplification has the same finite-size thresholds as [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) or [K93](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md#6-returning-to-one-projected-thermal-test), which are ineffective here.

The analytic issue in (2) is to control all moving states at finite mesh even when the integer momenta are completely unrestricted. In the finite version of [the row estimate](WILSON_THERMAL_ORBITS.md#1-the-estimate), a shift by **one tick** may cost the entire trace. Here we control it using only ordinary rectangles at bounded aspect. We first establish small changes for consecutive powers of two in the shift size. Summing those bounds directly would incur a cost proportional to $\log N$. The multiplicity assumption removes that factor.

## 2. Two monotone ordinary readings

Normalize the axial partition by
$$
   Z(t,x)=e^{-\beta tx} Z_b(t,x),\qquad
         \beta=\frac{\log\Lambda_a}{a},\qquad Z_*=Z(a,a).
$$
Thus $E=\log Z_*-\log Z(N,N)$. For $x\ge a$ the top normalized exponent in $t$ is nonpositive. Indeed $(\log\Lambda_x)/x$ is nonincreasing in $x$ by applying power-norm monotonicity in that direction before sending the other period to infinity. Consequently $Z$ is nonincreasing separately for both periods at least $a$. Its log is separately convex on the integer grids, by the two positive spectral readings. This proves $E\ge0$. Also
$$
  \log z-\log\operatorname{Tr}S^2
     \le\log Z(a,N)-\log Z(N,N)\le E ,
$$
since the normalized leading exponent is nonpositive and the clocks are $a,2a$. This gives $d\le E$.

The function $\log Z_*-\log Z(t,x)$ is separately concave, nonnegative and nondecreasing on this range. Extrapolating once in each variable from $a,N$ to $3N$ gives
$$
    e^{-25E} Z_*\le Z(t,x)\le Z_* \qquad(a\le t,x\le3N).             \tag{3}
$$
The factor in each direction is $(3N-a)/(N-a)=5$.

Write $G(q,l)$ for the **unshifted diagonal** integral in the same two-plane with periods $q(1,1),l(1,-1)$ and the same spectators. Use subtraction $2\beta ql$. The positive diagonal transfer [A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights) applies, and exchange of its two axes is an axial reflection. For every positive integer $j$,
$$
                      G(jl,l)\le Z(l,2jl).
$$
Indeed take $l(1,-1)$ as the time generator, and remove the first coordinate of $jl(1,1)$ by subtracting its multiple of the former. Drop the closing shift in the axial reading. The right side is bounded by $Z_*$ for $l\ge a$. Taking $j\to\infty$ proves that the normalized top eigenvalue per diagonal tick at width $l$ is at most one. Thus $G$ also decreases separately in $q,l\ge a$.

For integers $T>0$ the [knot identity A104](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/denominator.md#2-comparing-the-diagonal-and-axial-traces-between-integer-ratios) gives $G(T,2T)\ge Z(2T,2T)$. The upper comparison $G(a,a)\le Z(a,2a)$ was just proved. It follows that
$$
 \begin{split}
     e^{-25E} Z_* \le Z(3N,3N)&\le G(3N/2,3N)\le G(q,l)\le Z_*\\
     &\hspace{24mm}(a\le q\le3N/2,\ a\le l\le3N).                 \tag{4}
 \end{split}
$$

For a clock change with fixed spatial period and fixed unitary closing, the absolute change of the normalized **shifted** integral is at most the absolute change of the unshifted one. Expand in eigenvectors and use that the normalized eigenvalues are in $[0,1]$ and the diagonal entries of a unitary have modulus at most one. This works in both (3) and (4).

## 3. One doubling at bounded total cost

For direction $j$ let $U_j$ translate by one tick. At the original cube and clock $a$ put
$$
        g_{ij}=U_j^{N/2^i},\qquad
        q_{ij}=1-\operatorname{Re}\operatorname{Tr}(g_{ij}S)/z
                         \qquad(1\le i\le k).
$$
Assume $E\le1/4$, since otherwise (2) is immediate. We claim
$$
          q_{1j}\le 2E,\qquad |q_{ij}-q_{i-1,j}|\le 200E
                           \quad(2\le i\le k).                     \tag{5}
$$
We detail the path for any one active spatial axis, calling its shift $w$ and denoting the corresponding axial integral by $Q(t,x;w)$. All comparisons have the same two spectators.

**Start.** The half-period shift at clock $a$ gives $Q(a,N;a)=G(a,a)$ by subtracting the two axial generators. By monotonicity $G(a,a)\ge G(a,2a)\ge Z(N,N)$. Hence $q_{1j}\le 1-e^{-E}\le E$.

**One crossing.** We record the elementary transformation underlying [GBR1219](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_cross.md), in the special case with integer slope $r=1,2$. At even $x$ with $r\mid w$ take
$$
     (t,x;w)=(r x-w,x;w).
$$
Use the periods $p=(r x-w,w)$ and $v=(0,x)$. The diagonal spatial generator is $p-rv=(r x-w)(1,-1)$. The complementary generator $v$ has diagonal clock $x/2$ and displacement $-x/2$. Change that clock to $x/2-w/r$ keeping the closing displacement fixed. In the axial coordinates the periods are now
$$
    p'=(r x-2w,0),\qquad v'=(-w/r,x-w/r).
$$
Exchange axes and use reflection, so the new arguments are
$$
              (t',x';w')=(x-w/r,r x-2w;w/r).                      \tag{6}
$$
The absolute difference of the two axial shifted integrals is bounded by the change of $G$ at diagonal width $l=r x-w$, between the two indicated clocks. The volume subtraction agrees separately at each endpoint. This argument works for **either sign** of $w$, without a parity constraint on the change of the clock.

**The path.** Set $s=N/2^i\le N/4$. Start at clock $a$, width $N$ and shift $-2s$, equivalent in the trace to $2s$. Change clock to $2N+2s$ and apply (6) with $r=2$. This gives width $X_0=2N+4s$, clock $N+s$ and shift of magnitude $s$. Its diagonal width was $2N+2s$ and the diagonal clocks were $N/2$ and $N/2+s$.

Now take the shift positive and use $m=N/(2s)+2$ crossings of slope one:
$$
        X_j=X_0-2js,\qquad T_j=X_j-s\quad(0\le j<m),\qquad X_m=N.
$$
At each width first use clock $T_j$. The crossing takes $(T_j,X_j;s)$ to $(T_j,X_{j+1};s)$, and the diagonal clocks change from $X_j/2$ to $X_{j+1}/2$ at width $T_j$. After each step change the axial clock to $T_{j+1}$ or, after the last, to $a$. The period and clock ranges in (3)–(4) hold throughout. Each intermediate $X_j$ is even.

There are just five costs in units of $(1-e^{-25E})Z_*$:

1. The first axial clock change.
2. The slope-two crossing.
3. The axial change from $N+s$ to $T_0$.
4. All slope-one diagonal changes combined. Both diagonal coordinates are nonincreasing along this list, including the width changes between consecutive comparisons. The sum of the unshifted clock differences is bounded by the full telescoped range in (4).
5. All axial changes following those slope-one crossings. The same monotonicity and telescoping apply in (3).

The intermediate width changes in items 4 and 5 are used only to upper bound sums of **unshifted** differences. There is no estimate on a spatial derivative of the shifted trace. Dividing by $Z(a,N)\ge e^{-E} Z_*$ gives a difference at most $125 e^{1/4} E\le200 E$, as claimed.


## 4. Nested events for the normalized rows

Conjugate the transfer by the Perron vector to work on its reversible probability space $(\Omega,\pi)$. It commutes with all the symmetries. Use the [normalized rows of $S$](WILSON_THERMAL_ORBITS.md#2-normalized-rows), with the following notation for clarity. Write $F(x)$ for the real vector with entries $\sqrt{\lambda_i(S)} f_i(x)$ in an orthonormal eigenbasis of positive eigenvalues, $s_x=\|F(x)\|$, $u_x=F(x)/s_x$ and $d\mu=s_x^2d\pi$. Here $x$ denotes a configuration for the rest of the proof of (2). The measure has mass $z$, and symmetries act orthogonally on the coefficient space. Put
$$
 R(x,y)=\langle u_x,u_y\rangle,\quad
 G(x)=\int R(x,y)(1-R(x,y))\,d\mu(y),\quad
 \eta(x)=1-\int R(x,y)^2\,d\mu(y).
$$
The row function $G(x)$ is distinct from the diagonal partition of §2. By nonnegativity of the kernel and contractivity of $S$, these functions are nonnegative and their integrals are each at most $zd$. All group identities may be imposed outside a single null set. For each translation $g$ define $c_g(x)=\langle u_x,g u_x\rangle$. Then
$$
       \left|1-c_g(x)-\mathbf 1_{\{c_g(x)\le1/2\}}\right|
                         \le W(x):=8G(x)+\eta(x).                  \tag{7}
$$
For $c_g>1/2$ this is [equation (7) of the row proof](WILSON_THERMAL_ORBITS.md#3-excluding-an-intermediate-overlap). For $0\le c_g\le1/2$ the Gram argument (4)–(5) there gives $G\ge(2/\sqrt{2+2c_g}-1)(c_g-\eta)$ as well. Indeed the identical concavity check uses $R_0^3\ge4(R_0-1)$ for $R_0=\sqrt{2+2c_g}\ge1$. This follows from $R_0(R_0-2)^2+4(R_0-1)^2\ge0$. The coefficient is at least $2/\sqrt3-1>1/7$. For a negative overlap, positivity of $\int R(x,y)R(gx,y)d\mu(y)$ and Cauchy–Schwarz for $1-D$ as in that proof give $c_g\ge-\eta$. No assumption on restriction of a kernel to a graph of measure zero is needed.

On the good set $\mathcal G=\{W<1/8\}$, translations satisfying $c_g(x)>1/2$ form a subgroup for each fixed $x$. In fact by (7) their displacement $\|u_x-gu_x\|$ is less than $1/2$. Inverses have the same displacement, and a product of two has displacement less than one, hence overlap greater than $1/2$. The complement of $\mathcal G$ has $\mu$-mass at most $72zd$.

Define the sets
$$
        B_{ij}=\mathcal G\cap\{c_{g_{ij}}\le1/2\},\qquad
                 B_i=\bigcup_{j=1}^3 B_{ij},\qquad B_0=\varnothing .
$$
They are nested in $i$ by the subgroup property and $g_{ij}^2=g_{i-1,j}$ for $i\ge2$. The unions $B_i$ are invariant under all the tested symmetries. In particular the signed spatial permutations merely exchange axes or invert the generator. The electric center action commutes with each translation on gauge invariant states.

Write $p_i=\mu(B_i)/z$. Integrating (7), using $\int W\,d\mu\le9zd$ and allowing the discarded set gives
$$
           \left|q_{ij}-\mu(B_{ij})/z\right|\le81d .
$$
Using (5) on each axis, also for the first increment with previous probability zero, we obtain
$$
                  0\le p_i-p_{i-1}\le3(200E+162d)\le1086E .         \tag{8}
$$
Outside $B_k$ on the good set all unit shifts lie in the subgroup, hence so do **all** translations. The moving weight of one normalized row is one minus its average overlap over the translation group. It is in $[0,1]$ since that average is a squared projection norm, and on this part of the good set it is at most $W$. Integrate to get
$$
                          z_{\rm mov}/z\le p_k+81d .                \tag{9}
$$

## 5. The rank argument

Work with the quadratic form of $1-S$ on $L^2(\pi)$, adding components for vectors. Since $S$ is Markov, the form is the mean of half the squared increment over a stationary step with that kernel. In particular for $F$ its value is $\operatorname{Tr}(S-S^2)=zd$. Define for unit vectors
$$
                 b_i(u)=\min\{1,\,2\max_{j}(1-\langle u,g_{ij}u\rangle)\}.
$$
This is 4-Lipschitz on the unit sphere and takes values in $[0,1]$. Its degree-one extension $v\mapsto\|v\| b_i(v/\|v\|)$, zero at zero, is $\sqrt{17}$-Lipschitz. Indeed at $r u,t v$ with $r\ge t\ge0$ the absolute change is at most $(r-t)+4t\|u-v\|$ and the squared input distance is $(r-t)^2+rt\|u-v\|^2$.

Thus the invariant function $s_x b_i(u_x)$ has form at most $17zd$. Moreover
$$
             \int |b_i(u_x)-\mathbf1_{B_i}(x)|^2\,d\mu(x)
                  \le 90 z d .
$$
On $B_i$ the error is zero. On the remaining good set $b_i\le2W$ by (7) and $b_i^2\le b_i$; the discarded set costs at most $72zd$.

Let $\Pi$ project onto the first at most $K$ states in the tested invariant space, using any orthonormal choice at a tie. The form on the remaining invariant space is at least $A$ times squared norm. Putting $v_i(x)=s_x\mathbf1_{B_i}(x)/\sqrt z$ we get
$$
       \|(1-\Pi)v_i\|^2\le(\sqrt{90d}+\sqrt{17d/A})^2
                                 \le D:=196 E/A.                    \tag{10}
$$
The same holds for $v_0=0$.

If $E=0$, (8) gives $p_k=0$ immediately. Otherwise start at $i=0$ and take the first later index for which $p$ has increased by at least $8D$. Repeat from the chosen index until no such index remains. The differences of the $v_i$ at these consecutive selected indices are supported on disjoint increments of the nested sets, so they are orthogonal. Each has squared norm in $[8D,8D+1086 E]$. By (10) its squared distance to the projected space is at most $4D$. On normalizing, each therefore consumes at least $1/2$ of the trace of $\Pi$. There are at most $2K$ such differences by Bessel's inequality. The last unselected increment costs less than $8D$. This gives
$$
          p_k\le 2K(8D+1086E)+8D .
$$
By (9) the overall coefficient on $K E/A$ is at most $2(1568+1086)+1568+81=6957$. This proves the second bound of (2) with slack.

Finally the zero-momentum part of $z$ is at most $8h$ times the tested trace, by keeping the identity in the finite group average after translation projection. All the terms are nonnegative by the kernel integral. The tested trace is at most $K+zd/A$ since each remaining eigenvalue $w$ of $S$ satisfies $w(1-w)\ge Aw$. This proves the last bound of (2).

## 6. Consequences at and above this mesh

For $K=1$ take the projection $\Pi_0$ to the center and $H$ invariants **without** a translation restriction. If $8400 E/A\le1/2$ then $z\le16h$ and
$$
      \operatorname{Tr}(\Pi_0 P^{N/2})-1
          \le z_{\rm mov}+ z d/A
          \le 16h\,(8001) E/A .                                   \tag{11}
$$
For a trivial point group apply N10. For the group of all three coordinate site reflections apply K93. These tests require (11) below a fixed positive tolerance and $N/2$ sufficiently large. One gets the claimed large-cube gap in the corresponding projection and the ordinary half-clock trace bound. Full signed permutations are allowed in (2), but their projected trace in (11) is not the hypothesis of either of those amplification theorems.

For a sequence of refinements this suffices for a positive **physical** lower bound if the witness side $N$ stays bounded in physical units and the hypotheses of amplification hold at each sufficiently fine mesh. Physical field consequences require the separate [local hypotheses](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). We have no proof yet that (1) is small relative to $A$ on the Wilson continuum trajectory.


## 7. Two ways to bound the input

**Only finite ordinary integrals for the pressure part.** For integer $m\ge1$ replace $E$ by the upper bound
$$
           E_m=\log\frac{Z_b(a,a)}{Z_b(N,N)}
                             +m^{-1}\log Z_b(3ma,a).
$$
The excess is $m^{-1}$ times the log Perron-normalized trace at clock $3ma$ on the $(a,N,N)$ spatial box. It is nonnegative and tends to zero for each fixed finite lattice. Thus any strict witness can use a finite third torus. This observation does not control the size of a sufficient $m$ as the mesh varies.

**A sum over finitely many dyadic sizes.** Use the ordinary log per four-site $f_\infty$ in infinite volume, $F_b(L)=\log Z_b(L,L,L,L)-L^4 f_\infty$ and
$c_b(L)=L\log\Lambda_{L,L,L}-L^4 f_\infty$. Write $E_N,A_N$ for (1) and the tested $A$ as $N$ varies at the same coefficient. Then
$$
                     E_{2a}\le F_b(a)-F_b(2a)+15 c_b(a).            \tag{12}
$$
Indeed in the bulk-subtracted log, increasing a period costs at most its increment times the leading exponent in that reading. By pressure monotonicity the latter is at most the product of the other lengths times $c_b(a)/a^4$ when every side is at least $a$. The increase to $(a,a,2a,2a)$ costs at most $3 c_b(a)$. The normalized leading exponent at $(a,2a,2a)$ costs at most $4 c_b(a)/a$ and occurs with factor $3a$ in (1).

For $K=1$ use any finite interval $j_0\le j<j_1$ with $2^{j_0+1}$ above the size threshold and use $H$ from §6. If
$$
  F_b(2^{j_0})+15\sum_{j=j_0}^{j_1-1} c_b(2^j)
                  <\xi\sum_{j=j_0}^{j_1-1} A_{2^{j+1}}             \tag{13}
$$
for a sufficiently small absolute $\xi>0$, then a witness of (11) exists in the interval. Sum (12), using $F_b\ge0$. In particular (13) allows the tested gap in units of inverse side to tend to zero on the entire interval provided the cumulative gain covers the displayed costs. This is a finite analogue of [the integral criterion](WILSON_THERMAL_ORBITS.md#6-an-integrated-comparison-with-no-rate-or-uniform-vacuum-bound). For a physical assertion it is essential to control the upper end of the interval in physical units.


## 8. Finite checks

[The replay](scripts/wilson_binary_cube.py) checks 131,381 changes of basis and all clock and width ranges in 117 paths through $N=65536$. It also checks four crossed pairs of shifted integrals in a finite two-dimensional nearest-neighbor Ising model, using independent axial and diagonal integer transfer sums. These are checks of the period geometry, not Wilson dynamics. There are 1,500 further checks on nested orbits and chunk selection. [Saved data](data/wilson_binary_cube.json).

[The Lean file](UnifiedTheory/Audit/WilsonBinaryCube.lean) checks 25 arithmetic, telescoping, projection and rank deductions. [Axiom audit](scripts/CheckWilsonBinaryCube.lean). These do not formalize the transfer identifications, the entire row argument, or amplification.

