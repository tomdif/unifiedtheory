# A thermal trace bound gives an area exponent for the selected center flux

29 December 2026 (New York) · Proof for review · [Sharper area constants](WILSON_ALTERNATING_FLUX_GROWTH.md) · [Earlier logarithmic bound](WILSON_RECTANGLE_FLUX.md) · [Twist identities](WILSON_MATCHING_TWISTS.md) · [Checks](scripts/wilson_flux_area_checks.py) · [Scalar Lean steps](UnifiedTheory/Audit/WilsonFluxAreaBounds.lean)

## 1. One input and the area estimate

Use the four-dimensional periodic isotropic $SU(2)$ Wilson integrals with one and the same bare coefficient on all shapes. All periods are integer ticks. The main case is the ordinary partition $D=Z$. Two other choices are allowed individually in §2. Write $z_D(t;\mathbf L)=D(t;\mathbf L)/\Lambda(\mathbf L)^t$ in Perron units, $U=z_D-1$ and $Y=\log z_D$. The hypothesis is that for some integer $h\ge3$ and $A\ge12$,
$$
            U(hm;2hm,2hm,2hm)\le e^{-Am}
                   \qquad(m=1,2,4,8,\ldots).                       \tag{1}
$$
A sufficiently small trace on **one** box implies this after changing $h$, as shown in §6. The input is stronger than a mass gap on the local field space.

For periods $X,Y_0,B,C$ write $x,y$ for the axes of lengths $X,Y_0$, and $b,c$ for the other two axes. In the ordinary case put
$$
          p(X,Y_0;B,C)=\frac{1-Z_{\{xy\}}/Z}{2},
        \qquad  \sigma=\frac{2A-13}{4h^2}.                         \tag{2}
$$
The numerator uses the single center twist through $x,y$. On reading along $x$, $p$ is the probability of odd electric flux winding along $y$ in the thermal spectral list, and conversely. The result is
$$
 \boxed{\displaystyle p(X,Y_0;B,C)\le \exp(-\sigma X Y_0)
       \quad\text{if}\quad
              M\le X,Y_0,B,C\le2M,\qquad M\ge4h .}                 \tag{3}
$$
In particular, the [Tomboulis–Yaffe inequality, stated in Kanazawa, Theorem 1](https://arxiv.org/pdf/0808.3442#page=5), gives for every rectangular fundamental Wilson loop of integer sides $R,S$ in the ordinary periodic limit
$$
         \boxed{\displaystyle 0\le W(R,S)\le 2e^{-\sigma RS}.}      \tag{4}
$$
For (4) it is essential that (1) holds for the **ordinary** trace. The [static transfer proof](WILSON_STATIC_AREA_CONSEQUENCES.md) improves the prefactor in (4) to one and bounds the energy of external charges. This removes the logarithm in [the previous estimate](WILSON_RECTANGLE_FLUX.md#1-statement) under the same hypothesis there. For example, subject to the graph, integral and interval bounds of [the earlier transfer result (1)](WILSON_TILT_EDGE.md#1-result-and-dependencies), $0<\beta\le1.020$ allows $h=200,\ A=20$, giving $\sigma=27/160000$ per lattice plaquette. This note does not reverify those inputs.

The idea is to make the other two periods of order the **area** during the induction. Growing them first costs a small multiple of the existing odd probability plus an error exponentially small in their length. Both errors can then be raised to the fourth power by doubling the two flux periods. At the end one grows only the flux periods to return to a comparable box. Simply taking a short clock at fixed transverse volume risks losing the exponent to the extensive vacuum normalization.

## 2. The four readings needed

Use the [center representation (3)–(5)](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes) with twists $F$ indexed by graphs on the four axes. Write $G=\mathbb F_2^3$. In any one clock let $a$ be the three temporal bits and $m$ the three spatial bits, a spatial pair indexed by the remaining spatial axis. Write $Z_m^e$ for the trace with static signs $m$ projected onto electric bits $e$. In particular $Z_m^e\ge0$. We allow the following three choices for $D$, and a companion $D'$ for each. Always put $p=(1-D'/D)/2$.

| $D$ | $D'$ |
|---|---|
| $Z$ | $Z_{\{xy\}}$ |
| $Z^*=\frac18\sum_F Z_F$ | $\frac18\sum_F(-1)^{F_{bc}} Z_F$ |
| $Z^\#=\frac18\sum_F(-1)^{\operatorname{pf}(F)}Z_F$ | $\frac18\sum_F(-1)^{\operatorname{pf}(F)+F_{bc}} Z_F$ |

Here $\operatorname{pf}(F)=a\cdot m$ counts the parity of disjoint edge pairs. In any clock these three choices for $D$ are respectively $\sum_e Z_0^e,\ \sum_m Z_m^0,\ \sum_m Z_m^m$. Each is a permutation-symmetric positive power sum with unit multiplicities and ordinary Perron value. Each contains the ordinary neutral sector.

* Along $x$ or $y$, $(D-D')/2$ selects part of that same spectrum. In the first row it selects electric bit one along the other flux axis. In the other rows it selects magnetic label one in that position, because $F_{bc}$ is a static bit.
* Along $b$ or $c$, $D'$ is itself a positive power sum with unit multiplicities. In the first row the twist is static. In the other rows the extra sign just shifts the electric restriction in each magnetic summand by the unit bit of the other spectator axis.

In particular $0\le D'\le D$ in all sizes. No twist monotonicity for nested rectangles is used. Only the first row concerns the Wilson loop inequality (4).

## 3. Two extension inequalities

Use the following elementary spatial estimate whenever one spectator $v$ of a time $t$ is changed to $w\ge v>t$, with other lengths fixed:
$$
                  Y(t;w)\le\frac{w}{v-t}Y(t;v).                    \tag{5}
$$
Indeed $(v/t)\log D(t;w)-\log D(v;w)$ is at least $(v/t-1)Y(t;w)$ by clock monotonicity in Perron units. The spatial power inequality and symmetry give the upper bound $(w/t)Y(t;v)-Y(w;v)$ by using $D(v;w)=D(w;v)$. This also proves (5) without a change in normalization across boxes. At fixed spatial sizes,
$$
          U(vt)\le U(t)^v\quad(v\ge1),                              \tag{6}
$$
using integer periods $t,vt$. Both assertions use just nonnegative spectral weights and integer multiplicities.

For a length $l$ in a flux direction and a factor $v\ge1$ the selected power sum gives
$$
              p(vl)\le[p(l)z_D(l)]^v .                              \tag{7}
$$
Here and below the other three periods are unchanged. The denominator in Perron units at $vl$ is at least one.

For an **even** length $l$ in a spectator direction and a factor $1\le v\le8$, let $\epsilon=U(l/2)$ in that clock. We will use
$$
 \boxed{\displaystyle
        p(vl)\le (v+1/8)p(l)+\epsilon
                  \qquad\text{if}\quad p(l)+\epsilon\le1/128 .}    \tag{8}
$$
To prove this, in units of the top $D$ level take the $D'$ spectral powers at $l/2$ to be $r_i$. They have sum at most $1+\epsilon$, by $D'\le D$. At $l$ they satisfy
$$
               \sum_i r_i^2=(1-2p(l)) z_D(l)\ge1-2p(l).
$$
Thus the largest $r_1$ is at least $(1-2p(l))/(1+\epsilon)$. The sum of the others is at most $2(p(l)+\epsilon)$. Retaining their **squared** loss gives
$$
                  r_1^2\ge1-2p(l)-4(p(l)+\epsilon)^2 .
$$
Consequently $D'(vl)/\Lambda^{vl}\ge r_1^{2v}\ge 1-v[2p(l)+4(p(l)+\epsilon)^2]$ by convexity. Since $1\le z_D(vl)\le1+\epsilon$, this proves
$$
           p(vl)\le v p(l)+2v(p(l)+\epsilon)^2+\epsilon/2,
$$
and hence (8). The use of $l/2$ rules out an apparent agreement of the partition sums at $l$ obtained by distributing the twisted sum among many levels. No independent gap assumption on $D'$ is needed.

## 4. Induction with the two spectator periods proportional to the area

Put
$$
        s=hm,\qquad n=2s,\qquad l=4hm^2,\qquad
        a=2A-13\ge11,\qquad q_m=e^{-a m^2-5}.
$$
We prove
$$
                         p(n,n;l,l)\le q_m                          \tag{9}
$$
at every dyadic $m$. First, some bounds will apply throughout a step of the induction.

* For time $l/2$ in a spectator with spatial sides $n,n,L$ where $n\le L\le8l$, (1) and (5) give $Y(s;n,n,L)\le32m e^{-Am}<1/2$. Hence $U(s)\le48m e^{-Am}$ by the exponential series, and $\log(48m)\le4m$. By (6),
$$
          U(l/2;n,n,L)\le [e^{-(A-4)m}]^{2m}
                              = e^{-(2A-8)m^2}\le q_m.              \tag{10}
$$
* For time $n$ with all spatial sides in $[n,8l]$, the analogous bound is $Y(s)\le(32m)^3 e^{-Am}<.202$. Thus $U(s)<.23$ and
$$
                         Y(n)\le U(n)<.06.                          \tag{11}
$$
* At $m=1$, $l/2=n$, so (10) with $L=l$ proves (9) by $p\le U$ in a flux clock. The vacuum has zero selected bit. This follows in the ordinary case by strict positivity, and in the others here by the small excited sum and the presence of the ordinary neutral state.

To go to $2m$, first enlarge each spectator by four. In each application of (8) the error $\epsilon$ is at most $q_m$ by (10). Thus the successive bounds on $p$ are $(4+1/8+1)q_m$ and $23q_m$, using $(4+1/8)(4+1/8+1)+1<23$. The smallness condition in (8) always holds since $q_m\le e^{-16}$. Now double each of the flux directions. By (7) and (11) this yields
$$
                 p(2n,2n;4l,4l)\le (23q_m)^4 e^{6\cdot.06}
                                                  \le q_{2m}
$$
since $4\log23+.36<15$. This proves (9). The order of growth is important because (10) gives an **additive** error whereas (7) raises the previous probability to a power.

## 5. Return to periodic boxes and charged transfer energies

For a prescribed $M\ge4h$ choose the largest dyadic $m$ with $l\le M$. All target lengths are in $[l,8l]$. Starting at (9), use (8) twice with factors at most eight. This gives
$$
             p(n,n;B,C)\le76 q_m
$$
since $(8+1/8)(8+1/8+1)+1<76$. Apply (7) with factors $u=X/n,\ v=Y_0/n$, both at least one. The same bound (11) works at both starts. Hence
$$
        p(X,Y_0;B,C)\le(76q_m)^{uv} e^{.06(uv+v)}
                     \le \exp(-a m^2 uv)=\exp(-\sigma X Y_0).
$$
This is (3). In particular if the spatial lengths are in $[M,2M]$, $M\ge4h$ an integer, and the selected bit winds about length $Y_0$, every level $E$ in that part of the transfer satisfies
$$
                       E\ge\sigma Y_0-.06/M .                      \tag{12}
$$
Indeed read $X=M$ as time. The log trace there is at most $.06$ by (11) and clock monotonicity. A single selected term in Perron units is at most $z_D(M)\exp(-\sigma M Y_0)$. For $D=Z^*$ or $Z^\#$, (12) concerns the specified **magnetic** label in that trace. For any of the three choices, at fixed $h,A$ and bounded energy all positive levels of that trace therefore lie in the ordinary neutral sector for sufficiently large $M$.

For (4) use any fixed loop and take the first doublings $X=2^i R,\ Y_0=2^j S$ at least $M$, with $B=C=M$ and $M$ even and sufficiently large. These sizes meet the divisibility condition of the cited inequality. The finite bound is $2p^{RS/(XY_0)}$ and reflection makes the expectation nonnegative. To see convergence to the periodic limit, take even $M$ growing by doublings, or compare arbitrary comparable boxes to their next dyadic cube. In any changed direction the norm of the insertion of a bounded local reading of modulus at most one on width $w$ is at most one in Perron units, by kernel domination by the transfer power. Removing the vacuum in the remaining length $T-w$ changes the normalized expectation from its stationary value by at most $U(T-w)+U(T)$. This tends to zero summably on doubled sizes. Indeed (1), (5) with the largest dyadic $s/h$ such that $2s\le M$, and (6) give exponential smallness for $T\ge M$ and fixed $w$ with the other periods in $[M,2M]$. This comparison one direction at a time gives the same limit as the periodic cubes. The [prior loop proof §3](WILSON_RECTANGLE_FLUX.md#3-a-finite-wilson-loop-and-the-periodic-limit) gives further details of the insertion. It is the uniform area exponent here that permits taking $M$ arbitrarily large at each fixed $R,S$.

## 6. One-box input and scope

For an elementary version suppose only $U(d;2d,2d,2d)\le e^{-12}$ at an integer $d\ge3$. At time $s$ with spatial cube $2s$ write $U_s=U(s;2s,2s,2s)$. Going to the spatial cube of side $4s$ at time $s$ costs at most $4^3$ in $Y$ by (5). Thus
$$
                 U_{2s}\le (128 U_s)^2 \qquad(U_s\le e^{-12})
$$
by (6) and $e^{64 U_s}-1\le128 U_s$. Since $128^2< e^{10}$, induction gives $U_{dm}\le e^{-2m-10}$ at dyadic $m$. Consequently (1) holds at $h=8d,\ A=16$. The sharper [amplification estimates](WILSON_FINITE_ENTROPY.md#1-statement) can instead be used at a weaker starting purity. More generally any exponential bound $U(t;2t,2t,2t)\le e^{-g t}$ for all large $t$ gives (1) by choosing $h$ large enough.

The proof depends on the four transfer readings in §2. A local gap alone has not been shown to imply (1). The input at bounded physical $h$ on a refining Wilson trajectory remains open. In particular, selection of $Z^*$ instead of $Z$ would still give (12) for its extra states and would give no ordinary Wilson-loop conclusion by this argument. A lattice bound on bare loops also cannot by itself identify nontrivial renormalized continuum loop observables.

