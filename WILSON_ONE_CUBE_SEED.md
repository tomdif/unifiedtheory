# Starting the physical gap test from two opposite cuts of a cube

27 December 2026 (New York) · Proof for review · [Entropy propagation](WILSON_ENTROPY_SEED.md) · [Opposite-cut comparison](WILSON_ANTIPODAL_INFORMATION.md) · [Rectangular bound](WILSON_BULK_TRACE.md) · [Level-zero test](WILSON_CUBE_CHANNELS.md)

[Numerical constants](scripts/wilson_one_cube_seed.py) · [Interval record](data/wilson_one_cube_seed.json)

## 1. One small number on the symmetric geometry

Use the ordinary isotropic Wilson measure with **one and the same bare coefficient** on every auxiliary box in a comparison. Retain all center and momentum sectors. On the spatial cube of side $s$ ticks let $z_s(t)$ be the trace at integer time $t$ of the transfer in Perron units, $Y_s(t)=\log z_s(t)$ and $U_s(t)=z_s(t)-1$. Define
$$
          J(b,s)=\frac bs Y_b(s)-Y_b(b),\qquad b>s .
$$
Thus $J(2s,s)$ is minus the log purity in [the entropy criterion (1)](WILSON_ENTROPY_SEED.md#1-results).

Here is a test using **one** small dependence bound, on the actual $n^4$ cube, and a rough earlier trace bound. For even $n$ suppose
$$
   L\ge1000,\quad n\ge200 L,\quad Y_n(n/2)\le L,\qquad
              \boxed{\displaystyle Y_n(n)\le .0049/L^3 .}          \tag{1}
$$
Then $J(2n,n)<.065$. At sufficiently large $n$, uniformly in the coupling, the cited criterion gives
$$
     \gamma(l)\ge1/(60n),\qquad z_l(l)-1\le e^{-l/(60n)}
                                  \qquad (l\ge2n).                  \tag{2}
$$
Here $\gamma$ is the energy per tick on a spatial cube. For the boxed bound one can instead use
$$
         I(X;X')\le .0049/L^3
      \quad\text{or}\quad
         \|\mathcal L(X,X')-\mathcal L(X)\otimes\mathcal L(X')\|_{\rm TV}
                                      \le .0024/L^3                 \tag{3}
$$
for the two opposite complete spatial cuts of the $n^4$ cube, with TV the supremum over events. Indeed the [affinity bound](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates) gives $Y_n(n)\le I_{1/2}\le I$ and $I_{1/2}\le-2\log(1-\mathrm{TV})$. Smallness is not required on an elongated box.

In physical units $n/D\to P$ the rough assumption is available with $L=C P^2$ at each large fixed $P$, under the common reference and rectangular hypotheses of [the trace estimate (1)](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate). Indeed at $t=P/2$ it gives $Y_P(t)\le5 C_0 P^2$ in the limit, using $d(t)\le C_0$. Use a larger constant for the finite meshes. The boxed bound then asks for order $P^{-6}$ at just one large fixed $P$ with the prescribed constant. Section 4 gives an alternative using a short list of cube sizes with an absolute threshold.

## 2. Finite comparison between a cube and a later rectangle

Fix integers $t<s<b$ and put $\Delta=s-t$, $h=b-s$. We use the following inequality:
$$
           \boxed{\displaystyle
             J(b,s)\le
               \frac bs\,\frac h\Delta
                  \left(1+\frac h\Delta\right)^2 Y_s(t).}          \tag{4}
$$
In particular one can make the earlier clock $t$ very close to the length where the cube itself was tested. There is no division by a small trace deficit.

For any spatial triple let $H_v(t)=vY(t)-Y(vt)$ with the extra lengths implicit. Even before rounding it is concave in $v$ by the power sum, and $H_1(t)=0$. Use spectral powers for interpolation and integer clocks for interchanging axes. On changing one spatial length $s$ to $b$,
$$
    H_{s/t}(t;\mathrm{new})\le H_{b/t}(t;\mathrm{old}),\qquad
    H_{b/t}(t;\mathrm{new})\le
           \frac{b-t}{s-t} H_{s/t}(t;\mathrm{new}).
$$
The first inequality uses the [axis comparison (14)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/growth.md#10-a-rectangular-comparison). Indeed the unnormalized integral to the first power in the denominator is the same by symmetry and the numerator can only decrease after the power comparison. The second follows by concavity. Three changes yield
$$
           H_{b/t}(t;b^3)\le
             \left(\frac{b-t}{s-t}\right)^3 (b/t)Y_s(t).
$$
Finally $Y_b(u)/u$ is convex in $1/u$, by the perspective of the convex log trace. Interpolation at $1/s$ between $1/t$ and $1/b$ gives
$$
            J(b,s)\le\frac{t(b-s)}{s(b-t)} H_{b/t}(t;b^3).
$$
This proves (4).

## 3. A narrow interval suffices

Take $\Delta=\lceil 3n/(2L)\rceil$, $s=n$, $b=2n$. Then $3/L\le\theta=2\Delta/n\le3.01/L$. Use log convexity of the **excited** sum $U$, not just the whole trace:
$$
 Y_n(t)\le U_n(t)
   \le U_n(n)^{1-\theta} U_n(n/2)^\theta
   \le w^{1-\theta} e^{L\theta},\qquad
          w=\frac{.0049\cdot 1.00001}{L^3}.                         \tag{5}
$$
Here $e^x-1\le 1.00001x$ suffices at the indicated $x$ in (1). The zero sum case is automatic. Since $L\ge1000$,
$$
              \theta(L-\log w)\le
         3.01\left(1+\frac{3\log L+\log(1/.0049)}{L}\right)
                              \le 3.09 .
$$
The bracket decreases. Equations (4) and (5) now give
$$
     J(2n,n)\le
          \tfrac43(2/3+.001)^2\cdot.0049\cdot1.00001\,e^{3.09}
                              < .065 < -\log(.9369) .
$$
This proves (1)–(2).

## 4. A constant threshold on a list of cubes

Retain the rough assumptions on $n,L$ from (1). Choose a positive multiple $H$ of four with $H\le n$. Set
$$
   s_0=n,\qquad h_i=2^{i-1}H,\qquad
     s_i=n+(2^i-1)H,\qquad
    j=\min\{i\ge1:h_i\ge2n\}.
$$
Test $Y_{s_i}(s_i)$ at $0\le i\le j$. Thus $s_j<9n$. With $v=HL/n$ the sufficient bounds are
$$
 \begin{aligned}
       Y_n(n)&\le\epsilon_0
          :=\min\big(1.9\cdot10^{-6},\ .0009/(1+v)^3\big),\\
       Y_{s_i}(s_i)&\le \epsilon:=1.9\cdot10^{-6}
                                      &&(1\le i\le j).
 \end{aligned}                                                     \tag{6}
$$
In particular when $n/L\le H\le2n/L$ **every** test can use the same $\epsilon$ and there are only $O(\log L)$ tests. At integer physical increments $H=dD$ with fixed $d$ and $L=C P^2$, the first bound costs order $P^{-3}$ and all later ones are absolute. Each bound can be imposed on $I$ or on $-2\log(1-\mathrm{TV})$ at the corresponding cube.

To start, use (4) with the previous $\Delta$ but $h=H$. Then $h/\Delta\le 2v/3$. Equation (5) with $w=1.00001\epsilon_0$ gives
$$
       J(s_1,n)\le
       2(1+v)^3\cdot1.00001\epsilon_0
                \exp[(3.01/L)(L-\log\epsilon_0)] < .065 .
$$
Indeed $v\le L$ gives $-\log\epsilon_0\le\log(1/.0009)+3\log(1+L)$, so the exponent is below $3.10$.

If $a=s_{i-1},s=s_i$ and $J(s,a)\le.065$, then $Y_s(a)\le.065+\epsilon$ by the definition of $J$. Apply (4) at $\Delta=(s-a)/4$ with $b=s_{i+1}$, or $b=2s$ at $i=j$. In every case $b\le2s$ and $h/(s-a)\le 5/2$, since $s_j=n-H+2h_j$. By log convexity of the excited sum,
$$
        J(b,s)\le
      2420\,(e^\epsilon-1)^{3/4}(e^{.065+\epsilon}-1)^{1/4}
                                          < .065 .                 \tag{7}
$$
This proves $J(2s_j,s_j)<.065$, and (2) holds with $n$ replaced by $s_j$. For example as the mesh is removed at fixed $P$ one may take $H=4\lceil n/(4L)\rceil$ for the constant-threshold version. These intermediate cubes may be inadmissible as level-zero periods of a specified blocking scheme. For that use choose admissible $n,H$ and the corresponding first threshold.

## 5. Scope of a physical conclusion

Under the common-coefficient, approximation and reconstruction assumptions of [the local argument](WILSON_LOCAL_TO_SELECTED.md), (1) on even $n/D\to P$ at **one fixed** physical $P$ for all sufficiently fine meshes of all sufficiently large reference volumes gives selected gap at least $1/(60P)$. The list version gives at least $1/(540P)$. Use [the signed-band estimate (13)](WILSON_ENTROPY_SEED.md#signed-spectral-mass), whose first row includes all earlier clocks at least three fifths of the spatial length. For a reading of fixed physical width and the much larger reference spatial side $l$ we have $l-2w\ge3l/5$ eventually. Its centered signed measure in the band below the claimed rate is at most $4\exp(-(l-2w)/(60n))$ in the first case, with $s_j$ replacing $n$ in the second. This tends to zero in the ordered limits. Centering changes only weight at zero for the interval test. Use a strict interior band to allow rounding. The local argument then applies.

The required $P$ cannot grow with the reference volume in this inference. The actual measurement may use a different bare coefficient at each cutoff and reference volume. Every comparison on its auxiliary cube or list uses **that** coefficient. A bound at independently tuned values on the auxiliary shapes would require a matching proof. Neither the rough earlier trace estimate nor the axis argument supplies any of the small numbers in (1), (3) or (6).

