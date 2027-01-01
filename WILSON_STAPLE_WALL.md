# Stronger Wilson estimates on tori and at fixed walls

24 December 2026 AST · Proof for review · [Exterior update proof](WILSON_STAPLE_GAP.md) · [Local and global verifier](scripts/wilson_staple_extensions.py) · [Wall calculation](scripts/wilson_staple_wall.py) · [Exact wall constants](data/wilson_staple_wall.json)

## 1. Results and scope

For probability Haar and real Wilson weights $\exp(b_p\operatorname{Re}U_{\partial p})$ on $SU(2)$, in four dimensions, the following are uniform lower bounds. Every plaquette may have any $b_p\in[0,B]$ independently. The heat bath updates each unoriented edge at rate one, with $Q_i=I-\mathbb E_i$ its individual generator. The diffusion uses the unit $S^3$ metric and the sum of the squared link gradients. Each gap is on **all centered functions**. The decay entry is a lower bound in inverse lattice steps for the exponential rate of correlations between bounded local readings separated along one coordinate.

| $B$ | Volume | Heat bath | Diffusion | Decay |
|---:|---|---:|---:|---:|
| $0.700$ | Periodic or free | $0.033$ | $0.099$ | $0.3547$ |
| $0.710$ | Periodic or free | $0.0069$ | $0.0207$ | $0.161$ |
| $0.700$ | Arbitrary fixed exterior | $0.006$ | $0.018$ | $0.15$ |

Periodic directions have at least 16 vertices. Free boxes can have any sizes. The last line applies to rectangles with **each side at least 16 vertices**, including mixtures of long periodic directions and intervals. All edges with both ends inside are variable. All other edges, including crossing edges, may be fixed arbitrarily. At $B=0.700$ the fixed-wall estimate gives uniqueness in infinite volume. The stronger periodic correlation estimate passes to that state. At $B=0.710$ the argument gives a common free and periodic limit. We leave uniqueness for general boundary conditions at that value open here.

For homogeneous $b$, each periodic decay bound also holds for the energy gap of the physical transfer on every spatial torus with the indicated minimum periods and on the infinite-volume reflected space of the common limit. These are lattice results. The [logarithmic Sobolev consequence](WILSON_STAPLE_ENTROPY.md) uses the fixed-wall bound.

## 2. Local inequalities and the first two rows

We use the [field-dependent face proof](WILSON_STAPLE_GAP.md) with two new integer certificates. The geometry and inequalities are unchanged. Write $\mu_p=\alpha-0.060 Z_p$ as in (1) there. Use the global bound $c$ on the conditional pair cosine and write $m$ for the length of the mean of a tilted spin. The constants $M,a_0$ bound
$$
      m(r)^2\le \min\{M,\ a_0+0.44(r/(6B))^2\},\qquad 0\le r\le6B .
$$
All values in this table enter as rationals. The last column is the triple bounding $Y_i$ in units of $(E_i',\sqrt{E_i'S_i},S_i)$.

| $B$ | $\alpha$ | $c$ | $M$ | $a_0$ | Terminal boxes | Simultaneous update bound |
|---:|---:|---:|---:|---:|---:|---|
| $0.700$ | $0.865$ | $0.173$ | $0.452$ | $0.103$ | [15,493](data/wilson_staple_700.json.gz) | $(0.43,0.25,0.15)$ |
| $0.710$ | $0.861$ | $0.175$ | $0.458$ | $0.108$ | [20,898](data/wilson_staple_710.json.gz) | $(0.436,0.245,0.141)$ |

The first local certificate covers 16,719 boxes including internal ones with 2,346 tilted pairs. The second covers 22,524 boxes with 2,415 pairs. The upper endpoints on pair cosines are at most $0.17228688$ and $0.17468185$. The second mean bound uses the same continued fraction and Bernstein computation as the first, with maximum argument $4.26$, using 32 equal subdivisions. Both squared arguments stay below 24. Both satisfy $2(1-3c)/(1-c)>\alpha$.

The coefficients replacing $0.178$ in (3) of the exterior update proof are $6\alpha-5$, hence $0.190,0.166$. Completing the same square gives the full link-space constants
$$
 \frac{156371}{4730000}>0.033,\qquad \frac{16590799}{2373100000}>0.0069.
$$
The lower mass thresholds follow from $\operatorname{arcosh}(1+\Gamma/(3c))$ as there. The diffusion bound is proved in §5.

## 3. How to handle fixed exterior links

Use the $0.700$ certificate. Restrict to edges of a vertex rectangle as in §1. If a face touching an internal edge has any outside vertex, it has only one internal edge. It contributes no mixed term between variable edges. If $i$ lies on $d_i$ four-edge faces, the elementary lower bound on its coefficient after adding face inequalities is $1-d_i(1-0.805)$. In particular if $d_i\le5$ we have at least $1/40$. This uses the diagonal identity in the link-space operator once, plus the difference from the identity on each incident full face. We can discard the noncofacial terms for this particular $i$.

Suppose $d_i=6$. Orient $i$ from the origin in direction 0. In this axis the two endpoints are inside. In each perpendicular direction both neighboring steps are inside too. Reflect the box if needed in each coordinate, with reorientation and translation in direction 0, to put the longer available distance in the positive direction. Thus in the neighborhood with vertex coordinates in $[-5,6]^4$ the rectangle contains the part with
$$
                     x_0\ge0,\qquad x_1,x_2,x_3\ge-1 .              \tag{1}
$$
The side restrictions ensure this even at a corner. A periodic direction allows these same lifts. Only links satisfying (1) at both ends and outside the forbidden set $K_i$ are selected. Other internal links can be held fixed during the simultaneous update. This gives **one** worst-wall enumeration, valid also when the actual rectangle has more internal edges.

### Some paths receive no update

In an update of $n$ paths as in §5 of the exterior update proof, use only $s$ paths with an allowed edge, leaving $k=n-s$ other paths unchanged. Each of their contributions is a fixed vector of norm at most one under the conditional integration. For $t=14/25$, $M=0.452$, $m_*=0.673>\sqrt M$, we have
$$
 \bar q\le A_{ns}+B_{ns}\sum_{a=1}^s u_{e_a},\qquad
 \operatorname{Var}(q\mid\mathrm{rest})\le V_{ns},
$$
$$
 A_{ns}=\frac{n+k(k-1)+skt}{n^2},\qquad
 B_{ns}=\frac{s-1+k/t}{n^2},\qquad
 V_{ns}=\frac{s}{n^4}\left(((s-1)m_*+k)^2+\frac{s-1}{2}\right).
                                                                    \tag{2}
$$
For the new cross terms in the conditional mean use $2\sqrt{u}\le t+u/t$. In the variance proof each of the $s$ centered terms now sees a sum of means of norm at most $(s-1)m_*+k$. Only pairs among the $s$ updated terms contribute a centered product. Formula (2) follows with the same covariance bound $1/4$.

### Charging the mixed terms only once

Fix $i$ and abbreviate the old $E_i',S_i$ by $E,S$. Start with coefficient $1/18$ for each of the 18 initial updates in $Y_i$. They use $n=5$ paths. For a node of weight $w$ apply (2), giving a constant $w A_{ns} E$ and a collection of terms $w B_{ns}\mathbb E[u_{e_a}|v_i|^2]$. For each child use the one-link bound
$$
                u_{e_a}\le0.103+0.44 q_{\rm child}
$$
to add a constant and pass the factor $0.44$ to the six-path update. Do this for three rounds of six-path averages, bounding the very last $u$ by $0.452$. Identical requests at the same level add their weights.

For **all levels together** sum $V=\sum w V_{ns}$ and put $P=\max_e\sum_{w:\ e\ \mathrm{selected}}w$, counting the weight of every node using $e$. If $D_w$ denotes the squared error of averaging $v_i$ in that update, the conditional product variance inequality gives $\sum w D_w\le P S$. Consequently the total error from replacing $q$ by $\bar q$ is at most
$$
 \sum w(2\sqrt{V_{ns} E D_w}+D_w)\le 2\sqrt{VP}\sqrt{ES}+PS .          \tag{3}
$$
We sum costs before the final Cauchy–Schwarz, allowing a frequently used link at one level to be scarce at another.

[The wall verifier](scripts/wilson_staple_wall.py) uses the order in [the original geometry test](WILSON_STAPLE_GAP.md#6-three-further-rounds-and-the-geometry). It ignores paths with no allowed link and checks that every remaining path can be used simultaneously with the rest. Nine of the initial 18 requests lose one path. The four levels produce respectively 69, 180, 364 and 607 distinct selected links, with the exact multiplicities and weights in [the record](data/wilson_staple_wall.json). It obtains
$$
 Y_i\le0.506 E+0.22\sqrt{ES}+0.12 S .
$$
Substitution in the sum of face inequalities gives, on the $d_i=6$ terms,
$$
 0.190 E-0.36Y_i+S\ \ge\
 \left(0.190-0.36\cdot0.506-\frac{(0.36\cdot0.22)^2}{4(1-0.36\cdot0.12)}\right)E
     =\frac{185411}{29900000}E>0.006 E
$$
when $E>0$. Together with the $d_i\le5$ case, this proves the last heat-bath bound. The [weighted inverse argument](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate) at $m=0.15$ has margin larger than $1/10000$, so in particular for supports at distance $r$ along one axis,
$$
             |\operatorname{Cov}(F,G)|
             \le 10^4 e^{-0.15r}\|dF\|\|dG\| .                        \tag{4}
$$
Here $\|dF\|^2=\sum_i\|Q_i F\|^2$.

## 4. Infinite volume

For $B=0.700$ use (4) in the [boundary interpolation](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate), uniformly in the fixed exterior values. This gives a unique Gibbs state. At either value of $B$ free boxes and tori alone can be compared using the larger periodic gap. In a large torus around a fixed support, take a vertex box of radius $R$ containing the support. Switch off all plaquette couplings meeting both its internal edges and the complement. This decouples the free law on the box. Along this interpolation the periodic estimate applies, since the coefficients can be lowered separately. The difference of a local expectation is bounded by a sum of $O(R^3)$ boundary covariances at signed or wrapped distance at least $R-O(1)$. The resulting error goes to zero uniformly in any surrounding torus with room for the box and a buffer. The same comparison applies inside a larger free box by embedding it using deletions. For homogeneous weights this proves the common limit along exhausting free and periodic sequences, with translation invariance from the periodic law. The reflection and spectral conclusions now follow as in [the preceding transfer argument](WILSON_STAPLE_GAP.md#7-physical-decay-and-replay).

## 5. From conditional updates to diffusion

The single-spin probability proportional to $e^{rt}$ on the unit $S^3$, with $t$ the first coordinate, has Poincaré gap at least **3 for every $r\ge0$**. Here is a direct proof of the estimate we need.

Set $a=1-t^2$, $w=e^{rt}a^{1/2}$, $w_1=a w$ and use probability area on the angular $S^2$. Split a smooth test function into its angular mean and a remainder with zero mean at each $t$. Both norm and Dirichlet integral split orthogonally. For the remainder $f$, the first nonzero spherical eigenvalue on $S^2$ is 2, so its energy is at least the integral of $a|f_t|^2+2|f|^2/a$ against $w$. Substitution $f=\sqrt a\,\psi$ and integration by parts give the integral of
$$
                a|\psi'|^2+(3+rt)|\psi|^2
$$
against $w_1$, with the same angular integration. For the radial part, take a first nonconstant radial eigenfunction $g$. It exists and is smooth by compact ellipticity and invariance of the radial space. Its equation is $-a g''+(3t-ra)g'=\lambda g$. Differentiating, $\psi=g'$ satisfies
$$
          -a\psi''+(5t-ra)\psi'+(3+2rt)\psi=\lambda\psi .
$$
The differential part is in divergence form with weight $w_1$. In both arguments the needed inequality, for $j=1,2$, is
$$
 \int (a|\psi'|^2+jrt|\psi|^2)\,w_1\,dt
  =\int a\left(\left|\psi'+\frac{jr}{5}\psi\right|^2+
            \frac{j(5-j)r^2}{25}|\psi|^2\right)w_1\,dt\ge0.
$$
Indeed $(a w_1)'=(ra-5t)w_1$. The boundary terms vanish by smoothness at the poles. For the remainder, $f=O(\sqrt a)$, and its quotient by $\sqrt a$ is bounded with derivative $O(a^{-1/2})$ by the Taylor expansion in polar distance. A smooth radial eigenfunction is smooth in $t$ at the endpoints by rotation invariance. This proves the claim, including the constant tilt case.

Every one-link conditional Wilson density is such a tilt. Summing its variance bound gives
$$
      \Gamma\operatorname{Var}F\le
       \sum_i\|Q_i F\|^2\le\frac13\sum_i\mathbb E|\nabla_i F|^2 .
$$
This proves the stated diffusion constants.

## 6. Replay

~~~sh
python3 -B scripts/wilson_staple_extensions.py --bits 192
python3 -B scripts/wilson_staple_extensions.py --bits 256
python3 -B scripts/wilson_staple_wall.py
~~~

The two compressed JSON files contain the integer certificate trees only. The same hashed companion dependencies as in [the first replay](scripts/wilson_four_links.py) are required. Each coefficient is replayed in a separate process because of the companion kernel caches. The numerical code checks the local implications, geometry and scalar margins. The operator inequalities, derivatives and convergence arguments here require mathematical review.
