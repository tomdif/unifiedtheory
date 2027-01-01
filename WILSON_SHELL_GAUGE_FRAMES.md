# Gauge rotations built from overlapping shells

28 December 2026 · Deterministic argument for review · [Earlier single frame](WILSON_RADIAL_GAUGE_COST.md) · [Application](WILSON_QUARTER_POWER_CHARGE.md)

## 1. Radial cost from total action

Use the marked vertex $0$, positive links $k=(y,z)$ and the weights $\omega_k$ of [the radial calculation](WILSON_RADIAL_GAUGE_COST.md#1-the-rotation-cost) with fixed $m\ge1$. Use a dyadic integer $M$ tending to infinity with room for the cube $B_{16M}$ in the cover. Write $E_s$ for the sum of squared plaquette chords with bases in $B_s$. There are linear infinitesimal gauge parameters $b_y(e)$ for $e\in\mathbb R^3$, equal to $e$ at the origin and zero from Euclidean radius $M$ on, with
$$
 \boxed{\displaystyle
   \sup_{|e|=1}\left(\sum_{k=(y,z)}
       |b_y(e)-\operatorname{Ad}_{U_k} b_z(e)|^2/\omega_k\right)^{1/2}
    \le \left(\frac{2\pi^2}{\log M}+O_m((\log M)^{-2})\right)^{1/2}
                 + C_m\big((1+\log M) E_{16M}\big)^{1/2}.}           \tag{1}
$$
In particular a power saving on total action pays the error. The construction averages rotations as **linear maps on the Lie algebra**, so there is no issue of projecting a matrix average back onto the group.

## 2. Paths and triangles

For sites $a,y$ write $P(a,y)$ for the ordered path product on axes $1,2,3,4$ in succession. Here $B_s$ has maximum radius $s$. For every dyadic $s$ between $1$ and $M$ choose a site $a_s$ uniformly in $B_s$, independently at each scale. Put $H_1=P(0,a_1)$ and $H_{2s}=H_s P(a_s,a_{2s})$. Let
$$
                   L_s(y)=\operatorname{Ad}_{(H_s P(a_s,y))^{-1}} .
$$
These are orthogonal maps from colors at the root to colors at $y$. Only two comparisons enter. Uniformly for $s\le M$,
$$
 \begin{aligned}
 \mathbb E_a\!\!\sum_{k=(y,z),\,y\in B_{4s}}
       \|L_s(y)-\operatorname{Ad}_{U_k}L_s(z)\|_{\rm op}^2
                               &\le C s^2 E_{16M},\\
 \mathbb E_a\!\!\sum_{y\in B_{4s}}\|L_s(y)-L_{2s}(y)\|_{\rm op}^2
                               &\le C s^4 E_{16M}\qquad (2s\le M).
 \end{aligned}                                                       \tag{2}
$$
The earlier history $H_s$ drops out in both norms. The first estimate uses the ordered-path swaps of [the single-frame estimate](WILSON_RADIAL_GAUGE_COST.md#2-transporting-the-color), now with second powers. Indeed move the last edge of $P(a_s,y)U_k$ back through all higher-axis segments. There are at most $Cs$ swaps. A fixed face can occur for at most $C s^5$ pairs $(a_s,y)$, since in the crossing direction there are two free endpoint coordinates and on each other axis at least one endpoint coordinate is fixed. Divide by $|B_s|\ge c s^4$ and use Cauchy–Schwarz on the chord sum. Changing to adjoint rotations costs at most two in norm.

For the second estimate take $a=a_s$, $b=a_{2s}$. Compare $P(a,b)P(b,y)$ to $P(a,y)$ by sorting the two lists of four coordinate segments into coordinate order, preserving the order on each axis. Segments on the same axis then combine with any backtracking deleted. Each of the at most six interchanges, of axes $\mu>\nu$ from the first and second lists respectively, sweeps a rectangle of at most $C s^2$ elementary faces. For any given interchange and any fixed face of that orientation, there are at most $C s^{10}$ triples $(a,b,y)$ using that face. Indeed on each of the **two other axes**, the coordinate is one of $a_j,b_j,y_j$ as determined by the sort order, which fixes two of twelve scalar coordinates. Each rectangle uses a given face at most once. Sum the squared chord bound using Cauchy–Schwarz over the $O(s^2)$ elementary moves, and divide the count by $|B_s||B_{2s}|\ge c s^8$. This proves the second estimate. All faces in these arguments lie in $B_{16M}$.

## 3. Interpolation

Write $r=|y|$ in Euclidean norm. Let $L(y)$ be $L_1(y)$ through $r=1$, $L_M(y)$ from $r=M$ on, and the linear interpolation of $L_s(y)$ and $L_{2s}(y)$ at parameter $(r-s)/s$ when $s\le r\le2s$. Each map has operator norm at most one. Normalize all maps by right composition with $L(0)^{-1}$, which exists and is orthogonal.

For any edge meeting the radius-$M$ ball, first hold the interpolation coefficients at the values for $y$ and compare the two endpoint maps with transport. This term is bounded by the corresponding convex average of the first differences in (2). Next change the interpolation parameter at $z$. Each interval $[s,2s]$ crossed in moving from $|y|$ to $|z|$ costs at most $\|L_s(z)-L_{2s}(z)\|_{\rm op}/s$, since the radii differ by at most one. Only a bounded number of scales occur per edge, and in all these terms the endpoints are in $B_{4s}$ and $\omega_k\ge c_m s^2$. Thus (2) gives
$$
   \mathbb E_a\!\!\sum_{k\text{ meeting the ball}}
        \frac{\|L(y)-\operatorname{Ad}_{U_k}L(z)\|_{\rm op}^2}{\omega_k}
                          \le C_m(1+\log M)E_{16M}.
$$
Each scale uses the first estimate times $O_m(s^{-2})$ and the second times $O_m(s^{-4})$. The common right normalization preserves both norms. Choose a realization no worse than this mean.

Set $b_y(e)=\phi(y)L(y)e$ with $\phi$ the scalar cutoff equal to one through radius one, zero from $M$ on, and $\log(M/r)/\log M$ between. Split each link difference into the scalar difference times $L(y)e$ and the transported map difference times $\phi(z)$. The former costs at most the [scalar radial bound](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant) in norm and the latter costs at most the square root of the last display. This proves (1). As in the earlier proof, the estimate uses no derivatives of the choice of paths or frames as functions of the gauge field.
