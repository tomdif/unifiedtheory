# A common gauge with simultaneous path bounds

27 December 2026 (New York) · Proof for review · [Frame recursion](WILSON_OVERLAPPING_COLOR_FRAMES.md) · [Local transverse gauge](WILSON_LOCAL_TRANSVERSE_GAUGE.md)

## 1. A polynomial range of lengths

Use the four-dimensional homogeneous $SU(2)$ Wilson law and set
$$
        B=\sqrt b=1/h,\qquad \varepsilon=10^{-9},\quad A=B^\varepsilon .
$$
Here and in the following estimates, *overwhelming probability* means that for every fixed $D>0$ the failure probability is at most $C_D B^{-D}$ for all sufficiently large $B$. Constants and thresholds may depend on $D$. Use a specified cube of $m$ sites in each direction with
$$
                B^{1/2}\le m\le B^{6/5},\qquad
                    \min\text{ period}>100m .
$$
The conclusions are uniform in these choices. There is a gauge with link quaternions $u$ in this cube such that with overwhelming probability for every coordinate path of length $1\le r\le m$ along a single axis inside the cube,
$$
                   \boxed{|1-u_{\rm path}|\le C h A r^{5/8}.}        \tag{1}
$$
In particular every link is within $ChA$ of identity with the correct quaternion sign. More generally the construction controls coordinate paths consisting of a bounded number of segments. Use adjacent frame changes to pass from one segment to the next.

On the enlarged region needed below, simultaneously for every rectangle of side lengths at most $12m$ and longest side $r$,
$$
                         |1-U_{\rm rect}|\le C h A r^{5/8}            \tag{2}
$$
with overwhelming probability. Indeed for each fixed moment exponent the [strip argument (11) and extension §9](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary) bounds the corresponding norm by $C_q h r^{5/8}$. Use exponent loss $1/16$ there and tile when the period margin is insufficient just as in [the moment proof §2](WILSON_OPTIMAL_GAUGE.md#2-higher-moments-in-the-joining-procedure). This still works because $m\ge B^{1/2}$ absorbs logarithms and $12m<b/16$ eventually. There are polynomially many rectangles in the relevant lift of bounded multiple of $m$, including all translates used by the recursions. Apply Markov with an arbitrarily large fixed moment depending on $D$ and $\varepsilon$. The same proof permits polynomially many further translates. The argument provides no useful small numerical threshold on $b$.

## 2. Keeping the path estimate on all shorter scales

Use the [frame recursion (2)](WILSON_OVERLAPPING_COLOR_FRAMES.md#2-recursion) starting with just the orthogonal path frames $A_3(x,y)=P(x,y)$ at radius three. Here $P(x,y)=\operatorname{Ad}_{p_{yx}^{-1}}$ transports from $y$ to $x$, with $p_{yx}$ the ordered coordinate path from $y$ to $x$. For dyadic multiples $s$ of three, double up to the first $R\ge2m$. On (2) the same exchange argument gives
$$
          \sup_{|x-y|_\infty\le s}
                 \|A_s(x,y)-P(x,y)\|_{\rm HS}\le C h A s^{5/8}.      \tag{3}
$$
It is enough to take all centers and sites occurring in the recursive computation and the comparisons for a fixed root $y_0$ in the specified cube. The sum of the previous scale radii is at most $R$, so all lie within a fixed multiple of $m$. In a path comparison, sorting the at most two ordered lists of segments of lengths at most $3s$ uses a bounded number of the rectangles from (2). The quaternion estimate passes to the adjoint with cost at most $\sqrt8$. The recursion adds these bounds over a geometric series.

For two sites $x,x'$ in the patch of radius $s$ with $|x-x'|_\infty=r$, measure the discrepancy
$$
             \|A_s(x,y)-P(x,x')A_s(x',y)\|_{\rm HS}.
$$
For a starting comparison at radius $s\asymp r$ this costs $C h A s^{5/8}$ by (3) and one coordinate path comparison. For $r<3$ start at three. When $s$ is at least $r$ and we pass to $2s$, the maximum at fixed separation $r$ increases by at most
$$
                             C h A\,r\,s^{-3/8}.                      \tag{4}
$$
Indeed use the common minimum of the two averaging weights $w_s(x-z),w_s(x'-z)$ on the overlap. At each such $z$ the previous discrepancy applies with a common right multiplier $P(z,y)$, hence unchanged norm. The two lists of leftover weights have the same mass, bounded by $C r/s$ by translating the uniform cube. For either list subtract the same $P(x,y)$ after the transport to $x$. Each comparison costs $C h A s^{5/8}$ by (3) and path exchanges, giving (4). For every pair at the doubled radius this is valid even near the patch boundary. Thus one can use suprema over the finite descendant lists of patches. Summing (4) from the first radius at least $r$ gives
$$
                 \|A_R(x,y_0)-P(x,x')A_R(x',y_0)\|_{\rm HS}
                                               \le C h A r^{5/8}
$$
for the sites of the original cube.

## 3. Lift and sign

Since $hA m^{5/8}=o(1)$, (3) makes the final frames uniformly close to rotations. Take polar factors $O_x$ and lift them as $O_x=\operatorname{Ad}_{g_x^{-1}}$ with $g_x$ close to $p_{y_0x}$, as in [the polar argument §3](WILSON_OPTIMAL_GAUGE.md#3-passing-to-genuine-rotations). Use that argument's Lipschitz estimate on the two matrices just compared. This gives the bound $C h A r^{5/8}$ for the adjoint discrepancy of the transformed coordinate path. For a straight path the ordered path used in either direction is exactly the inverse of the reversed one. In quaternions the transformed path is already $o(1)$ from identity, since replacing both lifts by the original coordinate paths costs $O(h A m^{5/8})$ and the remaining loop sorts by (2) at the same cost. Hence the adjoint estimate gives (1), using $|1-q|\le\sqrt 2|\operatorname{Im}q|$ when $\operatorname{Re}q\ge0$. On failure of the polar construction use any fixed measurable fallback.

This construction controls a path according to its **own** length within a larger cube. The bound at the largest scale alone would not give the local smoothing estimate needed next.
