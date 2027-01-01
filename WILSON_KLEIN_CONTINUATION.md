# Carrying a single reflected closing to later times

28 December 2026 · Conditional extension · [Single closing](WILSON_SINGLE_KLEIN_CLOSING.md) · [Triangle insertion](WILSON_TRIANGLE_INSERTION.md) · [Two time scales](WILSON_TWO_STAGE_EVEN_FOLD.md)

## 1. A propagation inequality at fixed spatial shape

At scaled spatial lengths $(1,1,B)$ use the notation of the first link, including the compact trace and momentum hypotheses. Let $G_0(B)\ge100\delta$. Assume
$$
       t\ge2B,\qquad m=t\delta\ge Q^5,\qquad
       \log(Bt)=O_d(\log Q),\qquad 1\le j\le Q^{O_d(1)}
$$
with $j$ an integer. In any common limit put $H=\exp(Y(t;1,1,B))\ge1$. For $j\ge1$,
$$
    \boxed{\displaystyle
       J((2j+3)t,B)
         \ge \frac{(J(3t,B)-e^{-m/3})_+^2}{H^3}-e^{-m/3}.}         \tag{1}
$$
The denominator has logarithm $o(m)$ by the square estimate, uniformly over the polynomial range.

Let $f(\alpha)=e^{-t h(B)}K(t,B;\alpha)$, the reflected function with its ordinary Perron normalization. It is even, nonnegative and bounded by $H$. The zero-label term is the vacuum plus a signed tail, so we use $\bar f\ge1-e^{-m/3}$. By the signed Fourier argument of [§2 of the single-closing proof](WILSON_SINGLE_KLEIN_CLOSING.md#2-both-odd-powers-preserve-the-signs), at each label there is one term or none below $\delta$ and the total absolute discarded sum is at most $e^{-m/2+o(m)}$. In Perron units each retained term has absolute value at most one. Thus telescoping $k$-th powers for $k=3,2j+3$ costs at most
$$
       k e^{-m/2+o(m)}(1+e^{-m/2+o(m)})^{k-1}\le e^{-2m/5} .
$$
The same bound includes the restoration at clock $kt$ after increasing $Q$. The zero-label error can also be taken at most $e^{-2m/5}$.

Apply [triangle insertion (1)](WILSON_TRIANGLE_INSERTION.md) to $u=v=w=f$ with $g=f^{*j}$. It gives
$$
          f^{*(2j+3)}(0)
             \ge \frac{\bar f^{\,2j-1}}{H^2} f^{*3}(0)^2 .
$$
Here $\bar f^{2j-1}\ge1-2j e^{-2m/5}$ and $f^{*3}(0)\le H^3$. The total cost from the mean and the errors at the two clocks is smaller than $e^{-m/3}$ using $H=e^{o(m)}$. This proves (1) with room to spare. The reasoning may instead use the finite groups at fixed parameters before taking limits. In particular a single bound $J(3t,B)\ge e^{-10^{-12}m}$ yields, for every such later odd clock,
$$
                       J((2j+3)t,B)\ge e^{-4\cdot10^{-12}m}          \tag{2}
$$
at sufficiently large $Q$. No assertion of monotonicity of signed traces is involved.

## 2. Shortening the tested width

Fix $d>10$ and take
$$
  \delta=Q^{-d},\qquad B=2^{\lceil(d/2+5)\log_2 Q\rceil},\quad
  T_1=\lceil Q^5/\delta\rceil,\quad T_2=kT_1 ,
$$
where $k$ is the smallest positive odd integer with $k T_1\ge QB/\delta$. Then $\delta T_2\le2QB$ for large $Q$. Assume
$$
 \begin{aligned}
     G_0(B)&\ge100\delta,\qquad
             \liminf_{\rm mesh}J(3T_1,B)\ge e^{-10^{-12}\delta T_1},\\
     G_I&\ge Q \quad\text{on the grid through }11B
            \text{ and at }B/8,B/4,B/2,B,2B,4B,8B,14T_1,14T_2 .
 \end{aligned}                                                     \tag{3}
$$
These are sufficient for the same uniform physical neutral conclusion as [the single closing](WILSON_SINGLE_KLEIN_CLOSING.md), under its other hypotheses. The conditional channel tests and all moving-state tests may be omitted in this implication.

First take $T=T_1$. Use rational $w$ between $w_0=\min(1/16,10^{-13}\delta B/P)$ and $2w_0$. Convexity of $h$ gives
$$
   h(B(1-w))-h(B)\le 2w h(B/2)\le wP/B .
$$
Indeed the bulk-subtracted leading exponent in the other direction is a limit of logs of positive sums of exponentials divided by time, with affine subtractions. The same ordered comparison as in the first link gives $G_0(s_i)\ge40\delta$. Further $T_1 h(B/2)/(QB)\le T_1 P/(2QB^2)=O(Q^{-2})$. Hence (2) of that link holds. Its equation (4) implies $h(B)\le\exp(-10^{-8}Q^5)$ since $1/w$ is polynomial.

The [intermediate continuation](WILSON_TWO_STAGE_EVEN_FOLD.md#4-producing-2-twice) uses the seven added shapes and this exponential bound to give $h(B/2)=o(\delta)$, with the same harmonic measure bound and the smaller positive exponential constant. At $T=T_2$ use $w=1/4$. Equation (2) above applies to $3T_2$ by $2j+3=3k$ for large $Q$. Thus the single-closing conditions there hold again and give $B h(B)\le e^{-10^{-8}QB}$. The pressure and dyadic arguments are unchanged.

Only one unshifted reflected **ratio** is used in (3), measured with Perron normalization. It can again be replaced by the smaller ratio to an ordinary thermal partition. Establishing such a bound at a growing physical width, and the strong and weak zero-momentum tests, remains open.
