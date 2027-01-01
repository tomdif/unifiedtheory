# Eliminating a large harmonic drift on growing Wilson tiles

27 December 2026 (New York) · Proof for review · [Conditional density](WILSON_INTERIOR_DENSITY_COMPARISON.md) · [Empirical estimates](WILSON_POLYNOMIAL_TILE_LAW.md)

## 1. Claim about the random exterior

Take any polynomial-size deterministic list of embedded tiles $[-4s,4s]^4$, with $s=\lfloor B^{1/100}\rfloor$, $B=\sqrt b$ and $A=B^{10^{-9}}$. For each use the boundary data, section and conditional **Gaussian** center $H=d_1 y^0$ of [the density comparison](WILSON_INTERIOR_DENSITY_COMPARISON.md). Under the ordinary Wilson law the boundary conditions of that comparison hold and, simultaneously with overwhelming probability,
$$
              \boxed{\max_{x\in[-2s,2s]^4,\ i<j}
                            |H_{ij}(x)|\le C A s^{-1/8}.}             \tag{1}
$$
This is a property of the exteriors as sampled. No estimate of this size is claimed for every imposed boundary.

## 2. Centered fluctuations and actual line tests

Set $r=\lfloor s^{1/4}\rfloor$. In the Gaussian integral $Z^0=d_1 y-H$ has a projection covariance in each color. Thus, with overwhelming probability, all its entries are bounded by $C A$ and each of its length-$r$ averages on a line of faces of fixed orientation is bounded by $C A r^{-1/2}$. Indeed for a line the variance of the average in any coordinate is at most $1/r$ by contraction, and there are polynomially many positions. The complement costs a polynomial times $e^{-c A^2}$. Apply [the conditional upper comparison (1)](WILSON_INTERIOR_DENSITY_COMPARISON.md#1-conditional-law-and-frames) to these failure events on the chart. Integrate over the exteriors meeting its boundary hypothesis. Failure of the coordinate conditions for the actual sample has overwhelming-probability control by §2 there. This proves the same bounds on $d_1 y-H$ in the section of each actual sample, simultaneously for the list.

On that same high probability event the actual scaled face values in the section have maximum at most $C A$ by the face Laplace bound. In particular $\|H\|_\infty\le C' A$ on the tile since the pointwise approximation to $d_1 y$ costs $O(hs^{18})$, $h=B^{-1}$. We also need cancellation along a line for the actual faces.

Choose the face axes $i,j$ and one remaining axis $\lambda$. On the crossing with axis $i$ as time, take the line of faces with bases $x+a\hat\lambda$, $0\le a<r$, lying in the tile. For the ordered orientation $ij$, these are tested $j$ slots. Transport their scaled imaginary parts to $x$ along the initial $\lambda$ links, using the normalized noisy midpoints on those links. These are untested slots. By [conditional domination (2)](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) the sum in each direction at $x$ is sub-Gaussian with variance parameter at most $r$ after scaling by $B$. Hence the vector average has norm at most $C A r^{-1/2}$ with overwhelming probability. The event can be tested in the original frame before any field-dependent gauge choices. Formula (3) of that result gives simultaneous chord errors at most $C h A$ for the noisy link replacements by a union bound. With face norms at most $C A$ the cost of reverting to actual transports in the scaled average is at most $C r h A^2$.

Express the transported sum in the section. Its norm is unchanged. Each link of the section is within $C h s^2 A$ of identity on the event of [the loop sorting estimate §2](WILSON_INTERIOR_DENSITY_COMPARISON.md#2-the-actual-sample-usually-meets-the-coordinate-conditions). Dropping those transports in this frame costs at most $C r h s^2 A^2$ in the scaled average. Thus the line averages of $d_1 y$ and then those of $H$ have norm at most
$$
            C(A r^{-1/2}+r h s^2 A^2+h s^{18})\le C' A s^{-1/8}.
$$
We can use auxiliary noises for all requested lines since the assertions with actual transports after the comparison depend only on the original sample. Union bounds over polynomially many lines suffice. Nothing here conditions the actual Wilson field on a collection of noisy measurements during the Gaussian density comparison.

## 3. A harmonic function is nearly constant over the line

We give the needed interior estimate. For a scalar harmonic component $u$ with $|u|\le C A$ as above, extend it by zero beyond its defined sites. For a starting point in $[-(5/2)s,(5/2)s]^4$,
$$
            |u(x)-\mathbb E_x u(W_s)|\le C A e^{-c s}
$$
for continuous-time nearest-neighbor walk with rate one per signed step. Stop the walk on exiting $[-3s,3s]^4$ and use harmonicity and the martingale property up to that time. The probability of exit before time $s$ is at most $C e^{-c s}$, by applying the exponential martingale in each signed coordinate at a sufficiently small positive parameter, whose rate exponent is $2(\cosh t-1)$. Rounding the boundaries inward affects only the constant. Harmonicity holds throughout by [the interior equation §4](WILSON_INTERIOR_DENSITY_COMPARISON.md#4-density-comparison-and-the-curl-covariance).

The total variation distance between the unrestricted walk distributions from two neighboring sites at time $s$ is at most $C/\sqrt s$. One proof uses the single differing coordinate, a Poisson mixture of lazy symmetric line walks at rate four. At $n$ such steps its one-dimensional law is $4^{-n}\binom{2n}{n+j}$, whose distance to its unit translate is the maximum atom by unimodality, at most $C/\sqrt{1+n}$. Average over the Poisson variable using Chebyshev below half its mean. The other coordinates have a common product law. Therefore neighboring values in the interior range differ by at most $C A/\sqrt s$.

Over a line of length $r$ starting at any requested $x$ the total variation in the values is at most $C A r/\sqrt s\le C A s^{-1/4}$. Use the line average bound of §2. This proves (1) in each component and hence for the vector, without any assumption of a stationary Gaussian exterior.
