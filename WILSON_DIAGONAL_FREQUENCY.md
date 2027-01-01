# A diagonal integral covering all readings of a raw box

27 December 2026 (New York) · Proof for review · [One fixed event](WILSON_THRESHOLD_DENSITY.md) · [Jacobi coefficients](WILSON_JACOBI_LIMIT.md)

## 1. A reference built from ordinary probabilities at one separation

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson law, and the one-reference pressure hypothesis at the actual bare coefficient of each cube, as in companion A6 and N1. Section 3 uses the results and arguments N1, N30–31 and N34–44 in the companion directory [physical/nuclear](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/nuclear). These are inputs for review. We need no field limits until §4. As in N30, use a fixed unit containing a multiple of four ticks and dividing the period. For periods divisible by four original units, one can take four original units. The period and mesh density in **these** units are $P,D$. Assume $P$ large, then $D$ sufficiently large for $P$.

Take the raw links with both endpoints inside a centered closed cube of fixed integer radius $w\ge1$. Use a fine site at its center. The calculation also works with the tangent links of the boundary alone. Write $da$ for product probability Haar on this box graph. For $i=1,\ldots,4$, let $p_{i,T}(a,b)$ be the joint density of the reflected pair of boxes with **center separation** $T$ on axis $i$, matching the variables by reflection and reversing the appropriate links. In particular
$$
       C_{i,T}(F)=\int\overline{F(a)}F(b)p_{i,T}(a,b)\,da\,db
$$
is the usual reflected pairing. Fix one sufficiently large **even** integer $h$ independent of $P,D$, bigger than $2w+2$ and large enough for all four N1 bounds. With $\Gamma$ the group of 16 reflections in coordinate planes through the center, set
$$
 B(a)=\left(\sum_{i=1}^4\sum_{\gamma\in\Gamma}
             p_{i,h}(\gamma a,\gamma a)\right)^{1/2},\qquad
 K=\int B(a)\,da,\qquad q(a)=B(a)/K .
$$
Only this one center separation is needed to define the weight. All densities have their positive continuous versions. We claim
$$
 \begin{gathered}
     1\le K\le C,\qquad
     s_i(j)=\int\frac{p_{i,h+j}(a,a)}{q(a)}\,da\ \le C
          \qquad (0\le j\le P-2h),\\
     \boxed{\displaystyle
      0\le\limsup_D [s_i(j-1)-2s_i(j)+s_i(j+1)]
                        \le C(h+j)^{-4},\quad 1\le j\le P/2-h .}    \tag{1}
 \end{gathered}
$$
These are **trace** estimates. For instance at each cutoff the last expression inside brackets is the sum of the corresponding nonnegative differences for a complete orthonormal basis of $L^2(q\,da)$. It includes all degrees of freedom in the box. We will also use this single sequence of ordinary integrals as a test for a selected continuum gap.

## 2. The trace and the axis bound

At separation $T$ strictly between $2w$ and $P-2w$, split each free gap in half and absorb the factors into the two ends of the box insertion. In a transfer eigenbasis with positive eigenvalues the pairing is a sum of squares of the resulting matrix elements divided by the partition function. Any zero eigenvalues disappear. At the reference time $h$, let $v_i(a)$ denote the resulting vector for evaluation at $a$. For precision one can first use normalized indicators shrinking to $a$. Their vectors are Cauchy by continuity of $p_{i,h}$, so $v_i$ is norm continuous,
$$
       \langle v_i(a),v_i(b)\rangle=p_{i,h}(a,b).
$$
The sum of squares at $h+j$ differs by the factors $x^j$ with $x=\exp(-E)>0$ for the **signed** physical energy differences in the eigenbasis. This holds also for the point densities. Indeed the same indicators converge in the weighted norm at the new time, and componentwise convergence identifies the components there. Denote the nonnegative diagonal multiplication by $x$ by $X$.

The integral of $\sqrt{p_{i,h}(a,a)}$ is at least one by applying the triangle inequality to $\int v_i(a)\,da$. It is bounded above by N1, applied to shrinking balls using the continuous reference there, or by the two endpoint bounds and convexity in N31. This proves the bounds for $K$. In particular $q$ is a probability invariant under $\Gamma$. At both $h$ and $P-h$, the diagonal densities are at most $K^2 q(a)^2$, since the other endpoint reverses the orientation of the same box. This remains true in between by convexity. It proves the first line of (1).

Define the positive measure $\mu_i$ by integrating the spectral measure of $X$ at $v_i(a)$ against $da/q(a)$. Its $j$th moment is $s_i(j)$. With $F$ a bounded complex reading, the spectral measure $\mu_{i,F}$ at $\int F(a)v_i(a)\,da$ satisfies for every nonnegative Borel $f$
$$
                   \int f\,d\mu_{i,F}
              \le \|F\|_{L^2(q\,da)}^2 \int f\,d\mu_i .             \tag{2}
$$
Apply Cauchy–Schwarz to each component and sum. Equality after summing the left side over any orthonormal basis follows by Parseval, extending the vector map by continuity and using finite components first. This proves the trace assertion and positivity at finite cutoff. Also, for any box readings $F,G$, the complex axial bound with real part between $h$ and $P-h$ and any real transverse displacement on the grid is
$$
                K^2 q(|F|)\,q(|G|).                                \tag{3}
$$
Here $q(|F|)=\int |F|q\,da$. This follows by splitting the two free gaps as in N32, using the diagonal bound and the triangle inequality. Transverse translations are unitary. The imaginary shift only multiplies the terms by phases.

## 3. Why summing the fourth-power estimate costs no dimension

A straightforward use of N34 would lead to the integral $\int\lambda(a)^2/q(a)\,da$, where $\lambda$ is the generally different reference used in the proof of the translation disk N30. A uniform bound on that integral has not been assumed. Instead, for $M\ge1$ and
$$
                q(|F|)\le1,\qquad \lambda(|F|)\le M
$$
we claim the stronger dependence
$$
  \limsup_D\ \sup_F
       [C_{i,T-1}(F)-2C_{i,T}(F)+C_{i,T+1}(F)]\le C M T^{-4},
                  \qquad h+1\le T\le P/2 .                         \tag{4}
$$
The constant is independent of $M\ge1$ fixed before extraction. We can include all center reflections in $\lambda$ as in N30. The bound allows arbitrarily concentrated readings, bounded at each cutoff.

Here is the change to the proof of N34. Split first into real and imaginary parts and the 16 reflection parities. Both norms above are preserved as upper bounds. For one such real part with fixed parities use the notation $f(v)=\mathbb E[F\tau_v F]$. At a transverse separation with largest circular coordinate $R$ and zero $j$th coordinate, N30 bounds the analytic limit of $f(v+ze_j)$ on $|z|<cR$ by $C M^2$. On the portion $|\Re z|\ge h$ we have instead $C$ by (3), the real reflection parity and analytic uniqueness. Decrease $c$ below $1/4$ if needed. These statements hold on a common further extraction at fixed $P,M$.

Use the rectangle $|\Re z|\le h$, $|\Im z|\le L=cR/2$. For $z=x+iy$ the harmonic function
$$
         H(z)=\sqrt2\cos(\pi x/(4h))
                          \frac{\cosh(\pi y/(4h))}{\cosh(\pi L/(4h))}
$$
is nonnegative on the boundary and at least one on the horizontal sides. For all sufficiently large $R$, depending only on $c,h$, the rectangle lies inside the disk and $H\le1/2$ on $|y|\le L/2$ in the rectangle. Apply the maximum principle for $\log|f|$ with majorant $\log C+2H\log M$. Combining with (3) gives
$$
                 |f(v+ze_j)|\le C M\qquad (|z|\le cR/4).           \tag{5}
$$
This is uniform in $M$ even though the initial disk was obtained at fixed $M$. Apply the rest of the fourth-power proof to $F/\sqrt M$. To detail the uniformity:

* For that reading the axial and disk bounds are now absolute constants. The spectral representation N35 is available for the finitely many directions and transverse characters after extraction. It uses parity to combine the two signed orientations. The mass at a fixed early clock $H_0>h+2$ is bounded by (3).
* Write $b=H_0+2$ and $\beta=(2b+1)/(2b+3)$. The combination with coefficients $(1,-1-\beta,\beta)$ at $b,b+1,b+2$ cancels the constant and quadratic terms. By evenness and (5) for the rescaled reading its absolute value is at most $C(1+R)^{-4}$ at transverse separation $R$. Use (3) at the bounded exceptional separations. Thus the sum of absolute values on the three-torus is bounded. Fourier inversion and the positive multipliers N38–40 bound the contribution per momentum to the centered difference by $C/(P^3 T)$ for large $T$.
* Put $\mathcal M=1+\max_{i,T}T^4\mathcal D_i(T)$ for the rescaled centered differences at integer $H_0+2\le T\le P/2$. As in N41–42 take the second difference along a different axis at separation $S=\lfloor T/2\rfloor$ on axis $i$. On a circle of radius $r=cS/8$ in the other axis multiply by $(1+z^2/r^2)^4$. Where $|\Re z|\ge H_0+3$, spectral positivity bounds the original difference by $C\mathcal M|\Re z|^{-4}$, and on the rest use (5) after rescaling. Since $|1+z^2/r^2|=2|\Re z|/r$ on the circle, the value at zero has modulus at most $C\mathcal M S^{-4}$. This bounds the transverse multiplier $2(1-\cos p_j)$ at clock $S$ on axis $i$.
* At $|p|_\infty\le A/T$ use the per-momentum bound. On the complement the sum of transverse multipliers is at least $c_1 A^2/T^2$. The time difference at $T$ has multiplier at most $C T^{-2}$ times the undifferenced one at $S$ by N43. Therefore $T^4\mathcal D_i(T)\le C_1 A^3+C_2\mathcal M/A^2$. Bounded early times use (3). Fix $A$ large to absorb the last term.

All constants are independent of $M,P$. Return to the original reading by positivity and Cauchy–Schwarz on the fixed finite sum. Extraction on a sequence approaching the supremum gives (4).

Let $d_{i,T}(a)$ denote the corresponding centered difference of the diagonal densities. It is nonnegative and at most $C q(a)^2$ by §2. Split the box into the sets $\lambda/q\le1$ and $2^{k-1}<\lambda/q\le2^k$ for integers $k\ge1$. In the first set use $k=0$. For each fixed $k$ equation (4) gives
$$
      \limsup_D\sup_{a\ \mathrm{in\ set}\ k}
                 d_{i,T}(a)/q(a)^2 \le C\,2^k T^{-4}.
$$
Indeed use indicators of shrinking balls divided by their $q$ probability, with $M=2^{k+1}$, and continuity at the given cutoff. Integrate against $q\,da$ on a finite prefix before removing the mesh. At every cutoff $\sum_k 2^k q(\mathrm{set}\ k)\le 1+2\int\lambda\,da=3$. The tail after $k_0$ has $q$ probability at most $2^{-k_0}$ and the crude bound suffices there. Let $k_0\to\infty$ at fixed $P,T$. This proves (1).

## 4. The gap test on ordinary probabilities

Take a common ordered limiting sequence $s(j)$ for **one** axis chosen as time. By (1) and positivity, at fixed integer orders the moments converge to those of a finite positive measure $\mu$ on $[0,1]$. Indeed the next moment gives uniform integrability and the limit has all moments bounded by one common constant. In energy $E=-\log x$ one has
$$
                     \mu(0<E\le v)\le C v^2,\qquad 0<v\le1.         \tag{6}
$$
To see it, the multiplier of the centered difference is $(1-x)^2 x^{j-1}$. At $v/2<E\le v$ with $j=\lceil1/v\rceil$ it is bounded below by a constant times $v^2$. Apply (1) and sum the resulting dyadic bounds. A stationary mass at $x=1$ is allowed.

In addition impose the reconstruction, projection and sampled-word hypotheses of [the fixed event theorem](WILSON_THRESHOLD_DENSITY.md) along this same extraction. Use energy units reciprocal to our chosen unit. Write $g$ for the unselected positive spectral edge as in [the local event argument](WILSON_LOCAL_EVENT_SPECTRUM.md). Then
$$
             \boxed{\quad \mu(dE)\ \ge c_J\,dE
                \quad\text{on each compact interval }J\subset(g,\infty),
                    \quad c_J>0 .\quad}                            \tag{7}
$$
Indeed put the center of the positive box at time $h/2$. Any $M>g$ is visible to some strict word inside the box by [the common-zero argument](WILSON_LOCAL_EVENT_SPECTRUM.md#1-which-gap-is-determined). The projection and fixed-level approximation in [§3 of the interval proof](WILSON_THRESHOLD_DENSITY.md#3-getting-an-event-that-works-for-every-width) give one bounded reading of sup norm one with spectral measure bounded below by $c\,dE$ on an open neighborhood of $M$. One can stop before private randomization. The proof there only needs such a word, even when the selected edge is higher. By (2) this lower bound passes to $\mu$ in any ordered limit, using fixed moments and domination on polynomials squared. For the boundary version first integrate the interior conditionally on the boundary links. This preserves the sup bound and the pairings at every delay, since no plaquette containing a strictly interior link uses a link outside the closed box, and the two boxes are disjoint. A finite cover now gives (7).

Here are consequences:

1. A zero lower density, $\liminf_{u\downarrow0}u^{-1}\mu(|E-M|<u)=0$ at just one positive $M$, would give selected gap at least $M$.
2. The Jacobi coefficients from the moments $s(j)$ obey $e^{-g}\le4\liminf_n a_n\le1$ by [the same interval theorem](WILSON_JACOBI_LIMIT.md). After pushing forward by $4x(1-x)$, any failure of $a'_n\to1/4$, $b'_n\to1/2$ would imply selected gap at least $\log2$ in these units. All limits of moments here use one common extraction before taking the coefficient order to infinity.
3. With no continuum hypothesis, (2) and (6) simultaneously bound the low-energy trace over **every** orthonormal family in the indicated box norm. The bound also applies to all unit-sup readings. In particular no list of test words, intermediate resolutions, or independent randomizers is needed to define $s_i$.

The fixed-clock reference uses only ordinary two-box densities on the original four-cube. Equation (6) still allows a massless continuous component of arbitrarily small weight. We have no point of zero lower density for Wilson from (1), nor a strict recurrence bound in the limit.

