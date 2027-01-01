# One translation per doubling scale suffices for the physical pressure test

28 December 2026 · Conditional proof for review · [Rational shears](WILSON_SKEW_AREA.md) · [Aspect comparison](WILSON_ASPECT_PRESSURE.md) · [From pressure to the selected field](WILSON_SCALE_CLOSURE.md) · [A fixed list of shapes](WILSON_FOUR_SHIFT_BARRIER.md)

## 1. A single three-dimensional shift

Use the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson model including all electric sectors. Use a common rectangular extraction with the same actual bare coefficient on every auxiliary shape at each cutoff. Assume the reference bound A6, positive transfer readings, bulk normalization and A69–76 of [the pressure comparison](WILSON_PRESSURE_DYNAMICS.md), and the field assumptions of [the two-scale passage](WILSON_TWO_CUT_SCALES.md#3-choosing-the-reference-scale-before-refinement) for the physical conclusion. Indices below can be chosen after extraction. For a uniform field application require these inputs and the relevant estimates on the same ordered limits or on every extraction needed by the selection argument.

Take $P_j=2^jP_0$ for fixed $P_0$ beyond the reference threshold. For large $j$, let $q_j=2^{k_j}$, $1\le k_j<j/4$, $a_j=q_j^{-4}$ and $t_j=a_j P_j\to\infty$. On the spatial cube of side $P_j$ take the ordinary thermal state at physical time $t_j$ and the translation through the following fractions of the spatial periods,
$$
          \beta_j=(1/q_j,\ 1/q_j^2,\ 1/q_j^3).
$$
Let $\chi_j$ be its thermal character, equivalently the ratio of the shifted partition function to the ordinary one. It is positive and at most one at finite cutoff. Use compatible ticks, so the fractions and times are exact, with the mesh limit first at each fixed $j$. Put $\ell_j=\liminf_{\rm mesh}(-\log\chi_j)$ on the indicated extraction. The use of the lower limit only needs convergence of the ordinary rectangular log ratios.

Two sufficient **open bounds** for a positive selected mass gap are as follows.

* Under the assumptions above, it suffices to have
$$
       \boxed{\qquad \sum_j a_j(1+\ell_j)<\infty .\qquad}             \tag{1}
$$
* With also the ordered-level comparison and growth inputs of [the aspect result (9)](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result), it suffices to have
$$
      \boxed{\qquad
        \sum_j a_j<\infty,\qquad
        j a_j\log(2j)\to0,\qquad
        \limsup_j j a_j\ell_j\le4/9 .\qquad}                       \tag{2}
$$

For example $k_j=\lceil(\log_2 j)/2\rceil$ gives $j^2\le q_j^4<16j^2$. A fixed positive lower bound for the character suffices by (1), even a lower bound of the form $\exp(-Cj^{1-\epsilon})$ for any fixed $C,\epsilon>0$. By (2) the ratio may be as small as $\exp(-4j/9)$, an inverse power of the physical side. One may instead choose $k_j=\lfloor j/8\rfloor$ in (1), allowing $\ell_j=O(P_j^{1/2-\epsilon})$ for any fixed $\epsilon>0$. No bound on the trace of a projected zero-momentum sector is assumed.

## 2. Exact comparison at a single cutoff

Write $P=P_j$, $q=q_j$, $t=P/q^4$. Suppress the common rounding factor converting physical units into integral ticks. Apply [the change of generators (3)](WILSON_SKEW_AREA.md#2-changing-the-clock-and-controlling-charged-levels) in each spatial direction in turn. For a closing shift with first fraction $1/q$, replace the time generator and the first spatial generator by the old time generator and $q$ times that generator minus the old spatial one. Read along the first spatial coordinate at clock $P/q$ and drop the resulting unitary closing. Read back along time. This enlarges the temporal period by $q$, reduces that spatial period by $q$ and multiplies the remaining shift fractions by $q$. The bound is in the upper direction by positivity of the exchanged transfer, including when its spatial quotient is skew.

Explicitly, with the time first, the successive upper bounds have periods and temporal closing fractions
$$
\begin{array}{c|c}
 (t,P,P,P)&(1/q,1/q^2,1/q^3)\\
 (qt,P/q,P,P)&(0,1/q,1/q^2)\\
 (q^2t,P/q,P/q,P)&(0,0,1/q)\\
 (q^3t,P/q,P/q,P/q)&(0,0,0).
\end{array}
$$
The bottom row is a cube. Every step preserves the four-volume. In particular no error from the common bulk appears, even if the unscaled bulk free energy diverges in physical units.

Let $F$ denote the limiting log partition with the full bulk subtracted, $X_j=F(P_j,P_j,P_j,P_j)$ and $c_j=P_j^4p_3(P_j,P_j,P_j)$ the dimensionless vacuum correction, as in [the rectangular calculation](WILSON_BULK_TRACE.md). Put $H_j=Y_{P_j}(t_j)$, the log trace in Perron units. The comparison gives
$$
  \boxed{\quad H_j+a_j c_j=F(t_j,P_j,P_j,P_j)
                     \le X_{j-k_j}+\ell_j .\quad}                  \tag{3}
$$
Here all $X_j,c_j,H_j$ are nonnegative. In particular (3) controls the short thermal trace including states where the translation acts trivially. A statement just about the probability of nonzero momentum on one fixed geometry would not directly give this control.

## 3. Propagating the bound

The triangular comparison in [the aspect proof §4](WILSON_ASPECT_PRESSURE.md#4-paying-for-three-finite-periods) gives $c_j\le 6a_j H_j$ for $a_j\le1/2$. Equivalently subtract each finite period in turn in the pressures with at least one infinite side. Each removal at $P_j$ costs at most $a_j^2 F(t_j,P_j,P_j,P_j)/a_j$ in units of $P_j^{-4}$ by A76. This gives the slightly different bound
$$
                 c_j\le3a_j(X_{j-k_j}+\ell_j).
$$
The second form suffices. Along the four increases $P_j\to2P_j$ the derivative of the log in a single length is at most its vacuum slope. The other three lengths are at least $P_j$, so that slope is at most the product of those lengths times $p_3(P_j,P_j,P_j)$. Integrate, obtaining $X_{j+1}\le X_j+15c_j$.

Set $B_j=1+\max_{i\le j}X_i$, starting at $i=0$. Thus
$$
        B_{j+1}\le(1+45a_j)B_j+45a_j\ell_j .                       \tag{4}
$$
For any sufficiently large fixed start $J$, iteration gives
$$
 B_n\le \exp\left(45\sum_{j=J}^{n-1}a_j\right)
                 \left(B_J+45\sum_{j=J}^{n-1}a_j\ell_j\right).
$$
Under (1) the right side is bounded and $\sum_{j\ge J} c_j<\infty$. In particular $X_j$ is bounded and $c_j\to0$. These are precisely the two inputs of [the finite choice of a scale](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result). The proof of this case needs no strict improvement of the scale exponent.

Under (2) we instead get $B_j=O(1+\log j)$, so $j a_j B_j\to0$. Equation (3) gives $\limsup j a_j H_j\le4/9$, which is [the short-clock test (9)](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result). If the level comparison is available but the strict endpoint improvement is not used, one may simply take a small strict constant, for example $\limsup j a_j\ell_j<1/100$. Indeed the bound on $c_j$ just proved and $c(u+v)\le e^{4v}c(u)$ for logarithmic length give $\limsup u c(u)\le 48(\log 2)/100<3/4$ and [the basic growth test](WILSON_SCALE_CLOSURE.md#1-statement) applies.

No step proves (1) or (2) for the Wilson law. The denominator of the translation grows along the physical sequence. A limit for each **fixed** rational shift taken at fixed time in infinite spatial volume does not imply either required uniform bound.
