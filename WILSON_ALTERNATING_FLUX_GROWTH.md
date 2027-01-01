# Alternating the two flux directions before the area induction

29 December 2026 · Proof for review · [Directed bounds](scripts/wilson_alternating_flux_rates.py) · [Values](data/wilson_alternating_flux_rates.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonAlternatingFluxBounds.lean) · [Spectral checks](scripts/wilson_spatial_interpolation_checks.py) · [Static sources](WILSON_STATIC_AREA_CONSEQUENCES.md)

## 1. A string tension in lattice units

For the ordinary four-dimensional $SU(2)$ Wilson integral write $p=(1-Z_{\{xy\}}/Z)/2$ on a torus with lengths $(X,Y;B,C)$, where the sign is the nontrivial twist in the $xy$ plane. Let $u$ be an upper bound on $U_4(6^3)$ with all electric sectors in Perron units at this same coefficient. The following are sufficient data for
$$
     p(X,Y;B,C)\le e^{-\sigma XY}
       \qquad(M\le X,Y,B,C\le2M,\quad M\ge384).                     \tag{1}
$$
The first row uses two additional bounds on $6^3$. All other rows use only the $u$ input. The rightmost column uses the original graph estimates and the [coefficient interpolation](WILSON_HALF_SHIFT_INTERVALS.md).

| $u$ | Additional input | $\sigma$ | $c$ in §4 | Through Wilson $b$ |
|---:|---|---:|---:|---:|
| .009706 | $U_2(6^3)\le.459$, $p(6,6;6,6)\le.0000035$ | .100 | 3.00 | 1.020 |
| .009706 | — | .082 | 3.00 | 1.020 |
| .01050 | — | .078 | 2.90 | 1.02018623 |
| .01200 | — | .071 | 2.70 | 1.02050266 |
| .01500 | — | .059 | 2.40 | 1.02103074 |
| .01800 | — | .047 | 2.16 | 1.02146430 |
| .02000 | — | .038 | 1.99 | 1.02171179 |

For spatial sides in $[M,2M]$ an energy in the sector with the odd bit along length $Y$ is at least $\sigma Y-.1/M$. Use the proof of [the static-source bounds](WILSON_STATIC_AREA_CONSEQUENCES.md) with this lower bound, including the limit to obtain
$$
         \boxed{\quad V_{\rm ext}\ge(\sigma-.1/M^2)\,r,\qquad
                    0\le W(R,S)\le e^{-\sigma RS}.\quad}           \tag{2}
$$
Here $V_{\rm ext}$ is the energy above the ordinary vacuum of two fundamental sources on the given spatial torus, $r$ their largest shortest coordinate separation and $W$ the infinite-volume rectangular Wilson half trace. The finite-size energy part extends to the alternating projected distances for a list of static charges as in that proof.

For the first row the compression and [second-moment sum](WILSON_BESSEL_FIELD_SCORE.md#1-two-uses-of-the-center-estimate) give $U_2\le.459$. The [nonzero-sector sums](WILSON_GRADE_RESPONSE.md#3-propagate-the-trace-in-the-electric-coefficient-only) bound every nonzero sector by $.011384$ and their total by $.026754$ at time two. Cubing each gives a bound on its sixth moment. Thus $p(6,6;6,6)\le .011384^2\cdot.026754<.0000035$. The same bounds hold for $0<b\le1.020$ by the positive trace scaling [before the final comparison](WILSON_MAGNETIC_INTERVAL.md#5-the-scale-in-the-spectral-test), setting the scaling factor to one. Those earlier estimates need independent review. The results here concern fixed lattice spacing.

## 2. Extending a spectator with a shorter auxiliary clock

Recall [the four readings](WILSON_FLUX_AREA_PROPAGATION.md#2-the-four-readings-needed). In either flux direction $p$ is a probability for a subset of levels. On increasing such a length $n$ to $vn$, $v\ge1$, use
$$
                p(vn)\le [p(n)(1+U_n)]^v .                        \tag{3}
$$
In either of the other two directions the twisted integral is a positive power sum bounded by the ordinary one. Keep the three other lengths fixed and increase this spectator length from $l$ to $vl$. For an earlier integer time $t<l$ let $e=U_t$, $P\ge p(l)$ with $P<1/2$. Write $1-d$ for the top twisted level's $l$th power in ordinary Perron units. This lies in $[0,1]$ by comparing arbitrarily long powers. With $k=l/t$,
$$
 \begin{aligned}
   d&\le 1-\left(\frac{1-2P}{1+e}\right)^{k/(k-1)},\\
   d&\le 2P-(1-2P)U_l+
                    [e+1-(1-d)^{1/k}]^k,\\
   p(vl)&\le \tfrac12\left[1-(1-d)^v/(1+U_{vl})\right].            \tag{4}
 \end{aligned}
$$
Indeed sum the twisted powers at $t$ to get at most $1+e$. Multiplication by the maximum level to power $l-t$ gives an upper bound for their sum at $l$, which is at least $(1-2P)(1+U_l)$. This proves the first inequality. For the second, remove the leading twisted level at $t$ and bound the remaining sum at $l$ by the $k$th power of its sum at $t$. Retain the leader alone at $vl$ for the third.

For the first two spectator lengths used below, $k=3/2$. When an upper bound $H$ on $U_{2t-l}$ is available one can subtract $(1-2P)e^2/H$ in the second line by Cauchy–Schwarz. The right side after this substitution is increasing in $e$ up to its upper estimate $E$ provided $2\sqrt E\le 3H/2$, by differentiation. The test is made before using that upper estimate. Without a subtraction, monotonicity holds directly. For $t=8$ take $H$ from the fourth clock. For $t=4$ use the subtraction only in the first row. Take $.459$ in the cube and use
$$
         D_2(6,6,12)\le 2\log(1+.459)+D_6(6,6,12)/3
$$
for the next change, by the [one-side pressure inequality](WILSON_HALF_SHIFT_AMPLIFICATION.md#4-doubling-a-chosen-set-of-sides). In all cases the right side for $d$ increases in the input $d$. The checker takes the lesser of the old and new upper bounds in forty successive updates.

## 3. Reaching side 48

Use $n=6m$ and $l=6m^2$, for $m=1,2,4$. Start with $p(6,6;6,6)\le u^{3/2}$ by the power inequality on the excited list, or use the additional input in the first row.

1. On $(n,n;l,l)$ double both spectators in succession by (4), then double one flux length by (3).
2. On $(n,2n;2l,2l)$ double both spectators again, then double the other flux length.

This gives $(2n,2n;4l,4l)$. For (4), choose $t$ equal to two thirds of the current length for $m=1$, half for $m=2,4$. The [record](data/wilson_alternating_flux_rates.json) gives the lower bound on $-\log p$ after each of the eighteen changes, with the triple of other lengths, the starting clock and the auxiliary clock. In the first row the lower bounds at the ends of the three rounds are $17.74231$, $62.31632$ and $240.94752$.

For clarity, the needed thermal bounds are computed by the following finite recursion on a spatial triple of sides six times powers of two.

* Keep bounds on the pair $(U_a,U_{2a})$ for $a=4$ times a power of two. Start at $a=4$, $6^3$ with $(u,u^2)$. One may double the clock to get the second entry and its square.
* To double a spatial length $s$ at $a<s$, use (2) and (4) of [the half-shift proof](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds), with $q$ the number of axes of length $2s$ after the change. Every such choice of axis gives the same previous triple up to permutation. For $s/a>2$ use the identical proof with $U_s\le U_{2a}^{s/(2a)}$ in place of the interpolation (5). Initialize with $U_s\le U_a$ and repeat the upper updates 48 times. The shift proof still has $2a\le2s$.
* At any requested time $T\in[a,2a]$ interpolate the pair by Hölder. At $T\ge2a$ take a power of the second entry. Take the least of the available upper bounds, independently for each entry. Dropping a candidate for lack of an earlier estimate or for being too large does not affect validity.

This supplies, for every row with its own $c$,
$$
      U_{32}(48^3)\le e^{-8c}/5,\qquad
      p(48,48;384,384)\le \exp(-48^2\sigma-5).                    \tag{5}
$$

## 4. Continuing the two estimates

First $u_m=U_{4m}((6m)^3)\le e^{-cm}/5$ for $m=8,16,\ldots$. To prove it use $u_{2m}\le 5u_m^2$ for $u_m\le10^{-6}$. For that comparison let $u=u_m$ and perform the three doubled side changes at $r=3/2$. An incoming bound $y\le2.1^2u$ on the first entry in the pair gives the initial estimate $v\le(1+y)^6-1\le7y$ on the next one. Then $x\le(7y)^{3/2}\le.04y$ and $v\le(1+y)^2(1+.04y)-1\le2.1y$. Hence after all three changes $v<10u$ and $x\le (10u)^{3/2}$. The preceding second entry is at most $y^2$, so the nonempty half-shift bound is at most $.033u$. The polynomial in that proof gives $B_3(2.1^3u,.033u)<5u^2$.

Next put $n=6m$, $l=6m^2$, $t=4m$ and $Q_m=e^{-36\sigma m^2-5}$. The estimates below apply at every such $m$.

* For any three spatial sides in $[n,8l]$, pressure enlargement at fixed $t$ from the cube of side $n$ costs at most $(24m)^3$ in $D_t$, by the [plain spatial estimate](WILSON_FLUX_AREA_PROPAGATION.md#3-two-extension-inequalities). Therefore $D_t\le (24m)^3e^{-cm}/5<.173$, maximal in this bound at $m=8,c=1.99$. It follows that $U_n\le(\exp(.173)-1)^{3/2}<.1$.
* When the spatial sides are $n,n,L$ with $n\le L\le8l$, the same bound has only one factor $24m$. Thus $U_t\le5m e^{-cm}$. With $\epsilon=U_{l/2}$ we have
$$
        \epsilon^2\le(5m e^{-cm})^{3m/2}\le Q_m/1000.
$$
Indeed $\log(5m)/m$ decreases for $m\ge8$ and the checker verifies $\tfrac32(c-\log(40)/8)-36\sigma>(5+\log(1000))/64$.
* For the long spectator step at $l$ with factor $1\le v\le8$ use [the square remainder proof](WILSON_FLUX_AREA_PROPAGATION.md#3-two-extension-inequalities), retaining $U_{vl}\le \epsilon^2$. If $p(l)\le.001$, this gives
$$
     p(vl)\le v p(l)+2v(p(l)+\epsilon)^2+\epsilon^2/2
             \le (v+.032)p(l)+.033Q_m.                             \tag{6}
$$

Starting at $p(n,n;l,l)\le Q_m$, now multiply each spectator by four **before** the two flux steps. Two applications of (6) give $18Q_m$. The two flux doublings give $(18Q_m)^4 e^{.6}\le Q_{2m}$ by (3) and $4\log18+.6<15$. This proves the induction. The smallness needed in (6) holds since $70 Q_m<.001$.

Finally, given $M\ge384$ let $m$ be largest in the sequence with $l\le M$. Target sides in $[M,2M]$ lie in $[l,8l]$. Use (6) twice, with factors at most eight, giving $70Q_m$. Enlarge the flux sides by $v=X/n$ and $w=Y/n$ respectively, to get at most
$$
         (70Q_m)^{vw} e^{.1(vw+w)} \le e^{-\sigma XY}
$$
since $\log70+.2<5$. This proves (1). Reading in a flux direction at $X=M$ gives the spectral estimate used in (2), since $D_M\le D_n\le .1$.

~~~sh
python3 -B scripts/wilson_alternating_flux_rates.py
~~~

The arithmetic replays at 160 and 256 bits. The constants are deliberately rounded down for the exponents. A lattice area law of this kind does not supply the physical-scale input for the continuum theory.

