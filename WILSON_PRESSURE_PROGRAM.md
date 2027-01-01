# A joint pressure comparison on integer boxes of side up to sixteen

26 December 2026 (New York) · Proof for review · [Interval checker](scripts/wilson_pressure_program.py) · [Results](data/wilson_pressure_program.json) · [Search](scripts/wilson_pressure_search.py) · [Finite algebra](UnifiedTheory/Audit/WilsonPressureProgram.lean) · [Infinite continuation](WILSON_PRESSURE_GROWTH.md)

## 1. Input and conclusion

Fix one isotropic action on periodic boxes. Assume that in each of the four directions the unnormalized partition function is the trace of powers of a positive semidefinite transfer, with nonzero top eigenvalue and finite traces at the clocks used. Use identical normalization per site in all directions. For a spatial triple $c$ let $Q_c$ be the transfer divided by its largest eigenvalue. Include all sectors, subtract a single top state and set
$$
  U_i(c)=\operatorname{Tr}(Q_c^i)-1,\qquad D_i(c)=\log(1+U_i(c)).
$$
The argument needs symmetry of the **raw** log partition per site $F$ in all four lengths. It applies to ordinary Wilson and heat-kernel transfers. All clocks are integer. There is no renormalization assumption.

Write $J(c)=D_9(c)-(9/16)D_{16}(c)$. The following are sufficient implications, with the left column as the only action-specific input. The last column includes the full residual of the linear combination.

| Upper bound on $U_4(6^3)$ | Witness | Number of positive multipliers | Upper bound on $J(16^3)$ |
|---:|---|---:|---:|
| .01050000 | [A](data/wilson_pressure_dual_1050000.json) | 1166 | .0212859660 |
| .01043000 | [B](data/wilson_pressure_dual_1043000.json) | 1155 | .0207379250 |
| .01020000 | [C](data/wilson_pressure_dual_1020000.json) | 1187 | .0190346348 |
| .00923402 | [D](data/wilson_pressure_dual_923402.json) | 1134 | .0130733233 |

The main gain comes from reusing a single variable for every reading of the same box. For example, the shape with lengths $6,9,11,14$ constrains the thermal profiles on four different spatial triples. Each is an actual spectral profile. It cannot be replaced independently at every clock by the worst distribution for just that clock.

## 2. Linear inequalities on the log traces

Suppress $c$ and put $y(x)=\log(1+e^{-x})$. The usual convexity inequality is $2D_{i+1}\le D_i+D_{i+2}$. Two further homogeneous inequalities use a certified upper bound $U_a\le e^{-az}$, $z>0$, on a given triple. They hold also for $U\equiv0$, so suppose all the excited traces are positive.

**Ratios of successive clocks.** Put
$$
   \kappa_i=\max\left\{\frac{y((i+1)z)}{y(iz)},\
        \begin{cases}(a-i-1)/(a-i)& i<a,\\ 0&i\ge a.\end{cases}\right\}.
$$
Then
$$
                       D_{i+1}\le\kappa_i D_i .                    \tag{1}
$$
For $i\ge a$ the standard power inequality gives $U_i\le e^{-iz}$. Whenever this last inequality holds, set $x=\log U_i\le-iz$ and $L(x)=\log(1+e^x)$. We have $U_{i+1}\le U_i^{1+1/i}$. For $\beta=1+1/i$ the ratio $L(\beta x)/L(x)$ increases on $x\le0$, since $L'/L$ is positive and decreasing. To see the latter claim, its reciprocal $B=L/L'$ has derivative $1-e^{-x}L(x)>0$. This gives the first entry of the maximum. If $i<a$ and $x>-iz$, convexity of $\log U$ gives
$$
 \log U_{i+1}\le -(i+1)z+\theta(x+iz),\qquad\theta=(a-i-1)/(a-i).
$$
On $x\ge -iz$ the affine right side is at most $x$. Its composition with $L$ has derivative at most $\theta L'(x)$. Integrate from $-iz$ and use both entries of the maximum to get (1).

**Midpoint with a tangent.** If $U_i\le C$, $C>0$, and $0<v\le1$, set
$$
 b=\frac{1+C v^2}{2v(1+C v)},\qquad
 h=\frac{\log(1+C v)-b\log(1+C v^2)}{\log(1+C)} .
$$
For every positive integer $l$ we have
$$
                   D_{i+l}\le hD_i+bD_{i+2l}.                       \tag{2}
$$
The coefficients are chosen at a hypothetical ratio $U_{i+2l}/U_i=v^2$. The ratio need not be close to the actual one.

Indeed put $s=D_i$, $d=D_{i+2l}/D_i\in(0,1]$, $x=L^{-1}(s)$ and $r=L^{-1}(ds)$. The midpoint inequality on $\log U$ bounds $D_{i+l}/s$ by
$$
               f(s,d)=L((x+r)/2)/s .
$$
This is increasing in $s$ with $d$ fixed. The sign of $\partial_s f$ is the sign of
$$
      [B(x)+B(r)]/2-B((x+r)/2)\ge0,\qquad
      B''(x)=e^{-x}[L(x)-L'(x)]>0 .
$$
Here $L(x)>L'(x)$ follows from $\log(1+u)>u/(1+u)$ for $u>0$. We may thus set $s=\log(1+C)$. At fixed $s$ the derivative in $d$ equals $L'((x+r)/2)/(2L'(r))$. Its logarithmic derivative in $r$ is
$$
       \tfrac12[1-L'((x+r)/2)]-[1-L'(r)]\le0
$$
because $r\le x$. Thus $f$ is concave in $d$. Its tangent at $d=\log(1+C v^2)/\log(1+C)$ has slope $b$ and intercept $h$. This proves (2). In particular the log trace itself never had to be assumed log convex.

The proofs also work for $i<j<k$ with the appropriate interpolation weights in place of $1/2$ in (2). The finite calculation uses just the stated midpoints.

## 3. Getting each cap in the witness

Here are details to reproduce the rates $z$ used in (1) and (2). If the reference clock is $a$ and the current nominal side is $s>a$, use
$$
 H_v(a)=vD_a-D_{va},\qquad h_v(x)=v y(x)-y(vx).
$$
The state of the computation is $H_{s/a}(a)\le h_{s/a}(az)$. All side lengths may be clipped to a fixed target triple with minimum side at least six. The index $s$ in $H_{s/a}$ stays nominal throughout.

We recall the [binary comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks). For thermal probabilities at $a$ the cost is minus the log of their $v$-power sum. The state implies $U_a\le e^{-az}$. In fact the probability list whose cost we match at $v=s/a$ has largest atom greater than $1/2$. Merging all other atoms gives a binary list of at least that power sum. Hence the actual largest atom is at least the larger atom of the matching binary list with odds $e^{-\xi}$, $\xi\ge az$. For $w>v$ the actual cost is at most $h_w(\xi)$, and for $1<w<v$ it is at least $h_w(\xi)$. For a short proof take $p_i^{v-1}$ with probabilities $p_i$ and use the convex function $x^{(w-1)/(v-1)}$ above $v$, or its negative below. Subtract the tangent at the smaller binary atom raised to $v-1$. The affine part has identical expectation. The residual at the largest actual atom already supplies at least the full binary residual. The point mass case follows directly.

One can advance to any clock $a\le t<s$ and order $k/t$ with $k\ge s$ at the same rate, by subtracting $(k/t)H_{t/a}(a)$ from $H_{k/a}(a)$ and using these two inequalities. For a spatial change from $s$ to $k>s$ at fixed $t$, symmetry and monotone pressure give
$$
           H_{s/t}(t;\mathrm{new})\le H_{k/t}(t;\mathrm{old}).
$$
For the exact identity see [the one-side comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side). Thus an upper bound $h_{k/t}(tz)$ can be inverted at the old order $s/t$ to produce the new lower parameter. A clipped step costs at most as much since $h_v$ increases in $v$. A frozen side costs zero.

The integer pairs in the field *paths* are indexed by $k=6,\ldots,16$. Entry $(a,0)$ starts directly at clock four with $(k/4)\log(1+\mathrm{seed})$ for the first change, inverted at order $6/4$. For $k=6$ this is already the state. For $k>6$ use the single change twice more to length $k$. Entry $(a,s)$ with $s>0$ starts at the previous side $s$, advances to $a$, and makes the three changes to $k$. In either case one can lift the final order to $k/a$. This is an induction for **all clipped triples**. In particular a frozen first change in a direct start is permitted because the original cost at order $6/4$ is bounded by the same first upper bound.

To get a cap on a specific triple $c$ a witness supplies $a,k$. Start at the saved side $k$ with target $c$, move the clock to $a$, then change any larger sides of $c$ in descending order using order $k/a$ throughout. Let $z$ be the final lower rate. This gives (1) and for $i\ge a$ supplies $C=\exp(-iz)$ in (2), or any larger outward upper endpoint. The verifier reconstructs these paths and checks all inversions strictly. The search cannot supply its own numerical caps.

## 4. Reading the certificate and paying for rounding

Write $V_c=\prod c_j$. Subtract the same constant $F(\infty,6,6,6)$ from every $F$ variable so this reference becomes zero. The label 999 represents a limit in that slot. The exact conversion is
$$
             D_i(c)/V_c=i[F(i,c)-F(\infty,c)].                     \tag{3}
$$
The additive constant cancels. In the finite system, each sorted tuple has just one variable. All four witnesses require only the following inequalities.

| Label | Row before multiplication by its weight |
|---|---|
| b | $D_4(6^3)/216\le\log(1+\mathrm{seed})/216$ |
| p | $-D_{16}(c)/V_c\le0$ |
| m | $F(i+1,c)-F(i,c)\le0$ |
| v | $-iF(i,c)+2(i+1)F(i+1,c)-(i+2)F(i+2,c)\le0$ |
| s | (1), with the right side moved to the left, divided by $V_c$ |
| g | (2) in the same convention, $v=(q/100)^l$ |

Row m uses monotonicity of the power norm and row v uses log convexity of the raw partition function. The first number of every record is a positive integer multiplier in units $10^{-14}$. The remaining data are the label, triple and the integer arguments of the row. All variables in the rows have at most one length below six, that length being four or five.

In this convention **each variable has absolute value at most $.01$**. For the upper bound compare with the shape $4,6,6,6$ by monotone pressure. For the lower bound compare first with the full 16-cube. In going from the 6-cube to it via consecutive cubes $i\to i+1$, each of four changes loses at most $(\log 2)/i^4$. Indeed use (3) at $i$ on the mixed triple and the cap for nominal side $i+1$, available at a clock at most $i$. For a variable with an infinite slot, the other three lengths are at least six and the loss from setting that slot to infinity starting at sixteen is at most $(\log 2)/(16\cdot216)$. Hence the total downward loss is bounded by
$$
      4\log 2\sum_{i=6}^{15} i^{-4}+\frac{\log 2}{16\cdot216}<.01 .
$$

Subtract the desired linear form $9[F(9,16,16,16)-F(16,16,16,16)]$ from the weighted sum of the left sides. Call the vector of remaining coefficients $R$. The final bound on $J(16^3)$ is
$$
      16^3\left(\mathrm{sum\ of\ weighted\ right\ sides}
                               +.01\sum_i |R_i|\right).
$$
In the four cases this correction is less than $2.55\cdot10^{-8}$. The weights were proposed by floating-point search. The [checker](scripts/wilson_pressure_program.py) takes directed bounds using Arb at 160 and 256 bits, checks every input row and recomputes the residual. The two rounded records agree. Replay with

~~~sh
python3 -B scripts/wilson_pressure_program.py
python3 -B scripts/wilson_pressure_growth.py
~~~

The numerical verification concerns the finite inequalities. The spectral arguments above and the continuation to larger sizes are separate mathematical steps.
