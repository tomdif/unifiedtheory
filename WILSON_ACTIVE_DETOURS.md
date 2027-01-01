# Keeping two detours active on each side of the deleted face

27 December 2026 (New York) · Proof for review · [Checks](scripts/wilson_active_detours.py) · [Data](data/wilson_active_detours.json) · [Electric estimate](WILSON_GRADE_RESPONSE.md)

## 1. Application to the isotropic Wilson interval

Consider four-dimensional $SU(2)$ with $\exp(b\operatorname{Tr}U_p/2)$ on each face. This gives the following extensions of [the six-cube result](WILSON_TILT_EDGE.md#1-result-and-dependencies), with the same mathematical dependencies on the three inputs. In each column the top row gives the rate **per lattice step**. Each cell gives the right endpoint up to which the indicated rate follows, starting at $1.020$.

| Six-cube input at $1.020$ | $.0110$ | $.0237$ | $.0532$ | $.10006$ | $.13450$ |
|---|---:|---:|---:|---:|---:|
| $.009706$ original graph bounds | 1.0201245 | 1.0201139 | 1.0200786 | 1.0200000 | |
| $.008885$ also corrected Tier 2 | 1.0202634 | 1.0202528 | 1.0202177 | 1.0201394 | 1.0200607 |
| $.008787$ also corrected Tier 3 | 1.0202809 | 1.0202703 | 1.0202352 | 1.0201568 | 1.0200782 |

The statements are for all spatial periods $\ge6$ and [periodic limits along even cubes](WILSON_INFINITE_TRANSFER.md). For example combining the first row with the earlier interval gives $\gamma_b\ge .0110$ for $0<b\le1.0201245$. The last two rows require the [extra family estimates, including the corrections](WILSON_TILT_EDGE.md#4-the-two-optional-substitutions). The fully isotropic limit $b\to\infty$ is outside these bounds.

## 2. The variance that survives the deletion

Use the notation $r_i(x)=I_{i+1}(x)/I_i(x)$, $u=r_1$, $v(x)=u(x)/x$, extended at zero. Haar measure on the unit quaternions tilted by a real linear field of length $x$ has mean of length $u(x)$ and covariance with eigenvalues $u'(x)$ along that field and $v(x)$ in each of the three transverse directions, by differentiating the log partition. We will use
$$
              u'(x)\ge\tfrac32 v(x)^2,\qquad v(x)\ \text{decreasing}.      \tag{1}
$$
Indeed $1/v=4+xr_2$ gives the second assertion by the positive variance representation of $r_2'$. For the first put $Y=x^2 r_2'(x)$. From $r_i'=1-(2i+1)r_i/x-r_i^2$,
$$
  Y'=-3Y/x+r_2(5-2Y),\qquad u'=(4-Y)v^2.
$$
The derivative at a first hit of $5/2$ would be negative, so $Y<5/2$. Thus the trace of covariance in **any** three-dimensional subspace is at least $2v(R)+\tfrac32 v(R)^2$ for field lengths at most $R$, since $v\le1/4$.

Take independent coefficient caps $1<B\le A<1.21$ on temporal and spatial plaquettes respectively. Actual coefficients can be anywhere from zero to their caps. We require all periods at least six in this pressure bound. Delete a target face. Its boundary links $X_i$ have five remaining detours apiece, meaning the ordered products around the other three sides of each incident face. Keep the following links active:

1. All four boundary links.
2. For each side, the middle link of the coplanar detour going outwards.
3. Assign the four signed normal directions of the target plane bijectively to the four sides. Keep the middle link of that translated detour for each side.

The two added links for a side are parallel translates of it. Among the remaining faces, exactly the eight selected detour faces contain two or more of these twelve links. Each contains the given side and its assigned parallel translate. For the assertion about normal translates the assignment is the one in the checker, with the sides sorted by positive-link base and axis on the unit face and directions $+3,-3,+4,-4$ in that order. The checker enumerates the six incident faces at every active link. The coordinate widths of the entire union are $5,5,4,4$, hence all periods at least six preserve this incidence test. This applies also when the target is temporal by relabeling axes.

Condition on the exterior of the twelve links. The remaining law is a product over the four sides. For a given side, let $Y_1,Y_2$ be its two active middle links. Conditioned further on $X_i$ they are independent and have linear fields with lengths at most $6A$. Conditioned instead on $Y_1,Y_2$, the field on $X_i$ is
$$
       H=H_0+b_1 O_1 Y_1+b_2 O_2 Y_2,\quad h=|H|\le5A,
$$
with $b_j$ the actual detour coefficients and $O_j$ fixed orthogonal maps. Use $\mathbb E_*$ for the three-link conditional law. Let $M=\mathbb E_* X_i=\mathbb E_* v(h)H$, and project by $P$ onto the three-plane perpendicular to $M$ (arbitrary at zero). Jensen on the component along $M$ gives
$$
 \begin{aligned}
 |M|^2
 &\le\mathbb E_* u(h)^2 - v(5A)^2\mathbb E_* |P H|^2,\\
 \mathbb E_* |P H|^2
 &\ge (b_1^2+b_2^2)\,[2v(6A)+\tfrac32 v(6A)^2].
 \end{aligned}                                                        \tag{2}
$$
For the latter inequality take just the conditional variance given $X_i$. This use of a three-plane does not presume it is orthogonal to either field on the middle links.


## 3. A uniform update with unequal actual coefficients

Let $c=.07458$, $s=\mathbb E_* h u(h)$ and let $\delta$ be the sum over the five detours of cap minus actual coefficient. The [one-link Bernstein inequality](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field) implies
$\mathbb E_*u(h)^2\le\sqrt{cs}\le\sqrt{c\,5A\,u(5A)}$ by Cauchy–Schwarz. Also $b_1^2+b_2^2\ge2(1-\delta)_+$ since $x^2\ge2x-1$ and the caps are at least one. Put
$$
 y=\frac{2v(5A)^2[2v(6A)+\tfrac32v(6A)^2]}{\sqrt{c\,5A\,u(5A)}} .
$$
Then (2) implies
$$
                |M|^4\le c\,s\, [1-y(1-\delta)_+]^2.                \tag{3}
$$

Start with the two mean bounds $m_s,m_t$ from the [earlier field update (5)](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field). For a side let $D$ be the sum of its five caps times the respective mean bounds. Thus $D$ is one of $3A m_s+2B m_t,\ 4A m_s+B m_t,\ 5B m_t$. The average of $s$ over the exterior equals the expectation of the incident exponent in this link. Hence it is bounded by $D-d\delta$, with $d=\min(m_s,m_t)$. We verify $0<y<1$ and $2yD<d(1-y)$ at each stage. Consequently
$$
 (D-d\delta)[1-y(1-\delta)_+]^2\le D(1-y)^2 .
$$
For $0\le\delta\le1$ the derivative is nonpositive by that numerical inequality, and from one onwards it is negative. This handles detours that were themselves deleted.

For the target fundamental trace divided by two in the deleted law, (3) therefore gives an upper bound $c(1-y)^2$ times the average of the four $D$'s. Indeed the conditional fundamental expectation is bounded by the product of the four $|M|$, then by the average of their fourth powers. In higher representations retain the original four-link bound, conditioning on the exterior of just the four boundary links. The expansion and nonnegative sign test of [the field calculation](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field) apply term by term. In that update multiply just the $j=1$ terms of both the numerator addition and the denominator addition by $(1-y)^2$. Iterate sixteen times. With $A=B=1.0204$ we get
$$
          y>.02105619,\qquad m_s,m_t<.356319327 .
$$
Only $u(5A)$ and the elementary ratio bound use a field squared cutoff of 40. The variance at $6A$ uses (1), which has no such cutoff.

## 4. Two legs of a path in coefficient space

Set $B_0=1.020$, $R=1.0204$, $L=648$, $q=u(B_0)$. For the desired final coefficient $b\in[B_0,R]$, go from $(B_0,B_0)$ to $(B_0,b)$ using [the degree estimate](WILSON_GRADE_RESPONSE.md), then to $(b,b)$ by changing only the spatial coefficient $a$. On the second leg
$$
 1+U_2(a,b)\le
   1.516390557\exp\big(2L(R-B_0)(J_s-q)\big)<1.689381698,
$$
where $J_s$ is the [four-link spatial cap at temporal period two](WILSON_BESSEL_FIELD_SCORE.md#3-propagation-of-the-second-moment-on-the-six-cube) with upper coefficient $R$. This uses the derivative of the raw period-two partition in $a$ and $\partial_a\log\ell\ge Lq$ by reflection. The twelve-link calculation is used only on the long tori passing to the pressure, never on this period-two torus.

Write $\overline{E}$ for the mean of $-\log(\ell_i/\ell)$ on excited states with weights proportional to $(\ell_i/\ell)^4$. If $U_4\ge F$ then $\overline E/L\le e=\log(.689381698/F)/(2L)$. For the actual arithmetic one can use the unrounded upper bound on $U_2$. With $h=K/500$ take the average $A_m$ of the $K$ updated spatial means at caps $(R+j/500,R)$ for $1\le j\le K$. They cover the pressure increment to $(a+h,b)$. By the [same-state Rayleigh comparison](WILSON_BESSEL_FIELD_SCORE.md#4-use-the-same-state-at-a-different-electric-coefficient),
$$
    \frac{\partial_a\log U_4}{4L}
      \le A_m+e/h-q .
$$
Here the pressure limit can use even time lengths at least six. The last two columns use upper bounds rounded upwards after addition.

| Floor $F$ | $K$ | Electric | Spatial | Sum |
|---:|---:|---:|---:|---:|
| .0085 | 70 | .084928772 | .159951768 | .244880540 |
| .0087 | 70 | .084767505 | .159823589 | .244591094 |
| .0095 | 70 | .084178021 | .159338752 | .243516773 |

For input $s_0$ select the largest listed floor not exceeding it. If the target $T>s_0$ is crossed, integrate between the last value $s_0$ and the first hitting of $T$ along the whole two-leg path. Each leg contributes at most its rate times $4L(b-B_0)$ even if the integration range cuts off part of a leg. The product of the sum rate with $4L(b-B_0)$ is strictly below $\log(T/s_0)$ at the listed endpoints. Use [pressure growth](WILSON_PRESSURE_GROWTH.md) and [the additional witnesses](WILSON_TILT_EDGE.md#5-pressure-and-interval-replay) for $T=.01050,.01043,.01020,.009706,.00923402$, respectively. This proves the table in §1 subject to its cited inputs.

~~~sh
python3 -B scripts/wilson_grade_response.py
python3 -B scripts/wilson_active_detours.py
~~~

Both replays compare 160-bit and 256-bit output. The active-detour replay includes the finite geometry, Bernstein cap and the new electric arithmetic. The [Lean comparisons](UnifiedTheory/Audit/WilsonGradeResponse.lean) concern scalar and finite steps. The analytic arguments and the full graph census still require review.

