# A joint Hessian bound for the perfectly covered six-staple measure

26 December 2026 (New York) · Proof for review · [Gemini Route C MH3X §3](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3X_THERMAL_SLOPES_HK_RECORD_AND_ZERO_KL_DECIMATION.md) · [Related curvature analysis](WILSON_INVARIANT_CURVATURE.md)

## 1. Range and obstruction

Use the canonical period-two cover of MH3X (or a translate) on an even four-dimensional torus with side lengths at least four. The gauge group is $SU(2)$, identified with the unit quaternions with unit round metric, and the original Wilson weight per square is $e^{b\,\mathrm{Re}\,U_p}$ with $b\ge0$. At each vertex both links in exactly one axis are eliminated, in straight lines. Every face contains exactly one eliminated link. The other three sides form a length-three staple joining its endpoints. With $e$ an eliminated link and $S_{ej}$ the six oriented staples from its source to its target, set
$$
         H_e=\sum_{j=1}^6 S_{ej},\qquad
         Z_1(t)=\int_{S^3} e^{t u_0}\,d\sigma(u),\qquad
         F=\sum_e\log Z_1(b|H_e|).
$$
Each eliminated link integrates independently, so the exact marginal density on the surviving links is proportional to $\exp F$ against product Haar probability.

On this surviving product manifold the following are operator inequalities, with the second one a witness for some configurations:
$$
 \boxed{\displaystyle
   \mathrm{Ric}-\nabla^2 F\succeq
                  (2-\tfrac{4804}{225}b^2) I,\qquad
   \inf_U\lambda_{\min}(\mathrm{Ric}-\nabla^2 F)
                           \le 2-12b^2.}                            \tag{1}
$$
Consequently strict uniform positive curvature holds through every
$$
              b<\sqrt{450/4804}=0.3060587199\ldots
$$
and cannot hold at $b\ge 1/\sqrt6=0.4082482904\ldots$. The first bound improves the sufficient $0.2096304$ from the individual row estimates in MH3X. The second proves failure of uniform positive curvature by an actual simultaneous configuration, without summing worst entries from potentially incompatible configurations. No optimality is asserted between the two values.

For $K=2-4804b^2/225>0$ the marginal has Poincaré constant at most $1/K$ and satisfies $\operatorname{Ent}(f^2)\le(2/K)\mathbb E|\nabla f|^2$. Indeed for the reversible heat flow $\Delta+\nabla F\cdot\nabla$, Bochner's identity gives $\Gamma_2\ge K\Gamma$. For a smooth strictly positive density $u$ evolving by this flow, integration by parts gives entropy derivative $-I$ with $I=\int u|\nabla\log u|^2\,d\mu$ and $I'=-2\int u\Gamma_2(\log u)\,d\mu\le -2K I$. Integrate to equilibrium on the connected compact manifold and take $u(0)\propto f^2+\varepsilon$, then $\varepsilon\downarrow0$. Linearization at constants yields the variance inequality. The configuration-space heat flow here is distinct from the physical time transfer operator. Failure of (1) to give a positive constant at larger couplings places no upper bound on a physical mass gap.

## 2. Geometry in one bubble

Along a geodesic of the links write the $j$th staple as
$$
          S_j(t)=e^{t x_j}e^{t y_j}e^{t z_j}S_j(0)
$$
by transporting its three imaginary quaternion velocities to the source with the fixed partial products, including the appropriate sign and transport on an inverse link. Put
$$
   s_j=x_j+z_j,\quad u_j=x_j-z_j,\quad w_j=s_j+y_j .
$$
Direct quaternion multiplication gives
$$
  S_j'=w_jS_j,\qquad
  S_j''=\left[-|w_j|^2+2u_j\times(s_j/2+y_j)\right]S_j .           \tag{2}
$$
All evaluations on the right are at zero. Put $H=\sum S_j$, $r=|H|$ and $H\overline{S_j}=d_j+\tau_j$ with $d_j$ real and $\tau_j$ imaginary. Then $\sum d_j=r^2$ and $|\tau_j|^2=r^2-d_j^2$. Since $|H-S_j|\le5$,
$$
      -4\le d_j\le6,\qquad |\tau_j|^2\le(6-d_j)(4+d_j).
$$
For $r<6$ use Cauchy–Schwarz on $H'=\sum w_j S_j$ with weights $(6-d_j)/(36-r^2)$ summing to one. Inserting (2),
$$
 \begin{aligned}
 D_e&=\tfrac12(|H|^2)''=|H'|^2+H\cdot H''\\
 &\le \sum_j\left[
       \left(6-\frac{|\tau_j|^2}{6-d_j}\right)|w_j|^2
                    +2\tau_j\cdot\{u_j\times(s_j/2+y_j)\}\right].   \tag{3}
 \end{aligned}
$$
Indeed $(36-r^2)/(6-d_j)-d_j=6-|\tau_j|^2/(6-d_j)$. At $r=6$ the function $|H|^2$ is maximal, hence $D_e\le0$.

## 3. Retaining the corner terms

Set
$$
 q=7/20,\qquad v=8/9,\qquad A=6+q^2v,\quad B=6+v,\quad \eta=6-qv .
$$
The $j$th summand on the right of (3), suppressing $j$, is at most
$$
 \begin{aligned}
 R&=6|s+y|^2+v|y-qs|^2+A|u|^2\\
  &=2A(|x|^2+|z|^2)+B|y|^2+2\eta (x+z)\cdot y.                  \tag{4}
 \end{aligned}
$$
In particular the proxy $R$ is always nonnegative.

To verify (4), put $h=4+d$ and $T=|\tau|^2\le h(10-h)$. The cross product term is at most $A|u|^2+(T/A)|s/2+y|^2$. It remains to show
$$
   \frac{T}{A}|s/2+y|^2\le v|y-qs|^2+\frac{T}{10-h}|s+y|^2.
$$
The case $T=0$ is immediate. Otherwise use
$$
     (1+q)(s/2+y)=(y-qs)/2+(q+1/2)(s+y)
$$
and weighted Cauchy–Schwarz. It suffices that
$$
  A v(1+q)^2\ge T/4+v(q+1/2)^2(10-h).
$$
With $c=v(q+1/2)^2$ the right side is at most
$(10-h)(h/4+c)\le(5/2+c)^2$ by completing the square. The margin $A v(1+q)^2-(5/2+c)^2$ is exactly $37/1620$.

The radial function $\ell(r)=\log Z_1(br)$ has
$$
     0\le g(r)=\ell'(r)/r\le b^2/4,\qquad g'(r)\le0 .
$$
For a direct proof expand $Z_1(br)=\sum_{n\ge0} c_n r^{2n}$ with $c_n=(b^2/4)^n/(n!(n+1)!)$ by the even moments of the uniform sphere. Then $g$ is the weighted mean of $b^2/[2(n+2)]$ under weights proportional to $c_n r^{2n}$. It is nonincreasing since the weights tilt towards larger $n$ as $r$ increases, or by differentiating and using the nonpositive covariance with $n$. Use limits at zero. Consequently
$$
  (\log Z_1(b|H|))''
      = g(r)D_e+\frac{g'(r)}r(H\cdot H')^2
      \le \frac{b^2}{4}\sum_j R_j,                                  \tag{5}
$$
also at $r=0$ by continuity. Nonnegativity of the proxy matters in replacing $g$ by its maximum.

## 4. Summing on the actual lattice

For a surviving link touching a vertex $a$, denote its tangent vector transported to $a$ in the **outgoing** orientation by $X_{a,i}$. Opposite directions carry separate vectors. In a staple corner the dot product of the two consecutive velocities transported to the start of the path equals minus the dot product of the outgoing vectors at the corner. The common adjoint transport is isometric, and the first of the two edges points into the corner.

At a vertex the three surviving axes give six half-edges. Every unordered pair in two different surviving axes is the corner of exactly one staple, because their plaquette contains a unique eliminated edge which is not incident to this corner. Thus summing all corner terms of (4) gives
$$
    \eta\sum_a\left[
       \sum_{\nu\ {\rm surviving\ at}\ a}
                  |X_{a,+\nu}+X_{a,-\nu}|^2
                    -\left|\sum_i X_{a,i}\right|^2\right]
        \le 4\eta\sum_{e\ {\rm surviving}} |X_e|^2.                 \tag{6}
$$
Here each link is incident to two vertices and the two-vector square costs a factor two.

A surviving link belongs to six plaquettes. At each end exactly two plaquettes have their eliminated edge incident to that endpoint, along the axis eliminated there in either direction. These four are distinct by perfect coverage. Hence it occurs four times at the ends of staples and twice in the middle. Its square coefficient in the sum of (4) including (6) is at most
$$
                  8A+2B+4\eta=19216/225 .
$$
Equation (5) and $\mathrm{Ric}_{S^3}=2I$ give the first assertion of (1).

## 5. A simultaneous obstruction on every such torus

Temporarily specify signs on every link. Use the configuration and the surviving tangents
$$
  U_\mu(x)=(-1)^{x_\mu\sum_{\nu\ne\mu}x_\nu},\qquad
  X_\nu(x)=(-1)^{\sum_{\kappa\ne\nu}x_\kappa}\mathbf i .
$$
These parity formulas are periodic on every even torus. Each $\mu\nu$ face has sign $p_{\mu\nu}(x)=(-1)^{x_\mu+x_\nu}$ because the two transverse differences of the link exponents give $x_\mu$ and $x_\nu$. For an eliminated $\mu$ link at $x$, the two staples in the $\pm\nu$ directions have values $U_\mu(x)p_{\mu\nu}(x)$ and its negative. In particular $H_e=0$ for **all** eliminated links.

Along the positive staple the velocity sum is $2X_\nu(x)-X_\mu(x)$ and along the negative one it is $-2X_\nu(x)-X_\mu(x)$. Here $X_\mu(x)$ in the formulas denotes just the same parity rule evaluated on the omitted edge, not a variable being varied. Indeed the $\nu$ velocity is unchanged by a $\nu$ step and changes sign under a $\mu$ step, and the two middle $\mu$ velocities coincide. The two staple contributions to $H_e'$ therefore sum to
$$
              4U_\mu(x)p_{\mu\nu}(x)X_\nu(x)
                        =4 U_\mu(x)X_\mu(x).
$$
All three transverse axes agree, giving $|H_e'|=12$. At zero the exact Hessian contribution is $(b^2/4)|H_e'|^2$. There are $V$ omitted links and $3V$ surviving links of unit tangent norm, where $V$ is the number of sites. Thus the Rayleigh quotient of $\nabla^2 F$ equals $12 b^2$, proving the second assertion of (1).

One can also obtain this obstruction on actual invariant gradients for the surviving measure. At this critical point the top eigenvalue $\lambda$ of $\nabla^2F$ is at least $12b^2$. For $b>0$ take a unit eigenvector and approach the point along its geodesic. Parallel transport of $\nabla F$ back to the original point gives $s\lambda X+O(s^2)$ at distance $s$. The curvature quotient on $\nabla F$ tends to $2-\lambda$. The marginal log density itself is invariant under gauge transformations, electric center flips and motions preserving the cover. As in [the invariant-gradient calculation](WILSON_INVARIANT_CURVATURE.md#2-a-geodesic-using-two-quaternions), this is an obstruction to the pure curvature test. It does not rule out an improved Bochner estimate that also uses the Hessian of the test function.


## 6. Exact checks

[Integer and rational replay](scripts/wilson_staple_curvature.py) · [Recorded cases](data/wilson_staple_curvature.json). The script checks the scalar margin and both endpoints by rational squaring. It enumerates every corner, staple, and survivor incidence on $4^4$, $4\times6\times8\times10$ and $6^4$. It also computes the adjoint of the linearized staple-sum map applied to its image of the witness, recovering exactly $48X$ on all three tori.
