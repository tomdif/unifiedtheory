# An exact all-momentum Gaussian screening rate for time-plane observations

25 December 2026 AST · Proof for review · [Integer certificate](scripts/wilson_spatial_pole.py) · [Results](data/wilson_spatial_pole.json) · [Independent fine-link check](scripts/wilson_spatial_rows.py) · [Comparison data](data/wilson_spatial_rows.json)

## 1. Rule and result

The time-plane proposal in [Route B Hunt 2B](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2B_PIN_INFORMATION_APE2_FIBER.md) led to a family of [sharp adjoint estimates and zero-momentum tests](WILSON_PIN_REFLECTION.md). Here is a different rule for which the **entire** flat Gaussian conditional gap can be computed. Its key property is that the endpoint paths use the same distribution in all four directions.

At each even site choose the list of spatial offsets with independent coordinates of probabilities $1/4,1/2,1/4$ at $-1,0,1$. Average equally over all orders of the nonzero coordinates within each offset. For any output direction $\mu$, use the path
$$
                \delta,\quad +\mu,+\mu,\quad\delta^{-1}
$$
with exactly the same weights. In particular $\delta$ is allowed to include a step **parallel** to the output if it is spatial. Use all 79 ordered paths, counting coincidences with their multiplicities. Normalize the weighted quaternion mean, using the straight double at zero. Take independent soft pins at coefficients $s b$ for space and $t b$ for time, $s,t>0$, in the Wilson convention of [the transmission proof](WILSON_PIN_TRANSMISSION.md). There is no spatial average across time. The observations preserve time-site reflection positivity at every depth.

The theorem concerns the linearized conditional field with these observations fixed, in the Gaussian approximation to one step at identity. Equivalently use one color, counting norms, $P$ the derivative of the path mean, and twice the quadratic action in units of the fine coefficient,
$$
         \|dA\|^2+s\|(PA)_{\rm sp}\|^2+t\|(PA)_0\|^2.                \tag{1}
$$
Quotient gradients vanishing on the retained vertices. A different value of the *linear* record changes only the conditional mean. A transfer tick is **two** fine time steps.

**Theorem.** The bottom temporal mass $M$ over all real spatial momenta, or on any spatial torus with even periods in coarse units, is
$$
 \boxed{\quad
   M=\operatorname{arcosh}(1+Y_*/2),\qquad
   Y_*=\min\{12,s\,m(t)\},\qquad
   m(t)=\min\left\{1,\ \frac14+\frac4t,\ \frac18+\frac8t,\
                                  \frac1{16}+\frac{12}t\right\}.
       \quad}                                                       \tag{2}
$$
On arbitrary compatible periods the right side is a lower bound. The definition uses the slowest exponential rate for correlations of the conditional Gaussian links in local tree gauge. It agrees with the first pole of the reduced fiber covariance and the gap of the propagating Gaussian chain below.

In particular $s=t=4$ gives $M=\operatorname{arcosh}3=1.7627471740\ldots$, and $s=t=18$ gives $M=\operatorname{arcosh}(21/4)=2.3421790088\ldots$. The maximum possible rate for this rule is $\operatorname{arcosh}7=2.6339157938\ldots$, attained already at $s=12,\ t=16/3$. An excessively strong temporal pin with spatial strength held fixed can *lower* the rate. The minimizing momentum can move to a corner away from zero.

The interacting conditional comparison still has the restrictions of [the stack proof](WILSON_PIN_CASCADE.md) discussed in §6. Equation (2) makes no assertion about the physical Yang–Mills mass, the terminal observation law or the same numerical exponent in the nonlinear posterior.

## 2. Separating the endpoint paths

Work at one nonzero coarse spatial momentum $k$. The eight fine aliases are $p=k/2+\pi a$ for $a\in\{0,1\}^3$. Use midpoint phases, real gradient symbols after absorbing $i$ in the scalar amplitudes, and orthonormal spatial Fourier transforms. Define
$$
 \begin{split}
 r_p&=2\sin(p/2),\quad r=2\sin(k/2),\quad
 l_p=|r_p|^2,\quad F_p=l_p(l_p+4),\\
 D_p&=\operatorname{diag}\big(2(-1)^{a_i}\cos(p_i/2)\big),\quad
 C_p=\prod_i\cos^2(p_i/2),\quad c_p=C_p/\sqrt8 .
 \end{split}                                                        \tag{3}
$$
The midpoint sign is needed because $e^{ip_i}=(-1)^{a_i} e^{ik_i/2}$. In particular $D_p r_p=r$.

Let $L$ be the average of the signed line integrals along the initial paths $\delta$ on a spatial slice, assigned to the retained sites. Their reversed copies at the opposite ends contribute the negative translates. Thus the connector part is a **single coarse gradient** $-\nabla_c L$ in all four directions. The middle doubles are translated with scalar multiplier $C_p$. This proves the spatial double symbol $c_p D_p$ before the gradient. Temporally it gives the sum of the two successive time links times $c_p$.

Decompose each fine spatial slice into its transverse part $A_p(n)$ orthogonal to $r_p$ and a fine gradient of a scalar $\phi(n)$. Write the temporal links as $W_p(n)$ plus the time difference of $\phi$. The former gradient is costless on plaquettes, and $P$ sends a full gradient to the gradient of its retained restriction. For even times keep the one scalar $h$ at the retained sites given by that restriction minus $L(A)$. The other scalar coordinates are internal gauge. The change in the retained scalar is a translation with unit Jacobian. In real-space operator notation both pin rows have now become
$$
      \sum_p c_p D_p A_p(2j)+\nabla_{\rm sp}h(j),\qquad
      \sum_p c_p(W_p(2j)+W_p(2j+1))+\Delta h(j) .                    \tag{4}
$$
Here $\Delta$ denotes a coarse forward time difference. Scalar phases can be chosen so that the first gradient is $r h$. Only absolute squares of the second row after integrating $W$ are needed.

The fine plaquette cost is the sum of $|\Delta_{\rm fine}A_p|^2+l_p|A_p|^2+l_p|W_p|^2$ by orthogonality. Integrate out the two $W$ slices in each step. The second row of (4) produces $|\Delta h|^2/B$ where
$$
                        B=t^{-1}+2\sum_p c_p^2/l_p .                 \tag{5}
$$
Integrating out the odd transverse slices gives the following exact quadratic form on $q_p(j)=A_p(2j)$ and $h(j)$,
$$
  \sum_j\left[
    \sum_p\frac{F_p|q_p(j)|^2+|\Delta q_p(j)|^2}{l_p+2}
       +s\left|\sum_p c_pD_p q_p(j)+r h(j)\right|^2
       +\frac{|\Delta h(j)|^2}{B}\right] .                           \tag{6}
$$
Indeed the eliminated diagonal on an odd slice is $l_p+2$, with source the sum of its two even neighbors. The conditional innovations in these eliminations have support on a single interval. At fixed spatial momentum the changes to and from any fixed cell tree use bounded time windows. In one direction recover $\phi$ by the spatial gradient decomposition on each slice. In the other direction extend its retained values on their own slices, set the remaining scalar coordinates to zero, reconstruct the links and apply the local tree gauge. Both procedures identify classes modulo the internal gradients. The changes can be spatially nonlocal. We only use them for the temporal spectrum.

At $k=0$ the constant spatial field has three components with $l=0$, pin amplitude $2/\sqrt8$, and temporal difference price $1/2$ after eliminating odd times. All other $C_p$ vanish, and their transverse modes have $F_p\ge32$. The constant fine temporal combination has zero curl cost. The pin fixes its coarse combination up to independent noise in each step, including any shift from the endpoint paths. The complementary difference is an internal gauge. More explicitly the uniform spatial scalar gradient has no effect on spatial links, and the gauge-invariant time coordinate is the uniform temporal sum combined with the retained scalar difference from the nonzero aliases. It occurs only in that interval's time pin, with nonzero coefficient. It can be integrated independently. This leaves only the stated transverse modes. The lowest squared difference parameter here is $\min(s,32)$.

## 3. Reduction to one sign

For (6) write $H$ for the static matrix and $T$ for the positive time difference matrix. There are 17 coordinates per momentum away from zero. Each generalized eigenvalue $Y>0$ of $H$ against $T$ gives a scalar Fourier precision $Y+2-2\cos\omega$. Its inverse has time coefficient proportional to $e^{-M|j|}$ with $2\cosh M=2+Y$. This follows by solving the second-order difference equation. After normalization, a stationary real scalar chain has adjacent correlation $e^{-M}$ and hence its nonconstant norm is $e^{-M}$ by the Hermite expansion. Multiplying the independent chains and restoring interval variables gives precisely the rates claimed for (6). Any temporal pole of (6) must occur in the reduced field since its coordinates are linear readings of that field in bounded time windows.

First test $Y=12$ at the critical strength $s=12/m(t)$. It suffices to handle $0\le1/t\le3/16$. Increasing $1/t$ beyond that range decreases $T$ at fixed $s=12$. Set $\Pi_p=I-r_p r_p^t/l_p$. Away from $F_p=12$, the matrix determinant lemma applied to (6) gives
$$
 \begin{split}
 \det(H-12T)
 &=\frac{-12s^3}{B}\left[\prod_p
                    \left(\frac{F_p-12}{l_p+2}\right)^2\right]\det S,\\
 S&=\frac1s I+\sum_p c_p^2\frac{l_p+2}{F_p-12}
                     D_p\Pi_p D_p-\frac B{12}rr^t .                 \tag{7}
 \end{split}
$$
There are two transverse directions for each alias. This accounts for the squares. The final negative diagonal is $-12/B$.

We prove in §4 that the right side is strictly positive on the connected open spatial cube $0<k_i<\pi$ throughout the indicated parameter path, **including** points with $F_p=12$. Hence the inertia is constant by continuity. The transverse bundle admits local orthonormal frames, which suffice for this assertion. At $t=16/3,\ s=12$ near the triple corner $(\pi,\pi,\pi)$ it is positive definite. Indeed at that corner all $l_p=6$, each $D_p$ has square $2I$, and $D_p\Pi_p D_p$ annihilates $r$. The scalar direction decouples with eigenvalue $s(1/16+12/t)>12$, and all transverse free eigenvalues are 60. This proves positivity in the open cube. Sign changes of momenta follow by reflection. At boundary points away from the origin use continuity for positive semidefiniteness, and at the origin use §2 directly.

For larger $s$ the static matrix increases. For smaller $s$ write $H=H_0+sL^*L$ with $H_0\ge0$. Multiplication of the critical inequality by $s\,m(t)/12$ gives $H\ge s\,m(t)T$. This proves the lower bound in (2).

## 4. Integer proof over the full momentum cube

Here is the exact inequality in (7) and the full algorithm for certifying it. Put $v_i=\cos(k_i/2)$. Label the eight aliases instead by sign vectors $\sigma$. For each define
$$
 b_i=1+\sigma_i v_i,\quad L=\sum_i(2-b_i),\quad
 d=(L-1)(L+3),\quad p=(b_1 b_2 b_3)^2 .                             \tag{8}
$$
Then $l_p$ in the earlier alias notation is $2L$, $F_p-12=4d$, $C_p^2=p/64$, and $D_p^2$ has entries $2 b_i$. In the rest of this section $p$ is only the scalar in (8). Write $x_i=1-v_i^2$, so $r_i^2=4x_i$. Define
$$
 \begin{split}
 E_i&=128 m(t)+3\sum_{\sigma}p b_i(L+1)/d,\\
 R&=512/t+\sum_{\sigma}p(L+5)/d,\qquad D=\prod_{\sigma}d .
 \end{split}                                                        \tag{9}
$$
Use $D_p\Pi_pD_p=D_p^2-rr^t/l_p$ in (7). With $w=r/2$ this gives
$$
          1536 S=\operatorname{diag}(E_i)-R w w^t .
$$
For example the combined scalar coefficient uses
$((l_p+2)/(F_p-12)+1/6)/l_p=(L+5)/(12d)$.
After collecting the positive factors, the required sign in (7) is the sign of
$$
      P=D^2\left(R\sum_i x_i\prod_{j\ne i} E_j-\prod_i E_i\right).     \tag{10}
$$

**Cancellation.** Set $\widetilde E_i=D E_i,\ \widetilde R=D R$. The numerator on substituting these symbols in the parentheses of (10) is divisible by $D$ in the polynomial ring. To see it, reduce modulo one $d$ at a time. The only surviving terms use its own alias in all three factors. Take out the common factors of $p D/d$ and $3(L+1)$. The remaining identity is
$$
 (L+5)\sum_i x_i\prod_{j\ne i} b_j-3(L+1)\prod_j b_j
   =\big((L+5)L-3(L+1)\big)\prod_j b_j
   =d\prod_j b_j ,
$$
since $x_i=b_i(2-b_i)$. All 16 affine factors of $D$ are pairwise nonassociate, with signed linear forms equal to 2 or 6 on their zero sets. This proves the polynomial cancellation and extends the equality with the determinant by continuity after multiplication by the other strictly positive factors.

The polynomial is even in each $v_i$, by relabeling signs. Each variable has degree 16 in $D$, at most 18 in $\widetilde E_j$ and at most 17 in $\widetilde R$. Thus after division by $D$ the degree is at most $17+2+36-16=39$ or $54-16=38$. We can use degree 19 in each $u_i=v_i^2$. Along each line segment in the parameters $(128m,512/t)$ the degree is at most three. The successive endpoints are
$$
                  (128,96),\quad(48,16),\quad(32,8),\quad(8,0).
                                                                      \tag{11}
$$
The last is a limiting value. The three segments cover the piecewise-linear minimum in (2) for $0\le1/t\le3/16$.

**Sign certificate.** The [standard Python checker](scripts/wilson_spatial_pole.py) performs the following integer operations.

1. Use the 20 nodes $u_j=25j^2$ for $0\le j\le19$ on each axis. The signed sums of the $v_i$ at the nodes are divisible by five, so no denominator vanishes. Accumulate the common numerators in (9) exactly. Use the exact division above for (10).
2. For a univariate polynomial $f$ with these samples, recover coefficients of $(1+z)^{19}f(z/(1+z))$ by the Lagrange columns
$$
       \prod_{\ell\ne j}\frac{(1-u_\ell)z-u_\ell}{u_j-u_\ell}.
$$
   Use the common least common multiple of denominators. The code checks all monomials up to degree 19. Apply in all three variables and divide exactly by the cube of the common denominator.
3. On each segment use four samples at affine positions $0,1,2,3$. Convert to 18 times the cubic Bernstein ordinates on $[0,1]$ by rows $(18,0,0,0),(7,18,-9,2),(2,21,-6,1),(0,18,0,0)$. All four monomials are also checked here.

All 96,000 resulting integers are nonnegative. For the four cubic ordinates the respective counts of **strictly positive** spatial coefficients out of 8,000 are

| Segment | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 1 | 7918 | 7966 | 7969 | 7967 |
| 2 | 7967 | 7985 | 7985 | 7984 |
| 3 | 7984 | 7987 | 7987 | 7987 |

Indeed the reported counts are reproducible with the linked checker. The spatial monomials have positive value at positive $z_i=u_i/(1-u_i)$ and common positive denominator on the open cube. The four cubic Bernstein weights are nonnegative and sum to one. It follows that $P>0$ throughout the open cube including the parameter endpoints. No lower spectral estimate is inferred from a grid of physical momenta.

## 5. Attainment

The zero mode gives $Y=s$ as one available eigenvalue. At a corner with $j$ components $\pi$ and the other components zero, $j=1,2,3$, the active aliases have $l_p=2j$ and $D_p^2 r=2r$. All aliases involving a $\pi$ shift on a zero component of $k$ have $C_p=0$. Thus $h$ decouples. There are $2^j$ active aliases of $C_p=2^{-j}$. By (5) the scalar eigenvalue is
$$
                     s |r|^2 B=s(4j/t+2^{-j-1}).
$$
At $j=1$ the two aliases with $l_p=2$ supply four transverse components. Their spatial pin has rank at most three, so at least one free combination survives with $Y=12$. These are exactly the five entries in the minimum (2). In particular $12$ is also an upper ceiling for any analogous one-step time-plane pin with three spatial outputs, if the two low transverse aliases at that corner cost only their free transverse energy on the kernel of those outputs. For (4) the scalar variable absorbs all endpoint paths, so this condition holds.

## 6. Scope and replay

The 79-path rule preserves the [quadratic estimates](WILSON_APE_CASCADE.md) and [nonlinear stack comparison](WILSON_PIN_CASCADE.md) in arbitrary interleavings with the previously allowed choices. At each step one may take separate $s,t$ in a fixed compact positive interval. Indeed in the least-squares argument the noise covariance is now a constant positive diagonal matrix between the same two scalar bounds. The diagonal pin prices and their inverses enter the other estimates with these same bounds. The temporal and spatial plaquette and pin neighborhoods are fixed. Maximum path length eight gives the crude factor 16 used in [the time-plane extension](WILSON_PIN_REFLECTION.md#2-sharp-constants-with-time-reflection).

To see the adjoint estimate directly, the common connector cancels against a divergence-free coarse field. In the full four-dimensional cell transform the remaining normalized alias matrices are diagonal with entries $C_p (-1)^{a_i}\cos(p_i/2)/2$ using the corresponding four alias bits, with $C_p$ depending only on space. The sum of $C_p^2$ over spatial aliases is $\prod_i(\cos^4(k_i/4)+\sin^4(k_i/4))\le1$. Summing the two time branches therefore gives
$$
              \|P^* v\|^2\le\tfrac12\|v_{\rm sp}\|^2+
                                  \tfrac14\|v_0\|^2 .
$$
Both constants are attained. Gradient intertwining is exact and the normalized low branch is $I/2+O(|k|^2)$ by the sign symmetry of the endpoints. Full time-site reflection follows by conditioning on the fine and intermediate spatial plane variables as in the [time-plane proof](WILSON_PIN_REFLECTION.md#3-what-reflection-gives).

The independent [matrix replay](scripts/wilson_spatial_rows.py) uses 96 oriented plaquette rows and four explicitly enumerated pin rows on the $2^4$ cell. It deletes a tree of 15 links and compares the ratio of the 49-dimensional determinant at $\omega$ to its value at zero with the product of $1+(2-2\cos\omega)/Y$ from (6). The local triangular gauge changes and eliminated diagonals give time-frequency-independent normalization. This is a consistency check and not needed in the sign proof. Across 196 real or complex comparisons the largest relative discrepancy was below $1.9\,10^{-13}$. It also tests singularity in the original rows at the predicted minimizing momentum for seven choices of strengths.

Run the integer check and the separate floating test with

```sh
python3 -B scripts/wilson_spatial_pole.py
python3 -B scripts/wilson_spatial_rows.py
```

