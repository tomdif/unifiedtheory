# The cost of changing several center signs in a single excursion

23 December 2026 AST · Conditional proof for review · [Time blocks](WILSON_SYM27_TIME_BLOCKS.md) · [Center runs](WILSON_SYM27_CENTER_RUNS.md) · [Flat potential](WILSON_SYM27_FLAT_POTENTIAL.md)

## 1. The action between any two centers

Take the hypotheses of those calculations, fixed sufficiently large $m$, $n=2^k m$ and $b=b_k\to\infty$ uniformly in the earlier weak-coupling run. Put $G=(\mathbb Z/2)^3$ and use $|g|$ for the number of nonzero entries. For $1\le d\le3$ define
$$
 v_{n,d}(x)= V_n(\underbrace{x,\ldots,x}_{d},0,\ldots,0),
 \qquad S_{n,d}=\sqrt d\int_0^\pi\sqrt{2v_{n,d}(x)}\,dx,
 \qquad D_n(g)=S_{n,|g|},\quad D_n(0)=0.                              \tag{1}
$$
In (1) the first rule for $D_n$ is for $g\ne0$. In particular $S_{n,1}=S_n$ in the eight-level proof. Distances and kinetic energy on the angle cube use its ordinary Euclidean metric. We prove
$$
   \inf_{\alpha:0\to\pi g}\int\sqrt{2V_n(\alpha)}\,|d\alpha|=D_n(g).
                                                                         \tag{2}
$$
The result also holds between arbitrary centers with difference $g$, by reflection in the midplanes. A straight diagonal path attains (2).

For a set $A$ of $d$ coordinate indices,
$$
                V_n(\alpha)\ge\frac1d\sum_{i\in A}v_{n,d}(\alpha_i).   \tag{3}
$$
In fact the heat representation in §5 of the flat-potential calculation expresses $V_n$ as a positive mixture of $1-\prod_{i=1}^3 r(\alpha_i)$, where $r$ is the shifted one-dimensional heat sum divided by the unshifted sum, at the integration parameter. It is in $(0,1]$, with $r(0)=1$. The integrand for $v_{n,d}(x)$ is $1-r(x)^d$ with the **same** mixing measure. Discard factors outside $A$ in the product and use $\prod_{i\in A} r_i\le d^{-1}\sum_{i\in A}r_i^d$. This proves (3). The potential
$$
       P(\alpha)=\frac1{\sqrt d}\sum_{i\in A}
                          \int_0^{\alpha_i}\sqrt{2v_{n,d}(x)}\,dx
$$
has $|\nabla P|\le\sqrt{2V_n}$, and its change equals $D_n(g)$ for the indicated active entries. Integration bounds every path from below. On the diagonal all inequalities are equalities. This proves (2), also when the angles are folded into $[0,\pi]$ by reflection.

The sequence $S_{n,d}$ increases strictly, while $S_{n,d}/d$ decreases strictly. Indeed $1-r^d$ increases and $(1-r^d)/d$ decreases for $0<r<1$, by the geometric sum. The inequalities are strict at interior angles, by the strictly positive nonconstant Fourier coefficients of the lattice heat sum (expand the nearest-neighbor exponential in a power series and sum the roots of unity). In particular
$$
              \sqrt d\,S_n < S_{n,d} < d S_n \qquad(d=2,3).
$$
All these strict gaps are uniform for $n$ sufficiently large. By (8) of the flat-potential calculation the potentials converge uniformly. For the limiting potential use $|p|^{-4}=\int_0^\infty t e^{-t |p|^2}\,dt$ in that series. The same argument applies with
$$
        r(x)=\frac{\sum_{j\in\mathbb Z} e^{-t j^2}\cos(2jx)}
                       {\sum_{j\in\mathbb Z} e^{-t j^2}}.
$$
This is strictly positive by the periodized Gaussian and strictly less than one in the open interval. Hence the inequalities are strict in the limit. The convergence in (8) also gives $S_{n,d}=S_{\infty,d}+O(1/n)$ directly by the square-root bound.

In particular there is a uniform $\Delta_*>0$ with
$$
             D_n(g)+D_n(h)\ge D_n(g+h)+\Delta_*
                         \qquad(g,h\ne0).                             \tag{4}
$$
For disjoint supports use the strict decrease of $S_{n,d}/d$. For overlapping nonempty supports in three bits the size of the symmetric difference is at most the larger size, so strict increase suffices. There are only finitely many cases. For any $j\ge1$ nonzero charges summing to a nonzero $g$ it follows that
$$
      \sum_{a=1}^j D_n(g_a)\ge D_n(g)+(j-1)\Delta_0,\qquad
       0<\Delta_0\le\min(\Delta_*,\inf_n S_n).                        \tag{5}
$$
One can merge a pair with nonzero sum, or delete a cancelling pair paying at least $2\Delta_0$. This argument also covers repeated charges.

## 2. The upper estimate with several angular displacements

Use the regular cylinder measure of the time-block proof, including its permitted time truncation. Use its $R,\ell,u,\zeta,q_b$ and its definition of clean and dirty. In (2) there one can add the tilt
$$
        \sqrt b\sum_i \lambda_i [\theta_i(r)-\theta_i(0)]
$$
with $\lambda^2$ on the right replaced by $\sum_i\lambda_i^2$. Require each nonzero coefficient to have initial angle in a fixed compact interior interval, with the coefficient vector bounded.

Here are the additional details beyond §5 there. If any coefficient is active there is a common axis for the flat approximation, chosen using one such interior angle. In a commuting approximation all other active windings have their imaginary axes on the same line. The estimate used in (7) there is linear in the separate temporal axial sums with their respective signs $\sigma_i$. There are at most three remainders of the stated size. For $v=\sum_i\lambda_i\sigma_i v_i$ the input vectors $v_i$ of (8) there are orthogonal with squared lengths $r$. Hence $\|v\|^2=r\sum_i\lambda_i^2$ and
$$
        \|Jv-v\|\le C_m |\lambda|(\sqrt\ell+\sqrt r e^{-c\ell}).
$$
The same inverse and affine mean bounds give $v^t J^{-1}v=r|\lambda|^2+o(r)$ and an $o(1)$ mean contribution to the tilt. This calculation does not assume the separate Gaussian displacements independent. For a dirty block the Lipschitz bound and Young's inequality are unchanged up to a fixed constant.

For any small $\delta>0$ choose a smooth slope in each active coordinate dominated by
$$
              (1-\rho)\sqrt{2 v_{n,d}(x)/d}
$$
for a fixed small $\rho>0$, zero on fixed end neighborhoods, and with each integral at least $(S_{n,d}-\delta/8)/d$. Use the common cutoff and smoothing argument in §3.1 of the center-run proof, now with the finite family $d=1,2,3$ and its common modulus from §1. Reflect or reverse each primitive to describe the desired change of signs. Denote the resulting sum of primitives by $P_0$. It obeys
$$
                |\nabla P_0(\alpha)|^2/2\le(1-\rho)^2 V_n(\alpha)
$$
by (3). Use the tilt $\sqrt b[P_0(\theta(r))-P_0(\theta(0))]$. The clean-block Taylor errors are $O_m(\sqrt b\,r^2u^2)$ as in the time-block proof, with uniform bounds on the second derivatives of the chosen primitives. The angle signs of the commuting approximation are harmless by reflection. Thus clean nonseeds retain a fixed positive loss per unit length, as do the dirty blocks.

## 3. Upper and lower estimates for use on a circle

Use a fixed sufficiently small $\xi$ in the definition of a seed in the center-run proof. Choose it after the slope cutoffs so that endpoint angles on seeds are in the constant regions. If a run between two consecutive seeds has different endpoint signs with difference $g$, the full nonseed blocks under the tilt just constructed gain at least $(D_n(g)-\delta/8)\sqrt b$. There must be a nonseed block by agreement of adjacent seeds. Use the enlarged interval with a third of each adjacent seed and length $D$ as there. Relative to the integral with matched endpoints after an exterior sign change, the upper cost for the specified run is at most
$$
                       e^{-(D_n(g)-\delta)\sqrt b-c_*D} .            \tag{6}
$$
Here $c_*>0$ is fixed after $\delta,\xi,m$. To verify the use of the comparison, the summation over clean and dirty types still costs at most $2^{D/R+1}$ and the omitted end thirds cost $o(\sqrt b)$ in log. For $D\ge d_0\sqrt b$ compare to (2) of the center-run proof with $C_m(\xi+\xi^2/d_0)<\delta/4$ and absorb the $o(D)$ by the length gain. For $D<d_0\sqrt b$ one differing coordinate already forces price $c_m b/D$ as in §3.2 there. Choose $d_0$ first with that price sufficient for $\sup_n S_{n,3}+1$, then decrease $\xi$. This proves (6). On the ring one can multiply (6) for a bounded number of specified runs **whose charges sum to zero**, by the disjoint interval and exterior sign comparison of §4 there. In particular we shall use up to six. The exterior errors for this fixed number are $o(1)$ in log. There is no estimate obtained by changing a single unmatched endpoint on an otherwise closed ring.

For a converse estimate take an interval of length $D=L_1\sqrt b+O(R)$ with fixed exterior guards and endpoint conditions as for (3) of the center-run proof. If the endpoint centers differ by $g$, the interior integral under the regular cutoff is bounded below by
$$
                         q_b^D e^{-(D_n(g)+\delta)\sqrt b},           \tag{7}
$$
for sufficiently large fixed $L_1$. For $g=0$ this is the matching construction there. Otherwise put the changing angles on the diagonal in a common axis, reflecting as needed. In time $y=l/\sqrt b$ choose the increasing coordinate $x$ by
$$
                    m\sqrt d\,\dot x=\sqrt{2v_{n,d}(x)+\lambda}
$$
with fixed small $\lambda>0$. The action in (3) of the time-block proof per $\sqrt b$ is
$$
 \sqrt d\int_0^\pi\frac{2v_{n,d}(x)+\lambda/2}
                              {\sqrt{2v_{n,d}(x)+\lambda}}\,dx
                    \le S_{n,d}+\pi\sqrt{d\lambda}.
$$
The path has duration at most $\pi m\sqrt{d/\lambda}$ in $y$ and the required common modulus of velocity. Use the same ends, stationary padding and Haar frames as in §2 of the center-run argument. Take the parameter error and the end costs together below $\delta$ by fixing $\lambda$, then $\xi$ small enough, and take $b$ large. The upper bound $q_b^D e^{\delta\sqrt b}$ there for arbitrary signs still applies. The interval may be longer than any prescribed fixed multiple of $\sqrt b$ by choosing $L_1$ large. This accommodates a finite time range in the interaction.

