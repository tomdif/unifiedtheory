# What the two half-instanton profiles actually test

24 December 2026 AST · [Gemini D44 §2.1](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE44_ECOVER_CLOSED_FORM_03220_AND_BALL_GAP.md) · [D44 verifier](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave44_ecover_closed_form_03220_and_ball_gap.py) · [Arb replay](scripts/wilson_sphaleron.py) · [Intervals](data/wilson_sphaleron.json)

## 1. Corrected finite problem

The smooth shell near half-integer Chern–Simons number in Wave 44 is a useful stress test. Its two proposed profiles have exactly equal action by a geometric symmetry. With the fixed exterior required by the ball argument, **neither profile is stationary at radius 5 or 7**. The common action also differs from the value in the verifier. We give bounds for the entire direct path and distinguish them from statements about equilibrium tunneling.

Center at $c_0=(1/2,1/2,1/2,1/2)$, using coordinates relative to $c_0$ and identifying $\mathbb R^4$ with the quaternions. For $g_x=x/|x|$ set
$$
 U_{xy}=(g_x^{-1}g_y)^{f(r)},\qquad r=|(x+y)/2|,
$$
using the principal power. A nearest-neighbor segment here misses the origin and its endpoints have noncollinear directions. The ball variables have $r<R$. On them use
$$
      f_+(r;\rho)=\frac{r^2}{r^2+\rho^2},\qquad f_-=1-f_+ .
$$
Set **every other exponent to $1/2$**, also when varying $\rho$. The reference value is $\rho=R$. Define the reduced action $\mathcal A=S/b$ as the sum of $1-\operatorname{Re}U_p$ over **all** faces touching a variable link. In particular the set of summed faces does not depend on $\rho$.

In the code of D44, function *eval_profile_B_R* selects faces by their centers and *get_half_link* continues each radial function across the cutoff. This produces the first action column, including two different prescriptions for links outside the ball. The second action column uses the common exterior and all incident faces.

| $R$ | Face count in D44 | D44 action | Incident count | Fixed exterior action | $\partial_\rho\mathcal A$ at $R$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 18,432 | 9.7294271 | 23,808 | 9.9450321 | −1.6003247 |
| 7 | 70,728 | 9.7859436 | 85,416 | 9.9544600 | −1.1359695 |

Numbers in the table are rounded to nearest, with enclosing integer endpoints in units $10^{-12}$ in the replay. At $\rho=R$, differentiate only internal exponents by $\partial_\rho f_+=-2Rr^2/(r^2+R^2)^2$ and its negative for $f_-$. The negative derivatives are along admissible variations of the finite conditional Wilson integral with exterior held fixed. They rule out both displayed trial fields as local minima, even modulo interior gauge. They do not rule out nearby minima.

## 2. Exact equality and orbit counts

For a face, its four position vectors span a space of dimension at most three. Reflect through a hyperplane containing them. This orientation-reversing orthogonal map has the form $q\mapsto a\bar q c$ for unit quaternions $a,c$. For example, reflection with unit normal $n$ is $q\mapsto -n\bar q n$. It fixes all four $g_x$. For any exponents on these edges, the vertex changes by $g_x$ give
$$
        g_x (g_x^{-1}g_y)^f g_y^{-1}=(g_x g_y^{-1})^{1-f}.
$$
On this face $c^{-1}g_x g_y^{-1}c=g_x^{-1}g_y$ using the reflection. Thus replacing $f$ by $1-f$ simultaneously on the four edges leaves the real plaquette reading unchanged. This includes the common exterior. The vertex changes in this argument are algebra for a single face. They need not be allowed gauge moves in the frozen-boundary configuration space.

A signed permutation of the coordinates preserves all face readings for the radial profiles, after moving the face with the permutation. Indeed rotations in four dimensions are left and right quaternion multiplications by unit quaternions, so they act on the link ratios by common conjugation. This fact also follows by writing a rotation as an even number of the reflections above. Compose an orientation reversal with the reflection fixing the face to get the same conclusion. Reversing face orientation preserves its real part.

Take the two directions of a face first and write its absolute doubled center as $(a,b,c,d)$ with $0\le a\le b$ even and $1\le c\le d$ odd. Let $s=a^2+b^2+c^2+d^2$. The D44 cutoff is $s\le4R^2$, the incident cutoff is $s+1-2b<4R^2$ by the closest link midpoint. At integer $R$ the first set lies in the second by parity ($s=2\bmod 4$). Every incident type has $b\le2R$ and $d<2R$. Its multiplicity is
$$
    6(1+{\bf1}_{a\ne b})(1+{\bf1}_{c\ne d})
                    (1+{\bf1}_{a\ne0})(1+{\bf1}_{b\ne0})\,4 .
$$
This proves the enumeration used by the replay.

## 3. Direct-path bound

Interpolate by $f(r;u)=1/2+u(f_+(r;R)-1/2)$ for $|u|\le1$ on the variable links. Retain the common exterior. By §2 each face energy is even in $u$. For one link write $\theta=\arccos\operatorname{Re}(g_x^{-1}g_y)$ and $\delta=\theta(f_+(r;R)-1/2)$ inside, zero outside. Its factor along the path is a unit quaternion at angle $\theta/2+u\delta$. The $k$th derivative has norm $|\delta|^k$ for $k\ge1$. The product rule therefore bounds the twelfth derivative of a face reading by $(\sum_{e\in p}|\delta_e|)^{12}$.

Expand the total action through degree eleven by polynomial multiplication, with coefficients $c_j$ and remainder bounded in absolute value by $D|u|^{12}$ using that derivative bound divided by $12!$ and summed. Then
$$
     \mathcal A(u)-\mathcal A(0)\le
       u^2\left(c_2+\sum_{j=2}^5\max(0,c_{2j})+D\right).
$$
The parenthesis is below $-6.10$ at 5 and $-8.23$ at 7. Thus the path attains its maximum at zero and the height relative to the given endpoints is enclosed as follows.

| $R$ | $\mathcal A(0)$ | $\mathcal A(0)-\mathcal A(1)$ |
|---:|---:|---:|
| 5 | $(17.00925899472,17.00925899473)$ | $(7.06422689708,7.06422689709)$ |
| 7 | $(19.39777425782,19.39777425783)$ | $(9.44331425363,9.44331425365)$ |

These are **upper bounds** on the least action rise along unrestricted lattice paths between those endpoints. In the middle of this path a face has $1-\chi=2/9$. A hard admissibility restriction changes the path problem.

## 4. Which obstructions remain open

The smooth calculation at axial points $(R,0,0,0)$ in D44 is for a special plane and base point. Those points are absent from the shifted lattice above. The radial face in that calculation lies in a plane through the origin, so the link factors there reduce to commuting angular differences. This does not give a Gaussian equilibrium law for the full Wilson shell. On a compact sphere even a single conditional link has density proportional to $e^{h\cdot U}$ with $|h|\le6b$. In particular the full-support density allows microscopic departures from smoothness even with two smooth frozen walls.

[Lüscher's 1982 theorem](https://doi.org/10.1007/BF02029132) gives a sufficient small-field condition involving $\operatorname{Tr}(1-U_p)$ for a lattice topological charge. With the ordinary two-dimensional trace this is $2(1-\chi)$, and a cutoff .03 in that trace is .015 for the half-trace deficit. Both trial endpoints pass this local size comparison on the counted faces. Size bounds alone do not compute the relative charge of two configurations on a ball. A charge argument would need the boundary construction, the invariant and its evaluation. An admissible deformation obstruction also does not supply an equilibrium probability current for bare Wilson links.

The ratio $2\pi^2/(6\pi^2/11)=11/3$ is correct algebra. Deducing a gap obstruction from it would require control of the lattice free energy of all transition regions and of the shell law after the specified updates. The [rough-boundary calculation](WILSON_ROUGH_BOUNDARY.md) gives a way to omit whole families of microscopically smooth boundaries at fixed coupling. A large-scale obstruction surviving microscopic roughness remains possible.

Run **python3 -B scripts/wilson_sphaleron.py** with python-flint. The calculations agree at 192 and 256 bits.
