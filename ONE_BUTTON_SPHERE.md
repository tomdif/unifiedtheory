# One button on the sphere of clock directions

18 December 2026 · UnifiedTheory working note · [Cone and scalar calculation](SCALAR_CLOCK_VOLUME.md) · [Quaternion controls](scripts/one_button_sphere.py) · [Data](data/one_button_sphere.json) · [Lean arithmetic](UnifiedTheory/Audit/OneButtonSphere.lean)

**The answer to the film's question changes with dimension.** A single smooth clock direction with the saddle's winding is rigid under exact doubling. Combining two independently variable such directions is much stricter. Every continuous rule retaining both individual windings has a setting where the two orders of doubling disagree by **180 degrees**. This includes rules that look perfect on every individual circle through the chosen pole.

These are proposed deductions under the hypotheses below. The second experiment is a proposed test of a mechanism for combining clocks. The current microscopic Hamiltonian has no demonstrated operation with all these properties.

## 1 · What moves over from the film

The source is *The Clock With One Button*, 10 min 34 s, and the adjacent OrbitCore project. I compared the film, subtitles and the original proof, particularly §1 of Proof.md and the statements called `addition_stability` in Addition.lean and `calibrated_sign` in Calibration.lean. The clock in that proof is the continuous circle in turns with $D(t)=2t\bmod 1$, or a topologically conjugate system. Its results remain intact.

| Film | Corresponding experiment here |
|---|---|
| 1:45 and 2:31 · exchange the order and count turns | Double the input direction or the output direction. Replace the winding of a loop by the degree on a small three-sphere. |
| 4:12 · combine two inputs and require a neutral zero | Test both single-input restrictions first. If both have odd degree, a global doubling failure is unavoidable. |
| 5:33 · allow one degree at every setting | On the circle the predictor inherits the same error. A smooth three-sphere example below defeats that transfer. |
| 6:57 to 8:05 · two rulers and a half-turn discrepancy | The cone can stay unchanged while four-volume changes. Equating all normalized readings still leaves a free scale. |
| 8:05 · a globe passes only the first detour test | The extra three-stop hypothesis selects the circle. It fails on a round three-sphere, where three different equatorial points work as the film's flags. |

At an index-$j$ Morse point of a four-dimensional chart, the negative direction $T(r\omega)$ of a Lorentzian response, signed by a timelike clock gradient, is a map $S^3\to S^3$ of degree $(-1)^j$. The [companion proof, §§1–2](SCALAR_CLOCK_VOLUME.md) gives the homotopy and explains the [handle input from OpenAI's preprint](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/build/X-head.tex#L32-L49). The small sphere **surrounds** a critical point. It differs from a spatial slice and from the closed four-manifold. The count forces at least four saddle neighborhoods for the indicated histories. Each carries an odd degree. Whether two can be used as independent inputs is a further physical question.

Choose a chart pole $e=(1,0,0,0)$ representing zero. Write $q=(a,v)$ with $a^2+|v|^2=1$. Put

$$
 P_2(q)=2(q\cdot e)q-e=(2a^2-1,2av).
$$

This doubles the signed angle on every great circle through $e$. Identifying the sphere with [unit quaternions](https://www.cis.upenn.edu/~cis5150/gma-v2-chap9.pdf#page=16), it is $q\mapsto q^2$. More generally $P_k(\cos t,u\sin t)=(\cos kt,u\sin kt)$. The degree of $P_k$ is $k$. For positive $k$ the oriented volume form pulls back with angular factor $k\sin^2(kt)$ in place of $\sin^2 t$ for $0<t<\pi$. Integrating proves the claim, including by the signed formula for negative $k$. The button uses a chosen reference frame. Time evolution through the critical point has not been assumed.

## 2 · Two inputs force an antipodal error

Let $F:S^3\times S^3\to S^3$ be continuous. Let $m,n$ be the respective degrees of $x\mapsto F(x,e)$ and $y\mapsto F(e,y)$. When these restrictions reproduce the input, both are one. Even if each restriction has errors everywhere strictly below $\pi$ relative to the identity, normalized straight interpolation still gives both degrees one. An orientation reversal is also allowed by the odd-degree hypothesis.

**Proposition.** If $m,n$ are odd, take any three continuous buttons $D_1,D_2,D_o:S^3\to S^3$ of degree two. The relative quaternion

$$
 R(x,y)=D_o(F(x,y))\, F(D_1 x,D_2 y)^{-1}
 \tag{1}
$$

takes **every** value of the unit three-sphere. In particular the two answers are antipodes somewhere. The conclusion holds for degree $k$ in place of two whenever $k\bmod 8$ is one of $2,3,4,5,6,7$. Neither associativity nor commutativity of $F$ is assumed.

### Proof

The nontrivial external input is the classical Samelson product of two copies of the identity of $S^3=SU(2)$. The commutator $z(x,y)=xyx^{-1}y^{-1}$ descends to $S^3\wedge S^3=S^6$ and generates $\pi_6(S^3)=\mathbb Z/12$. See [Tsutaya, §5, Example 5.2 and the preceding splitting](https://www2.math.kyushu-u.ac.jp/~tsutaya/lecture_evaluation_20150724.pdf#page=8) and [the independent statement for unit quaternions](https://eprints.soton.ac.uk/424732/1/Ingrid_MembrilloThesis.pdf#page=105). I use that computation as an input.

1. Up to homotopy every $F$ is $x^m y^n z^c$, with $c$ modulo 12. To see this, first multiply by a constant to ensure $F(e,e)=e$. Peel off the actual two axis restrictions by multiplying by their inverses in reverse order. The remainder equals $e$ on the wedge of the two axes, so it factors through the smash product. Each axis restriction is [classified by degree](https://www.math.auckland.ac.nz/~hekmati/Books/Quick.pdf#page=277). The same sphere degree classification permits replacement of the three buttons by $P_k$. These replacements are only for the homotopy calculation.
2. The smash component injects into homotopy classes on the product. Given a homotopy between wedge-trivial maps, at each time translate its value at $(e,e)$ to $e$, then peel off its two axis restrictions as above. The endpoints stay fixed and the modified homotopy factors through the smash. The component is also central. A representing map on $S^6$ may be supported in a small ball away from the collapsed wedge point by a degree-one pinch. Any conjugating map on that ball can be contracted to the constant identity. On the boundary the conjugated map stays the identity. This makes conjugation homotopically trivial.
3. Use the convention $xy=zyx$. The multiplication law of the three coordinates is
$$
 (m,n,c)(a,b,d)=(m+a,n+b,c+d-na).
$$
Raising the output to $k$ therefore gives central coordinate $kc-\binom{k}{2}mn$. Raising both inputs first multiplies $c$ by $k^2$, the degree of $P_k\wedge P_k$. Indeed the top relative homology generator is the product of the two degree-three generators. The two axis coordinates in either order are $(km,kn)$. Thus (1) has only the central class
$$
 \boxed{\displaystyle -\binom{k}{2}(mn+2c)\pmod {12}.}
 \tag{2}
$$
4. For doubling this is odd. More generally, $mn+2c$ is odd and $4$ does not divide $\binom k2$ for the six listed residues. Hence the class is nonzero for every $c$. A map missing any point of $S^3$ would factor through a contractible punctured sphere. This proves surjectivity for the original buttons as well. At $k=8$, $m=n=c=1$ makes (2) vanish. Vanishing removes this obstruction only.

**A short independent check of the exact case.** Restrict the inputs to two circles with perpendicular imaginary axes. A pair of angles with dense simultaneous doubling orbit exists, for example by concatenating every finite word of binary digit pairs. Exact commutation forces the image of that whole orbit into one closed great circle through $e$, the powers of a single output. Continuity puts both axis images there, incompatible with copying both distinct circles. This argument alone supplies no quantitative 180-degree statement.

### Concrete attempts to defeat the bound

For $F(x,y)=xy$, take $x=i$ and $y=j$. Then $(ij)^2=-1$ while $i^2j^2=+1$. For all twelve representatives $xy[x,y]^c$, $[i,j]=-1$ and the same witness works. On every common circle through $e$ these rules reduce to ordinary angle addition and pass exactly. Thus arbitrarily many perfect tests confined to single circles can miss the obstruction.

A one-degree left translation $F(x,y)=a x y$, $a=\cos\alpha+i\sin\alpha$, $\alpha=1^\circ$, lowers that example's disagreement to $179^\circ$. The exact failure moves to $x=\sin(\alpha/2)+i\cos(\alpha/2)$, $y=j$. Direct multiplication gives $y a x=-x y$. The program checks both readings.

If $F$ has certified Lipschitz constant $L$ for the maximum of the two input distances and the buttons are the actual $P_k$, the order discrepancy is $2kL$-Lipschitz by the triangle inequality and bi-invariance of the round distance. An $h$-net contains a value at least $\pi-2kLh$. Without that coverage and regularity, a grid cannot certify a uniform pass. The topological claim uses complete input spheres. A local patch, a single common phase, dependent inputs, an undefined output at zero amplitude or a rule carrying additional state can violate the hypotheses.


## 3 · One smooth direction is rigid

Suppose $U:S^3\to S^3$ is continuous, differentiable at $e$, and satisfies $U(q^2)=U(q)^2$. The unique fixed point gives $U(e)=e$. Write $A=dU_e$ in tangent coordinates. Along $q=\exp(tu)$, $|u|=1$, iterate from a tiny root,

$$
 U(\exp(tu))=U(\exp(2^{-l}tu))^{2^l}
 \longrightarrow \exp(tAu).
$$

Indeed, the local logarithm at $e$ equals $2^{-l}tAu+o(2^{-l})$. At $t=\pi$ compare $u$ and $-u$, which represent the same input. This forces $\sin(\pi |Au|)=0$. Connectedness of $S^2$ gives a single nonnegative integer $p=|Au|$. Either $U$ is constant or $A=pQ$ for $Q\in O(3)$. Consequently

$$
 U(\cos t,u\sin t)=(\cos pt,Qu\sin pt),\qquad
 \deg U=p\det Q.
$$

Degree $\pm1$ forces $p=1$. The entire spherical calibration is rigid up to an orthogonal map fixing the pole. This includes orientation reversal. With continuity alone, replace $Qu$ by any continuous odd $b(u)$, for example a normalized nonspherical linear stretch. The resulting map still commutes exactly with squaring and usually fails differentiability at the pole.

### How much error is inherited?

Use radians and assume $U(e)=e$, $\deg U=\pm1$, a uniform doubling discrepancy at most $\delta$, and the local bound

$$
 d(U(\exp(tu)),\exp(tAu))\le L t^2 \quad (0\le t\le t_0)
$$

for a fixed linear $A$. For any $M=2^\ell\ge\pi/t_0$, the round metric makes squaring 2-Lipschitz. Iterating from angle $t/M$ gives a uniform comparison to $\exp(tAu)$, $0\le t\le\pi$, within

$$
 \eta=(M-1)\delta+L\pi^2/M .
$$

If $\eta<\pi/2$, compare opposite descriptions of $-e$. Their two predictions are within $2\eta$, which puts $|Au|$ within $\eta/\pi$ of an integer. The integer $p$ is independent of $u$. If $p=0$, the map lies within $2\eta<\pi$ of a constant, contradicting degree. Otherwise the polar factor $Q$ of $A$ satisfies $\|A-pQ\|\le\eta/\pi$ by the singular value bounds. The round exponential is 1-Lipschitz on the Euclidean tangent space, by the radial and transverse factors $1$ and $|\sin t/t|$. The model with $pQ$ is within $2\eta$, hence has the same degree and $p=1$. Choosing a dyadic $M$ near $\pi\sqrt{L/\delta}$ gives order $\sqrt{L\delta}$ for fixed positive $L,t_0$ and small $\delta$.

### A smooth example showing the square root is needed

For $0<\tau\le1$ let $q=(a,v)$, $r=|v|$, $u=v/r$, $h=\tau r^2/(r^2+\tau^2)$. Let $b_h(u)$ be the unit normalization of $((1+h)u_1,u_2,u_3)$. Put $U_\tau(q)=(a,r b_h(u))$ and fix the two poles. The formula is smooth because the squared denominator after cancellation is $1+(2h+h^2)v_1^2/r^2$ and $h/r^2$ is smooth. It is homotopic to the identity. The speed of $b_h$ in $h$ is at most one.

* The error against the identity is at most $rh\le r^2/2$. Thus $A=I$ and $L=1/2$ work uniformly.
* Squaring changes $r$ to $r'=2|a|r$. The order discrepancy is at most $r'|h(r')-h(r)|$. With $s=\min(r,r')$, $r'\le2s$ and the difference is at most $\tau^3/(s^2+\tau^2)$. Thus the uniform discrepancy is at most $\tau^2$.
* The orthogonal equatorial pair $(i+j)/\sqrt2,(i-j)/\sqrt2$ moves closer. Any isometry preserves its separation, so its worst error is at least half the change, exactly $\arctan(\tau/(2(1+\tau^2)+\tau))$ as a lower bound. This is at least $\tau/8$ since the new inner product is at least $h(1)/(1+h(1))$ and the angular change dominates this inner product.

At $\tau=1/8$ the **certified** order error is at most $0.89525^\circ$, yet every isometry misses somewhere by at least $3.31778^\circ$. The sampled maximum of $0.25245^\circ$ for the order test is only a lower estimate of its supremum. This smooth family rules out a universal linear transfer even with the displayed local quadratic control.

## 4 · What this tests in UnifiedTheory

**A measurable consequence of the one-input test.** Work in a quadratic Morse chart with $n=H\omega$, $H$ an orthogonal reflection in $j$ axes. For any saddle, choose the pole in a positive axis. Suppose the measured signed negative direction $T(r\omega)$ commutes with doubling on that shell. Smoothness and degree give $T=R\omega$ for a pole-fixing orthogonal $R$ with determinant $\det H$. The relative orthogonal map $H^tR$ fixes the pole and acts as a three-dimensional rotation of angle $\theta$ in its orthogonal complement. Positivity requires $\theta<\pi/2$. It leaves two axes fixed, including the pole.

Here $T\cdot n=1-(1-\cos\theta)z$, where $z$ is the squared projection onto the rotating plane. Under uniform surface measure on $S^3$, $z$ is uniform on $[0,1]$ by polar coordinates in two perpendicular planes. The [companion equation (3)](SCALAR_CLOCK_VOLUME.md) gives $\Gamma\ge a/\chi\ge (T\cdot n)^{-2}$ and now $J=1$. Thus the cone integral per logarithmic radius, divided by its sharp floor $1152\pi^2$, is at least

$$
 \int_0^1 [1-(1-\cos\theta)z]^{-8/3}dz
 = \frac{3((\cos\theta)^{-5/3}-1)}{5(1-\cos\theta)} .
$$

The continuous value at zero is one. At $60^\circ$ this is at least **2.60976 times** the floor, verified by independent quadrature. A perfect one-button test can still leave such a tilt. It also allows changes of the three positive eigenvalues and arbitrary overall positive scale. The companion's models A, B and C have exactly the same $T=H\omega$. Only the full cone detects B. Independently calibrated volume detects the difference between A and C.

**Why an array of ordinary clock hands is insufficient under a global decoder.** Every continuous phase reading $S^3\to S^1$ admits a continuous real lift by [covering space theory](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf#page=176). Lift each component of an arbitrary product and contract the lifts linearly. Any continuous decoder defined on the entire product then produces degree zero. A nonzero-degree $T$ must be antipodal to that prediction somewhere, or straight interpolation would preserve degree. A decoder defined only on a constrained image can escape this argument. For example encode each coordinate $\omega_i$ as a phase $\omega_i/8$ in turns. On the image one can unwrap all four small angles and recover $\omega$ exactly. Extending that decoder continuously to all phase settings is impossible.

**Practical decision.** Test the ordinary circle rule on an actual phase such as an ordered XY spin orientation. Keep the signed direction on $S^3$ separate. A proposed merger of two independent directional inputs must specify how it evades §2 or exhibit the predicted failure. The important cases to inspect are a vanishing amplitude, a restricted domain of allowed inputs and an additional frame variable. A pair of future directions at one point may already be restricted to a contractible patch. The calculation alone supplies no new law of dynamics and does not determine an absolute length or time unit.

## 5 · Verification boundary

The [13 Lean results](UnifiedTheory/Audit/OneButtonSphere.lean) check integral normal-form arithmetic, powers, the order difference, the divisibility obstruction, the boundary at eight and parts of the metric estimates. The [axiom audit](scripts/CheckOneButtonSphere.lean) records the dependencies. The Samelson product, passage from continuous maps to triples, degree argument, differentiability and error estimates are written mathematics outside the formalization.

The [Python program](scripts/one_button_sphere.py) exercises all twelve twisting classes for unit axis degrees, the translated witness, the residue formula by repeated multiplication with all odd axis residues for buttons 2 through 25, the smooth counterexample and the rotation integral. Those checks test examples and computations. The universal claim depends on the argument above and its external topology input. No claim of historical priority is made.
