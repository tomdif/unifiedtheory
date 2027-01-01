# Carrying the Wilson dilation estimates down in coupling

26 December 2026 (New York) · Proof for review · [Two-link lemma](WILSON_PAIR_EXTENSION.md) · [Checker](scripts/wilson_dilation_interval.py) · [Record](data/wilson_dilation_interval.json) · [Scalar algebra](UnifiedTheory/Audit/WilsonDilationInterval.lean)

## 1. Statement and conventions

Put $B=51/50$, $b=xB$, $0<x\le1$. Use the $6^3$ spatial torus and the notation of the [two-link lemma](WILSON_PAIR_EXTENSION.md), in particular
$$
 u=c_1(b),\quad v=c_2(b),\quad w=u^4,\quad c=1+4u^6,\quad
 c_j(b)=I_{j+1}(b)/I_1(b),\quad \rho=1.080704/.967086 .
$$
A bar denotes evaluation at $B$. **All comparison tables use their old numbers**, including $W,f,g,h,t$ for a chosen row. The actual weights in the integral and its square rotation use $b$.

We prove the following transfer of bounds from [the endpoint proof](WILSON_PARALLEL_CONTACTS.md). These are bounds in units of $\lambda=\ell_0^2/Z_2$, including the compatible square products.

* The two-layer dilation estimates on a prescribed active set retain their endpoint upper bounds, with a gain $x^{.90N}$ for an ordinary degree list of size $N$ before removing any traceless square lobes. The gain $x^{.84N}$ still works when those lobes are included in $N$. Here spectator squares in the positive subset enlargement are excluded from $N$.
* In particular all four sector bounds for the [remaining pairings](WILSON_PARALLEL_CONTACTS.md#1-scope), at degrees $22$ through infinity, retain their prices. The estimates on shorter components by the same method also keep their prices, including marked traces, multiple components and partially integrated graphs.
* In the [nine-row table](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison) the trace columns $T,U_+$ extend, as do the magnetic column $d^*$ for $K,Y$ and the six degree-ten rows. We leave the magnetic column for $J$ and the magnetic square caps to a separate calculation.

Two different comparisons are needed. The pressure is bounded **before** rearranging its per-face estimates into products over links. The loss from a detour that attenuates some couplings is paid **before** integrating its scalar parameter.

## 2. Keeping the covariance used by the endpoint proof

In the [decoupling](WILSON_LINK_DILATION.md#3-decoupling-all-active-links) let $a$ be a coefficient, $U,V$ two unit quaternions, $O$ a fixed orthogonal transformation. On every original two-variable face, for $s\ge a$, write
$$
 e^{a U\cdot O V}=\mathbb E \exp\big[
   \sqrt a\,\xi\cdot(U+OV)+\sqrt{s-a}\,(\eta\cdot U+\eta'\cdot OV)-s
 \big].                                                           \tag{1}
$$
These are three independent standard real four-dimensional Gaussians. Use fresh triples per face. This is the variance adjustment of [the single-layer history](WILSON_LINK_DETOURS.md#3-a-terminal-bound-for-an-arbitrary-history) on both layers and also on the faces joining the two layers. For the two-layer calculation set $a=b$, $s=B$.

After separate Haar integration in the linear fields, keep the degree factors $R_j$ and reintroduce Haar variables with all those fields multiplied by $\ell$ as in the endpoint proof. Integrating (1) now gives exponent
$$
       a\ell^2 U\cdot OV+s(\ell^2-1).
$$
Conditional on the reintroduced links the independent Gaussian groups have changed means and unchanged covariances. Each endpoint receives marginal covariance $sI_4$. The cross covariance is allowed to vary. The radial and angular estimates use only the following properties.

* In the radial estimate each face group touches at most two functions. Cauchy–Schwarz in that group uses only the two marginal second moments. Repetition gives precisely the individual Gaussian estimates at variance $(1+i)B$ with $i$ incident spatial double contacts.
* For real feature vectors first take the half sum of the two squared lengths after smoothing. In either summand only one layer's directions remain. The temporal Gaussians are private to each of those links and give variance $B$ each. Their means can be arbitrary. Thus the scalar and degree-two angular functions in [the angular argument](WILSON_LINK_DILATION.md#6-retaining-the-angular-information-for-a-simple-polygon) are unchanged. The remaining spatial groups still touch at most two functions and have the same individual marginal variance per incidence. This proves the same product estimate for several directed circuits at once, also if other links are held fixed.

A three- or four-variable face uses its original first and secondary splits at the **actual** coefficient $a$. For an upper reference $s\ge a$ put $z_m=1-t_m(s)/R$, with $t_m$ and $R$ from the endpoint split. Use
$$
 t_m(a)|\xi|\le t_m(s)(R+|\xi|^2/R)/2 .
$$
Completing the square gives target $a\ell^m/z_m$ and a constant at most $C_m(s)$. Indeed the part multiplying $a/2$ in that constant is
$(s_1\ell^{2(m-2)}+\ell^4/s_1)/z_m-s_1-1/s_1\ge0$, where $s_1$ is the split parameter of that face. A one-variable face just goes to $a\ell$. Write $B_m(s)$ for the four targets at the upper reference. Thus for all four types **the multiplier is fixed** at $B_m(s)/s$. In particular in two layers our targets are exactly $x B_m(B)$.

These comparisons are used after making the integrands nonnegative in the same order as in the endpoint proofs. In particular any signed angular average is done before taking the absolute value that discards that angle. The positive enlargement of a three- or four-variable face is valid with the private temporal averaging done first, since its bound is uniform in the first and secondary noises on the other faces.

## 3. Pressure by increasing a single coefficient

During [the two-layer integration](WILSON_LINK_DILATION.md#4-partition-cost) follow the old polygonal path times $x$. At any subinterval let $S,T$ be the **unscaled** upper endpoints for spatial and temporal couplings. Unchanged retained faces have coefficient $b$. The [pair extension §§2–3,6](WILSON_PAIR_EXTENSION.md#2-a-ball-of-pair-interactions) proves the bounds on $R,r$ and single means with the old numerical inputs. For a spatial common face the unscaled coefficient after exponential replacement is at least $B-.0144>1$. All required field ranges are valid since $S<1.5$, $T<1.16$ and the original sharper radii are unchanged.

Consider the pressure derivative at just one face $p$ of the path. Temporarily raise **only this face** to the unscaled upper endpoint $S$ or $T$. Its own expectation of $\tau_p$ can only increase since its derivative is a variance. Delete this face for the pressure calculation. The law after deletion is independent of the temporary increase. Thus its four sides have the old [deleted-face moment bounds](WILSON_LINK_DILATION.md#7-bounding-the-pressure-on-one-changed-face) $m_j$, by the preceding recursion and monotonicity of $c_j/c_1$. In particular the fields in that calculation still use the smaller exterior coefficients.

Restoration now uses the *unscaled* face parameter. The very same coefficients of $(\tau-p_*)e^{S\tau}/Z(S)$ or its temporal version, with $p_*$ the original positive upper price, apply. The positive-coefficient and factorial-tail checks were made at precisely those arguments. The log partition increase is bounded by the sum of the old upper derivatives times $x$ times the old increments. We may drop $x$ here because the derivative bounds are positive. Add the original face constants from §2. This proves the same upper bound
$$
              q_T |F|+2\sum_{m=1}^4 q_m n_m                       \tag{2}
$$
for the log ratio with the decoupling constants included. Missing interactions and untouched faces retain the conventions of the original argument. If some fully active faces have been deleted, count only the incidences present.

Only now redistribute (2) over links and contacts by the old equality using $A_0=q_T+8q_1,\ \Delta=q_2-2q_1$. In particular we never order the **difference** of two coupling-dependent prices using their separate upper bounds. Sections 2–3 apply to all eight original rows and the extra row $\ell=1.015$ of [square removal](WILSON_ROUTED_SQUARES.md#4-a-local-estimate-for-the-remaining-pairings).

## 4. Circuit sums and deletions

Take the absolute value or perform the angular estimate exactly as in the [routing calculation](WILSON_BRANCH_TRACE.md#3-bounding-a-routing). After §§2–3 the only varying factors of an ordinary degree list in its price are the electric factors. By [the radial bounds](WILSON_PAIR_EXTENSION.md#5-radial-factors-and-the-shared-edge), $c_j(b)\le x^{.90j}\bar c_j$ for **every** $j$. This also holds for a link held fixed, whose unitary direction is retained. We can therefore first extract $x^{.90N}$ and then use the original comparisons $R_j$, angular factors, incidence counts and factorial majorants. Any angular correction on losing an integrated single is made with the old $t$. The vertex projection, pairing restriction, factors for a choice of root and treatment of repeated strands are independent of the Wilson parameter.

For a [traceless square lobe](WILSON_BRANCH_TRACE.md#4-removing-an-outer-square-in-the-traceless-channel) the fundamental electric factors remain on its four sides. For the harmonic restoration use
$$
 A_j=(j+1)\sqrt{j(j+2)/12}\,\frac{2(j+1)c_j(b)}{b}
     \le x^{-.10}\bar A_j .
$$
This uses the traceless channel alone. Charge the old $L_j$ after taking out the four electric factors relative to their endpoint values. The partition comparison omits precisely the same fully active face on each layer, so the deleted interaction has the same saving in the **comparison exponent**. In the squared sum (3) there the two amplitudes and one division by $c$ together cost at most $x^{-.20-.0053}$ relative to their old estimates. There are at most $N/4$ such disjoint lobes. This proves the gain $x^{.84N}$, since $4(.90-.84)>.2053$.

For [a rung next to a polygon](WILSON_SHORTEST_RETURNS.md#5-multiplying-a-simple-polygon-by-a-rung), $v/u^2\le\bar v/\bar u^2<.681$ by the two-link lemma. The prefactor $16v/[3(4-3v/u^2)]$ of the replacement is bounded by $x^{1.8}$ times the endpoint value. This accounts for the middle degree two while the outer degree six and the polygon use the ordinary argument. The square columns in that allocation remain available by the same support identities.

All subsequent comparisons can be done on this single set of endpoint prices. In particular taking a minimum across policies, allowing a bound on a whole bin, or subtracting a specified list of **charged summands** before replacing their prices does not subtract any upper bound from an unknown expectation. For the infinite sums, use the same nonnegative majorants after dropping powers of $x$ uniformly. The normalizing ratio for spectators is at most $\rho$ by [the square comparison](WILSON_PAIR_EXTENSION.md#6-the-recursions-with-extra-plaquette-factors). It is charged once.

## 5. Which mark is cheaper

Some of the recorded prices are minima over **two** mark bounds. We verify both.

**Deleted mark.** In [the orbit estimate §4.2](WILSON_LOOP_ORBITS.md#42-deleting-the-square) the selected sides of the mark have no contact with the active polygon. One first integrates their conditional product, then smooths the polygon. The conditional multiplier is independent of the active links, and the exterior average after (2) has increased couplings bounded by the scaled targets. The nominally unscaled moment bounds apply by §3. The mark still has unmodified fields from three staples and a temporal coefficient $b$. The product cap $9+36R+\cdots$ is at least $2(3+6R)$ and the signed cap is positive. The comparison of the tilted fourth moment in [the two-link argument](WILSON_PAIR_EXTENSION.md#6-the-recursions-with-extra-plaquette-factors) permits $x^{-.56}\bar J$ for the old upper estimate $\bar J$ of $W_e$. Also $M=\sum(j+1)\alpha_j\le x^{-.28}\bar M$. Therefore
$$
             (w/c^2) M^{2-i/2}J^{i/4}
$$
costs at most $x^{3.6-.0106-.56}$ times its endpoint bound for $i$ chosen sides. The same argument works with the tiered estimates of [marked faces §3](WILSON_MARKED_FACES.md#3-two-face-marks-by-conditional-integration). At tier zero use the three-staple supremum. At the other tiers the upper numbers still have $P\ge S$ in the notation of the two-link argument. Uniform consecutive pair estimates just use the nonnegative extremal dot-product bound. At each additional conditioning, the allowed groups and forbidden sets are unchanged. This argument applies to the probability weighted by the nonnegative path product because the recursive estimates only use groups disjoint from its dependencies.

**Undeleted mark.** Consider [the alternative §4.1](WILSON_LOOP_ORBITS.md#41-keeping-the-square). Keep all deleted-face moment caps $m_j$ and the factorial tail $E$ at their unscaled upper numbers. The denominator of the ratio there can only increase because the subtracted coefficients $d_j=(j+1)c_j(b)$ decrease as $b$ decreases. Write $h_j$ for the numerator coefficients of $(X-2u)^2 e^{bX/2}/Z(b)$. By multiplying the centered expansion by $X-2u$,
$$
 h_0=\alpha_1,\qquad
 h_j=\alpha_{j-1}+\alpha_{j+1}-2u\alpha_j \quad(j\ge1),\qquad \alpha_0=0 .
$$
Let a dot denote $b\,d/db$. From the second derivative calculation in [the two-link lemma §5](WILSON_PAIR_EXTENSION.md#5-radial-factors-and-the-shared-edge),
$$
            -.28\alpha_j\le\dot\alpha_j\le j\alpha_j .
$$
For the upper bound use $b^2(r'_{j+1}-u')\le B^2/6<1\le j$ in that identity and $b(\log c_j)'\le j$. When $j\ge2$ put $A=\alpha_{j-1}+\alpha_{j+1}$ and $D=2u\alpha_j$. Then
$$
 \frac D A\le 2u\frac{\alpha_j}{\alpha_{j-1}}
     \le\frac{b^2}{3.6(j-1)}\le\frac{.289}{j-1}.
$$
Indeed use $c_j/c_{j-1}\le b/[2(j+1)]$ and the two bounds on the logarithmic derivatives. Hence $h_j>0$ and $\dot h_j+3h_j\ge2.72 A-(j+4)D\ge0$.

For $j=1$ use $\alpha_2\le12v/b\le b/2$, $\alpha_1\le1$ and $2u\le b/2$. Thus $|\dot h_1|\le2b\le2.04$. The old $m_1$ is at most
$$
 \left[(.0119(3\cdot1.5+1.16+3\cdot.0144)^2)^{1/4}
                        +3\cdot .000053\right]^4<.4 .
$$
Here the different-staple scalar products in the spatial field estimate can be capped at one. If a recursion used a larger intermediate bound one may always clip it at one and thereby improve the final numerical price. Also $\alpha_1=4u'\ge4\cdot.239\cdot.90>.86$. Thus the term $h_0$ pays even for the worst slope of $2m_1|h_1|$, since $2.72\cdot.86>2\cdot.4\cdot2.04$. This holds almost everywhere and the functions are locally absolutely continuous, including across zeros of $h_1$. Hence
$$
 b^3\left(h_0+\sum_{j=1}^{15}(j+1)m_j|h_j|+E\right)
$$
is nondecreasing. The tail estimate with fixed $E$ remains valid by the same factorial upper series. This price has the additional factor $w/c$, giving an overall gain at least $x^{3.6-.0053-3}$ in the sense of an upper multiplier. Both alternatives therefore preserve the minimum.

## 6. The one-layer estimate with rotations

In the [empty polygon coordinates](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix) each retained linear factor is $1+2u^5 X$. Use the positive spherical mixture there with radius $x\delta$, $\delta=.0141$. This is allowed since
$$
           c_1(x\delta)\ge x c_1(\delta)>4x\bar u^5\ge 4u^5 .
$$
Conditionally, each plaquette has a fixed rotation and coefficient between $x r_0$ and $x s$, where $r_0=B-2\delta,\ s=B+2\delta$. On a face meeting the symmetric difference the upper bound improves to $x s_0$ with $s_0=B+\delta$.

For the original orbit rows, in (1) use reference variance $s_0$ on two-variable faces. The marginal variance then dominates the original lower variance $B-\delta$ per incidence. The supremum over the mean cannot increase under this additional Gaussian convolution. For the [history rows](WILSON_LINK_DETOURS.md#3-a-terminal-bound-for-an-arbitrary-history), use reference $s$, even after previous attenuations. For the remaining faces use the same reference as for two-variable faces of that row in §2. Thus the terminal dilation multipliers are independent of the attenuations. The unattenuated target increments are at most $x$ times the old upper increments.

Use the pressure path that raises all coefficients by the same amount up to their individual targets, with each subinterval scaled by $x$. At an unscaled upper bound $S$, for consecutive pairs divide the actual common coefficient by $x$ and clamp to $[1,1.16]$. The lower endpoint now matters because $r_0=.9918$. The difference in **actual** coefficient is at most $x\max(1-r_0,S-\min(S,1.16))$. The variance bound in [the original calculation](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix) therefore suffices. Fixed rotations are isometries. For the signed term one can take the nonnegative bound $V=S_{\rm sum}/2$ with $S_{\rm sum}$ the upper bound on the sum of the two squared lengths. Equation (3) of the two-link lemma allows the original angular price. The remaining spatial moment estimates then apply to the shortened fields. As in §3 raise just the target interaction to the unscaled upper value, so the same pressure polynomial and all its coefficient signs apply. This establishes the old row estimates for the **unattenuated** partition comparison.

## 7. Paying for the smaller detour coefficients

For a history with fundamental and adjoint steps, use [the reverse restoration proof](WILSON_LINK_DETOURS.md#4-restoring-the-incident-coefficients) and [the adjoint extension](WILSON_ADJOINT_DETOURS.md#4-integrated-histories-and-the-magnetic-matrix). At a step with $d$ previously untouched faces the lower bound on $\mathbb E_0|H|^2$ is now $x^2 A_d$, where $A_d=21d/40$. Indeed each fresh coefficient is at least $x r_0$ and all dilated coefficients are at most $1.45$. The variance check gives $r_0^2(1-c_1(4.35)^2)>.525$. Thus for attenuation $y$ the old power-series comparison now gives
$$
  \frac{P_d(xy)}{P_d(x)},\qquad
  P_d(t)=1+A_dt^2/8+A_d^2t^4/192+A_d^3t^6/9216 .
$$
Each detour itself carries one or two original coefficients. Each of these costs at most $x$ times the old upper coefficient, with the previous attenuations left as they are. For $k=1,2$,
$$
 \boxed{\displaystyle x^k\,\frac{P_d(xy)}{P_d(x)}
          \le\frac{P_d(y)}{P_d(1)} }\qquad(0\le y\le1).               \tag{3}
$$
In fact $P_d'(1)\le318927/512000<5/8$ through $d=4$. Consequently $P_d(1)-P_d(x)\le(5/8)(1-x)$, $P_d(x)\ge xP_d(1)$, and $P_d(xy)\le P_d(y)$. This also covers the stopping option with no dilation. The improvement holds **pointwise in the entire history**. Integrate the same powers for later uses of a face, and keep the original telescoping ratios of rational moments. There is no need to compare quotients of different numerical integrations.

The normalization on an entry for two supports is $c^{-(l_i+l_j)/2}$ with at most four incident faces per occupied link. For the $K$ matrix the exponent is at most 32, while the column carries $u^n$, $n=6,8$, in its Schur estimate. Thus $.90n-.0053\cdot32>.84n$. For each degree-ten family the exponent is at most 40 and the electric column gains $x^9$. For the separated pairs in [the $Y$ matrix](WILSON_SIX_PAIRS.md#4-the-magnetic-matrix-without-enumerating-quadruples) use at most 48 and the electric factor $u^{12}$. Apply these comparisons entry by entry to the **unfactored** nonnegative bounds. After extracting the powers of $x$, use the original Schur vectors and the old subtractions for nonconflicting columns with the endpoint numbers fixed.

## 8. Application to the trace estimates

Here is the accounting used for the [last scalar inequality](WILSON_PARALLEL_CONTACTS.md).

| Term | Bounds retained | Reason |
|---|---|---|
| Short windings and further simple polygons | $.003045$ total for the three initial directions, $.002112$ neutral from degree 12, $.001250+.000916$ further winding | [Chord calculation](WILSON_CHORD_WALKS.md#4-exact-short-lengths-and-replay) with §§2–4 |
| Single replacement at a join and higher spins | $.00146$ combined, of which $.000454$ covers the higher spins | [Two-link lemma §7](WILSON_PAIR_EXTENSION.md#7-the-path-prices) |
| Pairs of six-link polygons | $.003352$ neutral supplement, $.000144$ winding, $Y$ trace and mark | [Pair estimate](WILSON_SIX_PAIRS.md) with §§2–5 |
| Connected branching supports through degree 20, after the neutral degree-ten selection | $.011163$ neutral supplement and $.000959$ other fluxes | [Partial integration](WILSON_EDGE_REMOVALS.md), [shortest returns](WILSON_SHORTEST_RETURNS.md) with §4 |
| Several components | $.007968+.010765$ neutral and $.001384+.000912$ other | [Polygon insertions](WILSON_POLYGON_INSERTIONS.md), [branch products](WILSON_BRANCH_PRODUCTS.md), [rung correction](WILSON_SHORTEST_RETURNS.md#5-multiplying-a-simple-polygon-by-a-rung) |
| $K$ and six selected neutral degree-ten families | Both trace columns | [Partial marks](WILSON_MARKED_FACES.md#1-scope-and-order-of-integration), [mixed supports](WILSON_ADJOINT_DETOURS.md#5-all-square-coordinates-and-the-marked-ones) with §§4–5 |
| Remaining pairings | $.01663,.00435,.00136,.00056$ by flux per sector | [Routing](WILSON_ROUTED_SQUARES.md) and [parallel contacts](WILSON_PARALLEL_CONTACTS.md) with §4 |

For the two trace columns of $J$ use [the marked path bounds](WILSON_MARKED_FACES.md#3-two-face-marks-by-conditional-integration). The two path norms cost at most $x^{-1.12}$ extra together, a mark at most $x^{-.56}$ before its $w$ factor, and there are at most four inverse powers of $c$. The unmarked prefactor contains $u^6$, so even the unmarked estimate gains a multiplier at most $x^{4.2}$. Use the endpoint sign weights by the [rung inequality](WILSON_PAIR_EXTENSION.md#5-radial-factors-and-the-shared-edge). This proves the two trace estimates for $J$. It does not by itself bound the magnetic reading for that family.

This accounting uses the same positive decomposition and assignments of square columns as [square removal §§2–3](WILSON_ROUTED_SQUARES.md#2-extracting-the-squares-in-a-positive-decomposition). The counts depend only on geometry and the Haar frame. The electric identity on inserting a spectator is always $u^4=w$. All entries in this section have already been divided by $\lambda$, with the common bound $\rho$. In particular the calculation no longer uses a raw tail divided by the constant $1.67219$.

~~~sh
python3 -B scripts/wilson_dilation_interval.py --pressure
~~~

The verifier checks the derivative and exponent margins, the detour slopes, the face ranges and the mixture and variance inequalities. With the switch it recomputes all 25 rows of the pressure integrations at 160 and 256 bits. The Lean file proves scalar implications, including (1) at the level of its Gaussian exponent, (2) after rearrangement and the budget for (3). The group integrations, support classifications and existing interval and integer tables are separate inputs.
