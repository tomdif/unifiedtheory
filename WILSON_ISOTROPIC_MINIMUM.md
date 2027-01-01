# The absolute classical minimum and a local energy inequality for all histories

26 December 2026 · Proof for review · [Stationary branch](WILSON_ISOTROPIC_SADDLES.md) · [Earlier localized comparison](WILSON_SYM27_CLASSICAL_LOCAL.md)

## 1. Results

Use the Wilson action, the isotropic transverse paths and the classical normalized pin prices of [the stationary calculation (1)](WILSON_ISOTROPIC_SADDLES.md#1-statement-and-scope). No Haar integration is made in the results below. Write $\mathcal E$ for the sum of all original prices in a history. These are Wilson prices at level zero and pin prices at each subsequent level. Regard them as a nonnegative atomic measure $\mathcal E(du)$ at their base points in the continuous periodic torus in **output** lattice units. All distances use periodic $\ell^1$. Write $e_x(V)=\sum_{p\text{ based at }x}|1-V_p|^2$ and $\delta(V)$ for the maximum face chord. The final field is $V$. All periodic lattices have the successive dyadic spacings of the construction.

**Theorem.** With positive constants independent of the number $s$ of steps and of the periods, there are the following bounds.

1. For **every** history and **every** output, even with zero pin means, and any final site $z$,
   $$
        \sum_x e^{-\lambda d(z,x)}e_x(V)
              \le C\int e^{-\lambda d(z,u)}\,\mathcal E(du),
                           \qquad 0\le\lambda\le\lambda_*.            \tag{1}
   $$
   In particular the absolute minimum $\mathcal T_s(V)$ obeys $\mathcal T_s(V)\ge c S_W(V)$ on the **whole** compact field space at every depth. The same result holds for every prefix with distances in that prefix's last lattice units.
2. For $\delta(V)\le\delta_*$ the absolute minimum equals the regular stationary value $A_s(V)$ constructed in the preceding note. The minimizing history is unique in the simultaneous tree gauge, and its fields obey $\delta(U^j_*)\le C 4^{-(s-j)}\delta(V)$. More precisely, let
   $$
            H_z=\int_{d(z,u)\le B}\mathcal E(du),\qquad
            \Gamma=\{z:H_z>\varepsilon\}.
   $$
   For fixed $B,\varepsilon>0$ specified below, **any** history with this prescribed regular output satisfies
   $$
                       \mathcal E\ge A_s(V)+c|\Gamma| .               \tag{2}
   $$

Here $\mathcal E$ without an argument denotes total mass. The bound with $\lambda=0$ is global stability of the classical optimization problem with common leading coefficient. The corresponding statement for minus the logarithm of the quantum integral, with the running reference coefficients, is a separate problem.

The main new point is a way to obtain the necessary local small-energy criterion from the regular action itself. In particular there is no need for a separate sharp nonlinear gradient saving for the 79 paths. We use weights supported **inside** a target ball in §3 and weights supported **outside** the marked balls in §4.

## 2. One group with arbitrary real input

Use groups of $a$ steps, $L=2^a$, preceded on the fine end by at most one shorter group as in [the stationary induction](WILSON_ISOTROPIC_SADDLES.md#4-keeping-the-same-radii-through-the-iteration). The constants for this fixed finite list of lengths are uniform in the incoming depth $i$. Write $i'$ for the next boundary, $U$ for the incoming field, $V$ for the outgoing field of this group, $W$ for all integrated fields including $U$, and $\pi$ for floor projection to output sites. For a pin of mean $M$, $t=|M|$, use the four-vector
$$
      f=\sqrt{m(t)}(B-U^{\rm next}),\qquad
      B=M/t,\qquad m(t)=12t/\sqrt{c+(1-c)t^2},\quad c=1/401.
$$
Take $f=0$ at $t=0$. The price is $|f|^2/2$. When needed close the error at its starting point by right multiplication by the inverse output link. Always use one fixed convention in a difference. Everything below works with the displayed open errors.

We spell out the dependencies on the pin law in adapting the [one-group comparison](WILSON_SYM27_CLASSICAL_LOCAL.md#3-the-comparison-for-one-group). Clip each insertion of the signed correction $R_i$ by a smooth factor equal to one up to face chord $r/4$, zero above $r/2$, between zero and one elsewhere. Use the analytic reference $S_i^+$ unchanged. The resulting extended action has a decomposition into prices satisfying
$$
     A_i^{\rm ext}=\sum_x a_i(x;U),\qquad
     c_0e_x(U)\le a_i(x;U)\le C K_\sigma e(U)(x),
     \quad K_\sigma g(x)=\sum_y e^{-\sigma d(x,y)}g(y).               \tag{3}
$$
At level zero take the exact Wilson prices. For (3) put the nonnegative reference squares at their bases, retaining the Wilson component. For a clipped word of degree $k\ge3$ and coefficient $d_w$, put a counter $|d_w|(r/2)^{k-2}|1-U_p|^2/2$ for each of its first two insertions at the word base and subtract each at the base of that face. The two counters dominate its absolute value. The subtraction per plaquette is $O(M_* r)|1-U_p|^2$ by the word norm. Use $r$ sufficiently small. Both the signed terms and the counters have summed second derivatives $O(M_*r)$ with a spare exponential from the marked positions, by [the derivative bound](WILSON_SYM27_CLASSICAL.md#22-link-derivatives). All exponent reductions below are fixed for this comparison and do not recur in the construction of the input actions.

Assign $P_x=\sum_{\pi y=x}a_i(y;U)+\tfrac12\sum_{\pi h=x}|f_h|^2$ and $E_x=\sum_{\pi y=x}e_y(U)+\sum_{\pi h=x}|f_h|^2$ with all the group's pin links $h$. Thus $P_x\ge c_1 E_x$ and both are bounded at this fixed group length. For weights $0\le\theta\le1$ put
$$
       \omega_\sigma(\theta)(x)=\sum_y e^{-\sigma d(x,y)}
                                                |\theta(y)-\theta(x)|.
$$
For a small fixed $\delta_1$ let $D$ be the output sites supporting any face chord larger than $\delta_1$. We use
$$
 \boxed{\displaystyle
    \sum_x\theta(x)a_{i'}(x;V)
       \le \sum_x\theta(x)P_x
       +C\sum_x\omega_\sigma(\theta)(x)E_x
       +C\sum_x\theta(x)K_\sigma\mathbf1_D(x).}                       \tag{4}
$$
With constant weight one and $D$ empty, the right side exceeds the left by at least $c_2$ times the sum of squared free-link displacements from the group stationary solution in the tree coordinates. By homogeneity the weight bound one can be replaced by any finite upper bound.

### 2.1 Recovery with a radial pin

Denote by $N$ a fixed multiple of a finite neighborhood sum, enlarging the radius and constant a finite number of times. For a double path $S$ straight between roots, the difference of $M$ from $S$ is bounded by a finite local sum of face chords. This follows by comparing every detour by elementary swaps. Consequently on the stencil either $t\ge1/2$ and $|S-U^{\rm next}|$ is bounded by $C$ times the sum of those chords and $|f|$, or that sum of face chords already exceeds a fixed constant. In the latter case bound every chord by two. Comparing a next-level face with its four straight doubles and filling the resulting square by four finer faces gives the upward face bound. Closing each link by its two cell trees, with a reverse straight double for a crossing link, then gives the downward link bound. Iterating over this one fixed group yields
$$
       e_x(V)\le C NE(x),\qquad
       |W_h-\bar W_h(V)|^2\le C NE(\pi h).                            \tag{5}
$$
Here $\bar W$ is the iterated cell pullback. Conversely each fine face and pin error is bounded by a local sum of deviations from the pullback and output chords. Indeed near the pullback with small local output chords all polar means are near one and the errors are smooth, and outside this regime the bound follows by boundedness.

For two histories with the same output, one serving as a center with all nearby face and pin errors $O_L(r)$, write $a_l,d_l$ for the link and face chords between them at level $l$, $u$ for the array of changes in the original input face errors and the pin errors. On such a stencil one has
$$
 d_i\le Nu,\qquad d_{l+1}\le CN(u+d_l+r a_l),\qquad
 a_l\le CN(u+d_l+a_{l+1}+r a_l).                                     \tag{6}
$$
To see the only delicate point, compare $M S^{-1}$ at the two histories. Its change is $O(N(d_l+r a_l))$, by expressing each closed detour as a bounded product of transported faces. A change of a conjugating path costs its variation times the **center** face error. Thus the change of $t$ has this bound as well. If the competing $t<1/2$, the center has $t>3/4$ so $N(d_l+r a_l)$ already pays for any bounded difference. Otherwise the change in $B S^{-1}$ obeys the same bound, and changing $f$ back to the unweighted pin error costs at most $C(u+ r N(d_l+r a_l))$ since the center mismatch is $O_L(r)$. The change of $B$ itself is bounded by $C N a_l$ by smoothness relative to the regular center and boundedness outside a fixed neighborhood. In the product around a face replace each output link by $B$ and then by $S$. In the difference of the two products, telescope each error first, so a change of any other factor is multiplied by a center error or absorbed in the change of the marked error. For the factors at level $l+1$ use $a_{l+1}\le C N(a_l+u)$ from the pin comparison. The straight products and the tree loops give (6) as in [the two-history proof](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack). This also justifies the differentiated recovery used in the stationary construction. First propagate $d_l$ upwards and then $a_l$ downwards from $a_{i'}=0$.


### 2.2 Centering and reassigning the prices

For clarity here are the other steps in (4). Use the group stationary word shifts with **output** insertions clipped, exponentiating on the pullback, to define a center $\widehat W$. The shifts start in degree one. Keeping one factor gives their squared bound $C K_\sigma e(V)$. With $W_h=\exp X_h\,\widehat W_h$, $|X_h|\le\pi$, equations (3), (5) and the converse there give
$$
        |X_h|^2\le C K_\sigma E(\pi h),\qquad
        P_x(\widehat W,V)\le C K_\sigma E(x).                         \tag{7}
$$
The clipping agrees with the true solutions in regular neighborhoods up to exponentially small tails. More precisely for a base far from $D$, lift to the cover and fold each coordinate back and forth in a cube of regular faces. This gives a periodic regular completion agreeing in the cube. Face orientations and bases change under folding only by a reversal and a bounded shift. Series or marked series reaching outside cost an exponentially small tail in the distance, by the spare path lengths. Compositions obey the same comparison by taking the middle half of the cube first. In particular the total gradient at a free link away from $D$ is bounded by $C K_\sigma\mathbf1_D(\pi h)$ since it vanishes for the completion. Take $\delta_1$ small enough for every such regular completion, including agreement of all relevant cutoffs on its actual stationary fields.

Set the weight to zero on a fixed collar of $D$ for now. Removing such weights on the center side and changing the oscillation term costs at most the last error of (4) since the prices and $E$ are bounded. On active stencils all center errors are $O_L(r)$. Center the costs individually by subtracting their constant and linear terms at $\widehat W$. For the elementary positive local squares the lower bound is a fixed positive multiple of $|u|^2$ minus $C_L r N|X|^2$. Indeed the exact second term in centering $|f|^2/2$ is the center error paired with $f(X)-f(0)-Df(0)X$. Use a bounded Taylor remainder near zero and boundedness of $f$ elsewhere, even at $M=0$. The same reasoning gives $|u|^2\le C N|X|^2$ there. By (6), the sum with weights dominates
$$
        c\sum_h\theta(\pi h)|X_h|^2-C\sum_x\omega_\sigma(\theta)(x)E_x .
$$
Here replacing a weight at a cost by the weight at a nearby link costs the displayed oscillation error by (7). The nonlocal reference squares at the center have vector size $\le C_L r+C K_\sigma\mathbf1_D(x)$ by the path tail. Their centered negative parts are bounded by this factor times $C\sum_h e^{-\sigma d(x,\pi h)}|X_h|^2$, by twice marking a path. Absorb the $r$ term after moving the weight, and use bounded $X$ in the defect term. The signed terms and counters cost $O(M_*r)$ times the same weighted square and oscillation estimate. Take $r$ small as in the induction, prior to fixing $\delta_1$.

Restore the linear terms by moving each weight to its differentiated link. For a nonsingular price based at $x$ the coefficient of $X_h$ is bounded by $C e^{-\sigma d(x,\pi h)}(K_\sigma E(x))^{1/2}$ by (7) and by retaining a face in a differentiated signed term. Combined with (7) and $2ab\le a^2+b^2$ the cost of moving is again bounded by the oscillation error. These estimates use $K_{2\sigma}\omega_{2\sigma}\le C\omega_\sigma$ by the triangle inequalities, decreasing the exponent a fixed number of times. Links with positive weight have a full nonsingular pin stencil at the center. Their remaining gradient is bounded by the completion estimate. This proves (4) with $P_x(\widehat W,V)$ on the left, retaining a positive displacement term. For weights near $D$ one can drop that term there.

Finally the local prices of the stationary value differ from those just used by reassignments. We specify why [the local transfer proof](WILSON_SYM27_CLASSICAL_LOCAL.md#33-relating-the-two-assignments-of-the-stationary-value) applies. On a regular completion, a reassignment from $x$ to $y$ costs the weight difference times a quantity bounded in absolute sum by $C e^{-\sigma d(x,y)} K_\sigma e(V)(x)$.

* For the reference group, each local price at its saddle is a product of two errors of positive degree. This includes the radial error since the square-root factor is analytic at $t=1$. Path swaps and series substitutions preserve an anchor. Rotating to a marked face, transposing a quadratic kernel and transferring the first exterior differential across the scalar product move it by at most the charged lengths and a fixed constant. Keep the transfers before combining equal offsets in the ordinary kernel division. Reserve a fraction of the exponent for the distance moved and keep two insertions for the stated bound.
* In the symmetry average, apply the transformation to the reference stationary history. Returning to the trees preserves each gauge invariant price. The transformed history agrees with the transformed problem's regular solution by local uniqueness. The reference squares are a permuted family and the radial pin depends only on the length and inner product, unchanged also on reversing a link. Projecting a transformed base or transforming its projection differs by a bounded distance. This realizes the required average locally.
* For the change due to $tR_i$, differentiate each price at its moving stationary point. The explicit derivative has the projected base in the substitution estimate. Transfer the implicit term $\partial_h P_{x,t}\cdot\dot X_{t,h}$ to $\pi h$, where its sum vanishes. The gradient starts in degree one and $\dot X_t$ in degree two by differentiating the contracting iteration. The marked estimate leading to (7) of the stationary proof leaves an unused half-length exponent for the distance, and the $t$ integral preserves the bounds. Include also the counter transfers of (3).

This accounts for all changes of anchor. Extend these transfers by clipping at a radius agreeing on regular completions. The equality at a base now has residual at most $C K_\sigma\mathbf1_D$ by the same cube comparison, including exponential tails for transfers from far away. The transferred terms cost the oscillation error of (4) by (5). This proves (4). For $D$ empty and constant weight one there is no residual, no oscillation error and no collar exclusion, proving the asserted strict comparison.

## 3. Small original cost in a ball controls the target face

We prove the following assertion for arbitrary histories and every prefix ending at a group boundary, in that boundary's units:
$$
        H_z\le\varepsilon\quad\Longrightarrow\quad
                 \text{all face chords based at }z\text{ are }\le\delta_2.       \tag{8}
$$
Choose $\delta_2>0$ sufficiently smaller than $\delta_1$ so that in a single group, input chords below $\delta_2$ and all its pin errors below a sufficiently small fixed threshold imply output chords $\le\delta_1$ on the corresponding interior. This is the first part of (5). We choose $B,\varepsilon$ independently of the depth.

Induct on the number $n$ of groups in the prefix. The bare level follows from its Wilson cost. Renumber the boundaries from the output towards the input by $m=0,\ldots,n$. Write $s_m$ for the ratio of the output spacing to that of boundary $m$, so $s_0=1$ and $2^m\le s_m\le L^m$. A site $x$ at boundary $m$ has location $x/s_m$. Assume $H_z\le\varepsilon$. At all $m\ge1$ the induction hypothesis applies at **every** site within output distance $B/2$ of $z$. Its own ball projects to radius $B/s_m\le B/2$ and all its original costs are among those in $H_z$. Thus these sites satisfy the $\delta_2$ bound. At $m=0$ we know so far only the $\delta_1$ bound within $B/3$, by (5), taking $B$ large compared with the fixed group stencils and $\sqrt{2\varepsilon}$ below the pin threshold. In particular each $D_m$ used in (4) is outside $B/3$ in output units. The next argument improves the center to $\delta_2$ without losing a constant at each step.

Let $d_m(x)=d(x/s_m,z)$. Choose $A$ large, $A_m=A(m+1)$, and
$$
    b_0=A,\qquad b_{m+1}=b_m+(A_m+4)/s_m,\qquad
    \theta_m(x)=1-\exp(-(b_m-d_m(x))_+/A),\quad \zeta_m=1-\theta_m.    \tag{9}
$$
The $b_m$ are at most $5A+8$. Fix $B$ a sufficiently large linear function of $A$ plus the earlier fixed stencil margin, so $b_m<B/6$ for all $m$. A finer site $y$ projecting to $x$ changes its final position by at most $4/s_m$. Consequently
$$
       b_{m+1}-d_{m+1}(y)\ge b_m-d_m(x)+A_m/s_m .
$$
As in [the oscillation argument](WILSON_SYM27_CLASSICAL_LOCAL.md#5-spatial-weights-at-different-scales), for $\sigma$ as in (4) and $A>2/\sigma$,
$$
 \begin{aligned}
 \omega_\sigma(\theta_m)(x)&\le C_\sigma\zeta_m(x)/(A s_m),\\
 \theta_{m+1}(y)-\theta_m(x)&\ge\zeta_m(x) A_m/(4A s_m)
           &&\text{if }d_m(x)\le b_m+A_m/(2s_m).                     \tag{10}
 \end{aligned}
$$
The first estimate follows by bounding differences over distance $u$ by $\zeta_m(x)u e^{u/(A s_m)}/(A s_m)$. The second uses $A_m/(A s_m)\le1$ and $1-e^{-t}\ge t/2$ on $[0,1]$. Give the input prices and pins in (4) the finer weights at their actual bases, represented on that finer boundary grid. Since $P_x\ge c_1 E_x$, for a large enough $A$ the gain in (10) absorbs the oscillation error on the indicated sites.

Elsewhere $\theta_m(x)=0$ and the support is at least $A_m/2$ away in boundary units. Sum the oscillation error over these $x$ **first** at each site of the support, using bounded $E_x$. This costs at most $C(1+B)^4 s_m^4 e^{-c A_m}$, since the number of support sites is bounded by $C(1+B)^4 s_m^4$. At a support site the sum over $D_m$ costs at most $C e^{-c B s_m}$ by separation. Both estimates apply on periodic boxes of any size by counting shortest representatives.

Now telescope (4) over the prefix. The input prices of each group are the next finer output prices with exactly matching weights. All original prices with positive finer weight are counted in $H_z$. This gives
$$
  c_0(1-e^{-1}) e_z(V)
     \le \varepsilon+C(1+B)^4\sum_{m\ge0}L^{4m}
                 (e^{-c A(m+1)}+e^{-c B 2^m}).                       \tag{11}
$$
Choose $A$ large enough to put the sum including its prefactor below $c_0(1-e^{-1})\delta_2^2/2$. The exponential dominates the polynomial dependence on $B$. Then take $\varepsilon$ small enough to complete (8) including the bare case. There is no dependence of these choices on the number of groups. The same argument works for each initial residue, hence for every depth.


## 4. Exterior comparison at every depth

Keep $B,\varepsilon$ fixed. Return to the whole history and define $\Gamma$ as in §1. At every boundary, every point of $D_m$ lies within output distance four of $\Gamma$. Indeed use (8) at a nearest output site for $m=0$. For $m\ge1$ the ball of radius $B/s_m$ at the point lies in that nearest site's ball of radius $B$, since $B$ is large. Also the union of the marked balls carries original cost
$$
             \mathcal E_{\rm near}\ge c_*|\Gamma|,\qquad
                             c_*=\varepsilon/C_B,                    \tag{12}
$$
since any price is counted at most $C_B$ times. For $w(u)=e^{-\lambda d(z,u)}$ one likewise has
$$
          \sum_{\gamma\in\Gamma} w(\gamma)
             \le e^{\lambda B} c_*^{-1}
                  \int_{\rm near} w(u)\,\mathcal E(du).               \tag{13}
$$

First suppose $\Gamma$ is nonempty. Write $d'_m(x)=d(x/s_m,\Gamma)$, choose a new parameter $A'$ large after (12), and put
$$
 \begin{aligned}
   A'_m&=A'(m+1),\qquad R_n=B+A'+10,\qquad
           R_m=R_{m+1}+(A'_m+4)/s_m,\\
   \chi_m(x)&=1-\exp(-(d'_m(x)-R_m)_+/A'),\\
   W_m(x)&=w(x/s_m)\exp\left(D\lambda\sum_{h<m}1/s_h\right),\qquad
                   \theta_m(x)=W_m(x)\chi_m(x).                      \tag{14}
 \end{aligned}
$$
Here $D>4$ is a fixed large number independent of $A'$, and $\lambda_*$ is chosen small after $D$. If $\Gamma$ is empty use $\chi_m=1$ everywhere and no marked balls. In particular $W_m\le e^{2D\lambda}w$ at the same position and for each finer $y$ projecting to $x$,
$$
                      W_{m+1}(y)\ge W_m(x)e^{(D-4)\lambda/s_m}.
$$
Take $\lambda_*$ sufficiently smaller than all fixed exponential decay rates and $1/D$. For cells with $d'_m(x)\ge R_m-A'_m/(2s_m)$, the argument of (10), with $d'_m-R_m$ increasing under refinement, gives
$$
 \begin{aligned}
 \omega_\sigma(\theta_m)(x)
    &\le C_\sigma W_m(x)
        \left(\frac{1-\chi_m(x)}{A's_m}+
                    \frac{\lambda\chi_m(x)}{s_m}\right),\\
 \theta_{m+1}(y)-\theta_m(x)
    &\ge W_m(x)
        \left(\frac{(1-\chi_m(x))A'_m}{4 A' s_m}+
                    \frac{(D-4)\lambda\chi_m(x)}{s_m}\right).         \tag{15}
 \end{aligned}
$$
For the upper bound split the product difference as $W_m(y')(\chi_m(y')-\chi_m(x))+\chi_m(x)(W_m(y')-W_m(x))$ on the same grid, using $W_m(y')/W_m(x)\le e^{\lambda d(x,y')/s_m}$. This upper bound holds on all cells. With $D$ and $A'$ large enough the gain in (15) again absorbs the oscillation cost by $P_x\ge c_1 E_x$. When $\Gamma$ is empty only the second term in each line is needed.

On the remaining cells the distance to the support of $\chi_m$ is at least $A'_m/2$ in boundary units. Here the oscillation is bounded by $C W_m(x)e^{-c A'_m}$. Their weighted count is bounded by $C(R_0+1)^4 s_m^4 e^{\lambda R_0}\sum_\Gamma w(\gamma)$ using the union of balls about $\Gamma$. For the defect term sum over positive-weight cells first at each point of $D_m$. The separation is at least $(R_n-4)s_m$. The possible exponential increase in the weight over this distance is absorbed by the kernel, since $\lambda_*$ is small. The points of $D_m$ have weighted count at most $C s_m^4 e^{4\lambda}\sum_\Gamma w(\gamma)$. Altogether the unpaid error is at most
$$
  C\left((R_0+1)^4 e^{\lambda R_0}
          \sum_{m\ge0} L^{4m}e^{-c A'(m+1)}
          +\sum_{m\ge0}L^{4m}e^{-c A'2^m}\right)\sum_\Gamma w(\gamma).  \tag{16}
$$
The constants $C,c$ here can be taken independent of large $A'$ and small $\lambda$. First choose $A'$ so this coefficient at $\lambda=0$ is $\le c_*/4$, using $R_0\le B+C(A'+1)$. Reduce $\lambda_*$ further if necessary so it is bounded uniformly by $c_*/2$ throughout. The constants in §3 are already fixed at this point.

Telescoping (4) gives
$$
      \sum_x w(x)\chi_0(x)a_s(x;V)
       \le e^{2D\lambda}\int_{\rm outside} w(u)\,\mathcal E(du)
                     +\operatorname{error}\text{ from (16)}.          \tag{17}
$$
Indeed all original prices in the near union have zero assigned weight in their own groups. For the omitted part at the output use
$$
          \sum_x w(x)(1-\chi_0(x))
                       \le C(B,A')\sum_{\gamma\in\Gamma}w(\gamma)     \tag{18}
$$
by bounding the deficit by the sum of its single-site profiles, each one up to distance $R_0$ and then exponentially decreasing at rate $1/A'$. Require also $\lambda_*\le1/(2A')$. For an arbitrary output $a_s$ is uniformly bounded by (3). Equations (13), (17), (18) and the lower bound in (3) prove (1), including the empty case.

For a regular output $\delta(V)\le\delta_*$ use $\lambda=0$. The error in (17) is at most $c_*|\Gamma|/4$, while (12) pays $c_*|\Gamma|$ or more. The omitted part now costs at most $C(B,A')\delta_*^2|\Gamma|$ by (3) and (18). Choose $\delta_*$ last so this is at most $c_*|\Gamma|/4$, the final prices agree in sum with $A_s$ and the stationary theorem holds. This proves (2) with $c=c_*/2$. At zero depth (1) is immediate and small enough $\delta_*$ rules out any mark.

The stationary history attains $A_s$, so by (2) it has empty $\Gamma$. Any other minimizing history must have empty $\Gamma$ as well. With (8) all its group boundaries are regular, and the strict comparison for (4) at constant weight one forces agreement successively in every group, starting at the output. This proves global uniqueness in the tree slice. Taking prefixes ending at intermediate levels now shows that the same minimizing history is consistent with solving at any regular intermediate output, by uniqueness whenever the bound of §1 there applies.

## 5. Scope of the stability statement

The proof gives existential constants. It does not establish a numerical lower bound such as $0.043242$ for the iterated comparison. If all original coefficients lie between fixed positive multiples of a common value, the estimate for weighted original prices in (1) rescales immediately by the smallest multiplier. This observation does not identify the minimizing fields for unequal coefficients. More importantly, (2) counts **unsubtracted original action**. A fixed final ball can contain exponentially many fine variables as a function of the depth. A probabilistic bound after integrating them must also handle the entropy and the normalization of the pins. Applying (2) directly as a small probability for a nonempty $\Gamma$ would be unjustified.

