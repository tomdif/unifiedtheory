# A resolvent estimate for the SU(2) Kogut–Susskind Hamiltonian

24 December 2026 AST · Proof for review · [Spin gradient](WILSON_SPIN_GRADIENT.md) · [Gemini C28](mass_gap_swarm_20261221/route_c_crossover/WAVE28_OUTSIDE_THE_BOX_ACTION_CONE_FISHER_CLEARING_AND_SPIN_GRADIENT.md) · [Gemini C31](mass_gap_swarm_20261221/route_c_crossover/WAVE31_3D_ONEILL_GREENSITE_PARENT_AND_HILBERT_KS.md) · [Rational replay](scripts/wilson_spin_resolvent.py) · [Bounds](data/wilson_spin_resolvent.json)

## 1. Physical Hamiltonian

Use a finite periodic spatial cube of side $L_{\rm box}\ge6$, probability Haar on the $M=3L_{\rm box}^3$ links, the unit round metric on $SU(2)=S^3$ and the full gauge-invariant Hilbert space. Take
$$
   H=H_0-dV,\qquad H_0=-\tfrac12\sum_e\Delta_e,\qquad
   V=\sum_p X_p,\qquad X_p=\tfrac12\operatorname{Tr}U_{\partial p}.
$$
There is one term per elementary square. For real $d$ the ground energy is simple and the spectral gap is bounded below as follows. The bounds hold on the whole indicated disks for complex $d$ in the sense of a simple analytic eigenvalue $E_*$ with all other eigenvalues to its right by at least the indicated amount in real part.

| Disk radius $d_0$ | Gap at least | $n$ for source | Size cutoff | $n$ for nonlinear terms | Total comparison mass |
|---:|---:|---:|---:|---:|---:|
| 0.4040 | 1.872224 | 6 | 96 | 4 | 0.202 |
| 0.4183 | 1.239873 | 7 | 96 | 4 | 0.286 |
| 0.4250 | 0.806639 | 8 | 96 | 5 | 0.355 |
| 0.4300 | 0.242553 | 9 | 128 | 5 | 0.455 |
| **0.4305** | **0.161182** | 10 | 152 | 6 | 0.470 |

These estimates concern continuous time on a **fixed spatial lattice**. The potential has no extra $d^2|\nabla V|^2/72$ term. That term occurs in the [parent Hamiltonian](WILSON_PARENT_GAP.md). Passing to the four-dimensional continuum still requires estimates along a shrinking spatial mesh and a construction of the limiting quantum theory.

There are three useful changes in the calculation. We add the signed derivative multipliers at different shared links before taking their absolute value. We keep track of short paths left by previous attachments when bounding the inverse of a linearized operator. Finally, a scalar comparison by upper tails lets the inverse save something even on the nonlinear remainder. A finite computation gives a bound on **all** spin labels and all orders. In particular the cutoff in the replay puts the unresolved mass at infinity.

## 2. Spin networks and the linear inverse

We use the algebra of [the spin-gradient proof §§2–3](WILSON_SPIN_GRADIENT.md#2-a-norm-on-spin-networks). Here are the conventions and estimates needed. Label each link by $n\ge0$ for spin $n/2$ and use the unscaled representation matrix. At each vertex take a unit invariant tensor on its incident legs. The contraction of these tensors with the matrices is a simple network. In a fixed labeling, use the projective norm over vertex tensors, denoted by $A$. Thus one may always estimate a decomposition by summing absolute scalar coefficients of simple networks. Let
$$
 C_n=n(n+2),\quad w_n=\frac{2 C_n}{n+1},\quad
 C=\sum_e C_{n_e},\quad W=\sum_e w_{n_e},\qquad
 \|f\|=\frac{1}{6M}\sum_{\mathbf n\ne0}W(\mathbf n)\|f_{\mathbf n}\|_A .
$$
Remove constants with the Haar projection $Q$ onto mean zero and work in its range. The logarithm of the desired leading vector satisfies
$$
 f=f_1+B(f,f),\qquad f_1=dV/6,\qquad
 B(f,g)=\tfrac12 H_0^{-1}Q\sum_e\nabla_e f\cdot\nabla_e g.          \tag{1}
$$
Use bilinear gradients. The scalar coefficient of the output of a product in channel $\ell$ on a common link with labels $i,u$ has derivative multiplier
$$
 t_{iu,\ell}=(C_i+C_u-C_\ell)/2,\qquad
     \ell=|i-u|,|i-u|+2,\ldots,i+u.
$$
For a whole product the multiplier is the **sum** of these numbers divided by the output $C$, discarding the constant. The output norm includes $W$, so the final factor is $W/C$.

Average each network over all translations and signed coordinate permutations of the cube. We call such an average an atom and use its undiscounted weight $W/(6M)$ times the absolute coefficient. All estimates also apply to lists of atoms with repetitions. When multiplying two such averages, the unnormalized weights of the possible derivative marks $e$ on a common link are
$$
                 a_{iu}=w_i w_u/6 .
$$
Indeed on each side the expected $w$ at a given link is $W/M$. Summing over the link and dividing by $6M$ gives precisely the product of the two atom weights. Equivalently sample a link in each network in proportion to $w$, then place the sampled links together by a uniform relative symmetry. The stabilizer acts transitively on the eight choices of one endpoint and a perpendicular direction from that endpoint. The relative configuration after this sampling is biased by the sum of its mark weights. To use an estimate for several marks jointly, sum their costs at fixed relative placement before averaging. The outputs can again be averaged over all cube symmetries.

At a vertex the probabilities of output label tuples are the squared norms of the projections of the two input tensors onto their Clebsch–Gordan components. Write them as $P_v$. The cost at a given output labeling before derivatives is at most $\prod_v\sqrt{P_v}$. On one leg the marginal is $p_\ell=(\ell+1)/((i+1)(u+1))$ by Schur's lemma. If some edge labels are fixed, summing over all others costs at most the product of square roots of the corresponding vertex marginals. This follows by Cauchy–Schwarz in one output edge at a time, as that variable occurs in just two vertex factors. In particular fixing one label costs at most $p_\ell$. We use
$$
 \sum p_\ell t_\ell=0,\qquad \sum p_\ell t_\ell^2=C_i C_u/3,\qquad
 \sum p_\ell |t_\ell|\le a_{iu}.                                   \tag{2}
$$
The first two identities follow by normalized trace of the Casimir cross term and its square. The last follows by the fundamental calculation below for one input 1 and by Cauchy–Schwarz and $w_i^2/C_i\ge32/9$ for both inputs at least 2. Thus $\|B(f,g)\|\le\|f\|\|g\|$ for a symmetric first input. The same bound holds on the sums of the atom weights. For either input 1 the absolute costs of the two channels are each $a_{iu}/2$. With one input 2 and the other $i\ge2$ the top channel and the sum of the others each cost $a_{i2}\cdot 3(i+3)/(8(i+2))\le15a_{i2}/32$, by substitution. In general half the absolute sum comes from negative multipliers and these have $\ell\ge2$.

Fix the disk radius $d_0$ and put
$$
 x=2d_0/3,\qquad a=161/208,\qquad y=ax^2,\qquad \alpha=1-2(x+y)>0.
$$
Then $\|f_1\|\le x$ and $f_2=B(f_1,f_1)$ has weight at most $y$ by [the second-order calculation](WILSON_SPIN_GRADIENT.md#4-the-first-two-orders-and-a-three-link-saving). We will use its individual summands. Put $g=f_1+f_2$,
$$
 T=2B(g,\cdot),\quad Z=\alpha(I-T)^{-1},\quad
 R=2B(f_1,f_2)+B(f_2,f_2),\qquad f=g+\alpha u .
$$
Since $\|T\|\le1-\alpha$, the normalized inverse $Z$ has norm at most one. Equation (1) becomes
$$
         u= ZR/\alpha^2 + ZB(u,u).                                 \tag{3}
$$
Every use of $Z$ on atoms may be expanded by its absolutely convergent Neumann series, retaining each output network separately. We will bound the sum of weights in this **same expansion** in several ways. Only the source $R$ needs cancellations between different histories.

## 3. The cost of a repeated contact

Record three integers for a network,
$$
 P=\sum_e n_e,\qquad K=\sum_{n_e>0}(n_e-1),\qquad t=\text{number of designated paths}.
$$
Hereafter the letter $t$ without spin indices is a path count. A designated path consists of three consecutive edges of an elementary square with equal nonzero label. At each of its two internal vertices the network tensor factors as a normalized bivalent invariant joining the path legs times another tensor. The paths must be edge disjoint. They may share a vertex. Any subset can be used. A simple bivalent vertex is enough, and allowing extra tensor factors lets the designation survive later vertex contacts.

All generated networks have even $P$ by the fusion rule. The support has $P-K\ge4$ edges for a nonconstant gauge invariant, since it has no leaves, and $3t\le P-K$. The elementary bounds
$$
 W\le3P-2K/3,\qquad C-W\ge8K/3,\qquad
 W/C\le R_0(P,K):=\frac{9P-2K}{9P+6K}                              \tag{4}
$$
follow per link from $3n-w_n=n(n-1)/(n+1)$ and $C_n-w_n=C_n(n-1)/(n+1)$. The fraction of marked weight on designated paths is at least $27t/(9P-2K)$. The fraction on labels at least 2 is at most $\min(1,16K/(9P-2K))$ since the latter weight is at most $16K/3$ and there are at least $P-2K$ fundamental links when this is positive.

We call the first atom old. The incoming atom is one of the following four rows, with parameters $(q,h)$ playing the roles of $(P,K)$ on that side. The last column is the fraction $b$ of its marked weight on label 1.

| Incoming summand | Weight | $(q,h)$ | $b$ |
|---|---:|---:|---:|
| $f_1$ | $x$ | $(4,0)$ | 1 |
| $f_2$ on two different squares, shared label 0 | $3x^2/8$ | $(6,0)$ | 1 |
| Same pair, shared label 2 | $35x^2/104$ | $(8,1)$ | $27/35$ |
| $f_2$ on one square, label 2 throughout | $x^2/16$ | $(8,4)$ | 0 |

The two outside three-edge paths of each distinct pair have the factorization just described. For a shared link of a single square we may use the other three edges as a path. In a contact with just one common edge the untouched paths stay designated, since the only nontrivial recoupling takes place on that edge. In particular, if the old mark belongs to a path, we may keep at least $t-1$ old paths, otherwise $t$. On the incoming side at least one new path survives, and for a mark on the central 2 of the third row both survive.

### Two derivative marks

For two distinct common links with input pairs $(i,u),(j,v)$ the cost of the **sum** of their two multipliers, before $W/C$, is at most
$$
                 \sqrt{(C_i C_u+C_j C_v)/3}.                       \tag{5}
$$
For disjoint endpoints the joint price of two outputs is bounded by $p_\ell p'_r$. At a shared endpoint it is at most $\sqrt{P_z(\ell,r)p_\ell p'_r}$. In either case Cauchy–Schwarz bounds the sum by the root mean square under the independent marginals. The mixed term vanishes by (2). This is a bound on absolute coefficients after adding the signed contributions. No independence at a common vertex is needed.

Define $\rho_K$ as an upper bound for the maximum of (5) divided by $a_{iu}+a_{jv}$, capped at 1, over $i,j\ge1$, $i+j\le K+2$, $u,v\in\{1,2\}$. Capping uses the triangle inequality. The verifier takes an outward square root and checks $\rho_K\ge 0.791$. For any subset of at least two common marks, write their sum as the sum over all pairs divided by the subset size minus one. Thus $\rho_K$ works for the whole subset.

### Aligned paths

With an incoming fundamental square, call an old designated mark aligned if the square is the one completing its path. With an incoming distinct pair and incoming mark on a fundamental link, call it aligned if a corner of the designated old path at that mark coincides with a corner of the incoming outside path there. We make no alignment claims for incoming marks on label 2.

On a common corner of two factorized paths the two output labels must be equal. With $\ell$ fixed its cost is at most $p_\ell^{3/2}$, one square root from the shared internal vertex and two from the ends. For a whole shared three-edge path it is at most $p_\ell^2$. This uses the marginal argument after (1), including when there are other contacts. A mark with two aligned corners has a whole shared path. The same holds at every aligned mark for the incoming fundamental square.

For a single **unaligned** mark left after removing aligned marks from a multiple contact the relative cost is at most $\sqrt{5/8}<0.791$. Indeed there is an aligned corner on two other edges with equal output label $\ell$. If the remaining mark touches an outer endpoint of that corner, fix its output $r$ also. The product of marginal square roots is at most $p_\ell\sqrt{P_z(\ell,r)p'_r}$. Sum in $\ell$ by Cauchy–Schwarz to get $\sqrt{\sum p_\ell^2}\,p'_r$. The remaining mark cannot join both outer endpoints by absence of triangles. If it touches neither, the bound is $(\sum p_\ell^{3/2})p'_r$ even if it touches the internal vertex, because the bivalent pair factors there. This is at most the same bound. One input on the corner is fundamental, so the probabilities are $m/(2m+2),(m+2)/(2m+2)$ for $m\ge1$, and their squared sum is at most $5/8$. Sum against $|t_r|$ and use (2). Both edges of every selected common corner are aligned under the definitions above. Thus (5) with the stated $\rho_K$ also covers a singleton residual group.

This argument separates the aligned marks by triangle inequality, and retains sign cancellation on the others. It does not multiply two discounts earned on the same derivative.


## 4. A recursive bound on the linear inverse

The following gives the recursions in the verifier. A function $A_n(P,K,t)$ bounds the total weight after $Z$ divided by the initial weight. Start with $A_0=1$. At depth $n$ put
$$
 D_n(p,k,r)=R_0(p,k) A_n(p,k,r),\quad
 J_n(l,j)=\max_{\substack{p\le l,\ p\ \mathrm{even}\\ k\ge j}} D_n(p,k,0).
$$
Take $D_n=0$ on impossible states $k<0$ or $p-k<\max(4,3r)$, and an empty maximum as zero. These definitions include the factor $W/C$ on the output of a derivative. We can always forget designations. The loop for $J$ stops scanning $k$ at fixed $p$ once $R_0(p,k)$ cannot improve the maximum, by (4) and $A_n\le1$.

Let $E_n(P,K,t;q,h,b)$ bound the average relative cost of one encounter with an incoming row, including $D_n$ on the output. Put $l=P+q$, $d'=K+h$ and write $J(j)=J_n(l,j)$.

**Single contact.** Let $a\in\{0,1\}$ indicate that the old mark belongs to a designated path and $z\in\{0,1\}$ indicate old label at least 2. Take $r=t-a+1$, increased by one on an incoming 2 with $h=1$. The respective upper costs are
$$
\begin{array}{c|l}
 \text{incoming, old} & \text{upper cost} \\\hline
 1,\ \text{any} & [D_n(l,d'+1,r)+D_n(l-2,d'-z,r)]/2\\
 2,\ 1 & [D_n(l,d'+1,r)+D_n(l-2,d'-1,r)]/2\\
 2,\ \ge2 & (15/32)\left[D_n(l,d'+1,r)+
    \max\{D_n(l-4,d'-2,r),D_n(l-4,d'-3,r),D_n(l-2,d'-1,r)\}\right].
\end{array}                                                         \tag{6}
$$
Indeed the top channel increases the excess by one, and at the bottom the link disappears if the labels are equal. For the last row the bottom channel loses two units of excess if both labels are 2 and three otherwise. These are just the possible values of $P,K$ and the channel weights in §2.

**Multiple contact.** For any output, $K_{\rm out}\ge K-q$ since the old label on an edge can drop by at most the incoming label. Put $J_* = J(\max(0,K-q))$. For the unaligned marks as a group we can charge each its ordinary mark weight times
$$
            U=\min\{\rho_K J_*,(J(0)+J(1))/2\}.                      \tag{7}
$$
The second estimate follows directly from (2) on each mark since negative multipliers have nonfundamental output. It applies irrespective of how many other marks are present.

For each aligned mark with a whole three-edge path or with one common corner, respectively, the costs per ordinary mark weight are at most
$$
\begin{aligned}
 D_3 &= \min\{J_*/2,\ \max((J(0)+3J(3))/8,\ (J(0)+2J(6))/6,\ J(3)/2)\},\\
 D_2 &= (354/1000)\min(2J_*,J(0)+J(2)).
\end{aligned}                                                       \tag{8}
$$
For $D_3$ the two channels have costs $p_-/2,p_+/2$ by §3. With old label 1 the top channel forces at least three units of excess. With old label 2 it forces six, and with old label at least 3 both channels force at least three. For $D_2$ the costs are $\sqrt{p_-}/2,\sqrt{p_+}/2$ with sum at most $1/\sqrt2$. At least half the sum is on the top channel, which forces two units of excess. We check $D_2,D_3\le U$ at every evaluation.

**Averaging.** For each indicated pair $(a,z)$ and incoming label take the maximum $v$ of (6) and (7), then apply these deductions on the incoming fundamental part only when $a=1$.

* For $q=4$ deduct $(v-D_3)/4$. One of the four squares gives the designated path.
* For a distinct pair deduct $(2/9)\min(v-D_2,(v-D_3)/2)$. On a three-edge path a uniformly chosen mark has $4/3$ adjacent corners on average, since the three counts are $1,2,1$. Conditional on designation and a fixed high or low old class the mark is uniform within each such path because its labels are equal. The incoming fundamental mark is uniform within its outside path. The expected number of aligned corners is therefore $(4/3)^2/8=2/9$ by the stabilizer symmetry of §2. Two matches at the mark give a whole shared path. This proves the deduction per matched corner, also when a path end has just one match.

Here (7) is a group bound. Replacing its common coefficient by the larger individual maxima over single and multiple contact is legitimate on that group. On the aligned marks the deductions instead use their own estimates (8).

Average the two incoming label costs with weights $b,1-b$ to obtain $v_{az}$. If $t=0$ copy the undesignated values into the designated slots. Set
$$
 \beta=\frac{27t}{9P-2K},\qquad \xi=\min(1,16K/(9P-2K)),\qquad
 m(s,r)=\max\{r,(1-\beta)s+\beta r\}.
$$
By the marked fractions in §3 either of the following bounds the remaining average, so use their minimum for $E_n$.
$$
\begin{aligned}
 &m(v_{00},v_{10})+\xi\max(0,v_{01}-v_{00},v_{11}-v_{10}),\\
 &m(\max(v_{00},v_{01}),\max(v_{10},v_{11})).
\end{aligned}
$$
When $K=0$ use just $m(v_{00},v_{10})$. The first formula prices all marks as fundamental and covers any extra cost on the high fraction. This does not assume independence of the two indicators.

With $s_j$ the four incoming weights in the table,
$$
        A_{n+1}(P,K,t)=\alpha+2\sum_j s_j E_n(P,K,t;q_j,h_j,b_j).    \tag{9}
$$
This follows by $Z=\alpha I+ZT$. Equations (6)–(9) prove the claim about $A_n$ inductively, including for an input with more than $t$ available paths by selecting just $t$. The calculation rounds (9) up to a multiple of $10^{-11}$ and checks it stays at most one. For **two arbitrary** old atoms, with sum of sizes at most $l$, a useful consequence of (2) is
$$
       \operatorname{weight}(ZB(v,w))\le
          r_l\operatorname{weight}(v)\operatorname{weight}(w),\qquad
       r_l=\tfrac12[J_n(l,0)+J_n(l,1)].                               \tag{10}
$$
We need no information on either geometry here. Only the split of the absolute derivative weight between signs and the bound $P_{\rm out}\le l$ are used.

## 5. The source at order three

Here is a derivation of the source data, including the change to Gemini's corner estimate. In $B(f_1,f_2)$ mark the first derivative edge $e$, choose an ordered pair of adjacent squares $p_1,p_2$ through it and then a square $q$ for the outer derivative. Repetitions of a square are allowed. There are 4 same, 4 flat distinct and 8 bent distinct ordered pairs. The weights in this section sum in units of $x^3/384$. Indeed the three coefficients are $(d/6)^3$, there are $M$ possible marks and the norm divides by $6M$, while $x=4d_0/6$. These numbers are for $B(f_1,f_2)$, so (3) uses them twice.

Write $A_0,A_2$ here for the two parts of $C^{-1}Q\Gamma_e(X_{p_1},X_{p_2})$ for distinct squares, by label on $e$, where $\Gamma_e$ is the derivative product. Their projective norms are $1/6,3/26$ from the two equal costs $3$ before division by $18,26$. Each has six outer links of label 1. For a same-square pair the corresponding function is $-\chi_2/128$, with $\chi_n$ the character of dimension $n+1$ on the square.

### Repeated squares and external marks

For a repeated pair and $q$ the same square, the derivative sum before final division by $C$ is $-\chi_1/16+\chi_3/32$, by fusion with the fundamental. Since $\|\chi_n\|_A=(n+1)^2$ and $W/C=2/(n+1)$ on this square, the prices are $1/4$ and $1/4$. For the other 12 squares on its links apply the single-contact calculation.

For distinct parents, when $q=p_1$ use the cancellation from [Gemini C28 §3](mass_gap_swarm_20261221/route_c_crossover/WAVE28_OUTSIDE_THE_BOX_ACTION_CONE_FISHER_CLEARING_AND_SPIN_GRADIENT.md). For clarity, gauge the outside transport of $p_2$ to the identity, write $u$ for the shared link, $a$ for the outside transport of $p_1$, $v=a\cdot u$. Then $X_{p_1}=v,X_{p_2}=u_0$ and
$$
 A_0+A_2=a_0/24+(a_0/4-vu_0)/26 .
$$
The three outside derivatives give $3\Gamma_a$, since each multiplication or inversion in the path is isometric, and the shared one gives $\Gamma_u$. Using $\Gamma_x(\xi\cdot x,\eta\cdot x)=\xi\cdot\eta-(\xi\cdot x)(\eta\cdot x)$ gives
$$
 (3\Gamma_a+\Gamma_u)(v,A_0+A_2)
 =-\tfrac5{39}(a_0v-u_0/4)+\tfrac5{52}(2u_0v^2-u_0/3-2a_0v/3).
$$
In particular the return to $u_0$ cancels. The parenthesized functions have labels $(2,1,1),(2,3,1)$ on the three paths (first outside, shared, second outside). They are traceless harmonics in the indicated variables, with the second outside originally linear. Their squared Haar norms are $3/64,1/24$ using the second and fourth sphere moments $\delta_{ij}/4$ and $(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/24$. All vertex spaces have multiplicity one. Multiplication of the Hilbert norms by $\sqrt{432},\sqrt{864}$ and the respective absolute coefficients gives $15/26$ for each before $W/C$. Interchange the parents for the other return.

The table gives total contributions in the stated units. Each state is $(P,K,t)$. The paths used here are complete outside paths of the original or attached squares. Their internal bivalent factors survive even at a vertex shared with a new tensor if no path link is recoupled there.

| Interaction | State | Price |
|---|---|---:|
| Same, return | $(4,0,1)$ and $(12,8,1)$ | 1 each |
| Same, external | $(10,3,2)$ and $(12,5,2)$ | $9\cdot7/9$ and $9\cdot65/96$ |
| Distinct, return | $(10,3,2)$ and $(12,5,2)$ | $24\cdot(15/26)$ times $7/9$ and $65/96$ |
| Distinct, new square on $e$ | $(10,0,3)$ and $(12,2,3)$ | $12\cdot8/13$ times $1$ and $23/28$ |
| External on $A_0$ | $(8,0,2)$ and $(10,1,2)$ | $N/4$ times $1$ and $11/12$ |
| External on $A_2$ | $(10,1,2)$ and $(12,2,2)$ | $9N/52$ times $11/12$ and $13/15$ |

Here $N=4\cdot18+8\cdot14$. Each of the six outside links has three choices other than its parent. In a bent pair, two squares each meet two outside links and are treated next, using up four of the choices. The two remaining square choices on $e$ act only on $A_2$. These incidences follow by listing the four perpendicular directions at $e$, two opposite for a flat pair and two orthogonal for a bent pair. At side at least six the local enumeration is unchanged by wrapping.

### Three faces at a cube corner

The bent case has 16 occurrences of a square $q$ meeting two outside links. On the three shared links the components of the product $X_{p_1}X_{p_2}X_q$ are independent of which two squares were multiplied first. Each link occurs twice and the third factor is independent of it. Denote their output labels by $(i,j,k)$ with $i$ on $e$. The six other labels are fundamental. With $t_0=3,t_2=-1$, the multiplier before the last $W/C$ is
$$
                    \frac{t_i(t_j+t_k)}{18+C_i}.
$$
This uses $|t_j+t_k|$ when costing the component. In particular $(0,2)$ and $(2,0)$ on the two new shared links cost 2 in the numerator's second factor, although the sum of the separate absolute values is 4.

At the common vertex there are three normalized bivalent singlets before projection. The squared projection on $(0,0,0)$ is $1/16$, since the inner product of the two pairings is a single closed index loop of absolute value $2/(\sqrt2)^6=1/4$. A single nonzero output is impossible by invariance. The marginal $p_0=1/4$ therefore gives $3/16$ on each permutation of $(0,2,2)$ and $6/16$ on $(2,2,2)$. At the other endpoints the marginals are $1/4,3/4$. Multiplying the square roots by $\|X_p\|_A^3=8$ gives respectively $1/4,3\sqrt3/4,9\sqrt2/4$. Summing the three multipliers in absolute value for the mixed pattern gives $6/18+4/26=19/39$. The last three source entries, with no paths required, are
$$
\begin{array}{c|c}
 (6,0,0)&16/4\\
 (10,2,0)&16(19/39)(3\sqrt3/4)(43/51)\\
 (12,3,0)&16(1/13)(9\sqrt2/4)(17/21).
\end{array}
$$
Together the entries give $\|B(f_1,f_2)\|<0.545197 x^3$ for $d_0>0$. For the remaining source $B(f_2,f_2)$ use all nine ordered pairs of the last three rows of the incoming table. As old atom designate two outside paths for either distinct pair and one path for the same-square row. Its choice on a square can be averaged over the four possibilities.


## 6. Comparison of the whole nonlinear expansion by upper tails

Put a positive mass at size $P$ for each atom in a list, equal to its weight. A list is covered by a finite positive measure $\sigma$ on $4,6,\ldots,N,\infty$ if every upper tail of its size distribution is bounded by the corresponding upper tail of $\sigma$ (also at the first point, the total). Equivalently test nonnegative nondecreasing functions of the size, by successive differences. Sizes above $N$ are identified with $\infty$. The same comparison before this identification follows by giving all unresolved mass infinite size.

**Size increase under $Z$.** The total growth of the size in one step of $T$ is bounded above by 4, 6 or 8 with the respective weight bounds
$$
             b_4=2x,\quad b_6=2\cdot(3/8)x^2,\quad b_8=2y-b_6 .
$$
Here a size is the sum of spin labels, not the number of active links. In a channel it increases by at most the incoming size. Set $H_j=1$ for $j\le0$ and, for positive even $j$, take
$$
 H_j=b_4 H_{j-4}+b_6 H_{j-6}+b_8 H_{j-8}
$$
rounded upward to the grid. The numbers are checked to be nonincreasing. For an atom of unit weight of size at most $l$, the weight from $Z$ past or at $i$ is at most $H_{i-l}$. Indeed the total is at most one. At positive distance the term $\alpha I$ cannot reach the threshold, so induction in the distance with $ZT$ proves the claim. The same estimate after a preliminary encounter of two normalized atoms holds using the sum of their sizes, by (2).

If we have in addition an upper bound $r\le1$ on this total output weight, define a covering measure $\mathcal P(l,r)$ by tails
$$
      \mathcal P(l,r)[i,\infty]=\min(r,H_{i-l})\quad(4\le i\le N+2).
                                                                    \tag{11}
$$
The last threshold counts just the overflow. For $l>N$ take mass $r$ at infinity. These are valid measures since the displayed numbers decrease with $i$. The two bounds leading to the minimum apply to the same list of atoms. Near the origin the total bound improves the comparison, at large sizes the geometric estimate takes over.

For the source $ZR/\alpha^2$ in (3), form $\sigma_0$ as the sum of the following measures with the source depth $n$ from §1.

* For each cubic entry of price $b'$ **after** division by 384 use $(2x^3 b'/\alpha^2)\mathcal P(P,A_n(P,K,t))$.
* For each ordered pair of second-order rows of weights $s_i,s_j$ use $(s_i s_j/\alpha^2)\mathcal P(P+q,E_n(P,K,t;q,h,b))$ with the designations at the end of §5.

For the nonlinear term choose the separate depth of (10) from §1 and round $r_l$ up on the grid. Use $r_l=1$ at $l>N$ including infinity. Define
$$
 \mathcal B(\sigma,\tau)=
        \sum_{p,q}\sigma_p\tau_q\,\mathcal P(p+q,r_{p+q}).
$$
The tails of the summand kernel are nondecreasing in each input size by (10)–(11), also checked in the replay. Therefore if two lists are covered by $\sigma,\tau$, respectively, their $ZB$ expansion is covered by $\mathcal B(\sigma,\tau)$. Indeed first take the tail at a fixed threshold in the product of the actual measures and apply the upper-tail comparison to each variable in succession. No lower bound on the actual mass in any spin sector is required.

**A finite supersolution.** Write $u_*$ for the target total mass. For even $i=4,6,\ldots,N$ form $m_i$ from the coefficient at $i$ of
$$
                    \sigma_0+\mathcal B(m,m)
$$
by rounding that coefficient **down** to the grid. This is triangular since the comparison kernel has no mass below $p+q$. Complete the measure with $m_\infty=u_*-\sum_{i\le N}m_i$, checked nonnegative. Let $S=\sigma_0[4,\infty]$. The second check is
$$
 u_* \ \ge\ S+u_*^2-
       \sum_{l\le N}(1-r_l)\sum_{p+q=l}m_p m_q .                    \tag{12}
$$
The right side is the exact total of the comparison output. Each finite **prefix** of that output has at least the mass of the same prefix of $m$ by rounding down. Subtract the prefixes from the totals. This gives the required upper-tail bound by $m$ at every threshold, including overflow. For example at $d_0=0.4305$ we have
$$
 S\le0.25692618718,\quad
 \text{sum subtracted in (12)}\ge0.00812217328,\quad
 \sum_{i\le152}m_i=0.36455383364,\quad
 u_*=0.47.
$$
These two outward bounds give slack at least $0.00029598610$ in (12). Rounding the combined slack down only at the end gives $0.00029598611$. This row needs the nonlinear correction since $S>1/4$.

Iterate (3) from zero on lists, expanding $Z$ at every application. Induction now bounds the list for each iterate by $m$. Equivalently these lists enumerate the source and all ordered binary trees built from it up to the current height. Their total weights are bounded by $u_*$. Taking the increasing union proves absolute convergence in the coefficient norm and the fixed point identity by continuity of the bilinear map. The same tree estimate at a disk radius bounds the series uniformly throughout the disk, including the Neumann expansions, with absolute values taken separately except for the homogeneous cubic combinations in §5. Hence we obtain a holomorphic solution in the interior. At zero coupling it is zero.

## 7. Passage to a gap and replay

In the normalization of (1),
$$
            \|f\|\le x+y+\alpha u_*=\tfrac12-\epsilon,\qquad
            \epsilon=\alpha(\tfrac12-u_*)>0 .
$$
Use the [regularity and spectral argument of the spin-gradient proof §§5–6](WILSON_SPIN_GRADIENT.md#5-solving-for-the-leading-vector). In brief, (1) and the unweighted product bound give summable coefficients with the extra weight $C$ at fixed volume, hence $e^f$ is a $C^2$ eigenfunction with eigenvalue $E_*=-\tfrac12\int\sum_e\nabla_e f\cdot\nabla_e f$. Conjugation gives $H_0-\Gamma(f,\cdot)$ after the shift. Generalized eigenvectors have the required finite weighted norm at fixed volume by kinetic regularity. For a shift $z$ with $\gamma=\max(0,\operatorname{Re}z)<6$, split the nonconstant part of the transformed vector into fundamental squares of norm $l$ and the rest of norm $h$. The two kinetic floors are 6 and 9. Using the improved factor $a$ only for $B(f_1,\text{fundamental squares})$ gives
$$
       (1-\gamma/6)l+(1-\gamma/9)h
          \le(1-2\epsilon-2(1-a)x)l+(1-2\epsilon)h .
$$
This uses the separate majorants $x,y,\alpha u_*$, including at couplings strictly inside the disk. It requires no spatial symmetry on the vector. At $z=0$ it also applies if the right side of the eigenvector equation is constant, ruling out a nontrivial Jordan chain. Thus the eigenvalue is simple and
$$
            \boxed{\displaystyle
            \operatorname{gap}\ge\min(18\epsilon,12\epsilon+12(1-a)x).}
$$
For real $d$ the construction is real and the operator is self-adjoint. For complex $d$ the compact resolvent and separation also give a local analytic branch at each boundary point.

Run from the repository root with Python and python-flint. The second script uses SymPy to [check the cubic data separately](scripts/wilson_spin_cubic.py). It enumerates incidences at sides 6, 7 and 8, computes the parent projections in the quotient by the two unit-sphere equations and contracts the three corner singlets with integer swap matrices. The [Lean file](UnifiedTheory/Audit/WilsonSpinResolvent.lean) proves the finite upper-tail comparison, monotonicity of the quadratic kernel, the all-iterates induction and selected scalar estimates. It does not formalize the entire operator argument.

~~~sh
python3 -B scripts/wilson_spin_resolvent.py
python3 -B scripts/wilson_spin_cubic.py
lake env lean UnifiedTheory/Audit/WilsonSpinResolvent.lean
~~~

All computations use integer or rational arithmetic. Square roots are bounded by integer square roots rounded up. The output records the finite comparison masses and the nonlinear coefficients. The geometric tail estimate, treatment of overflow, spin-network identities and spectral lift are mathematical parts of the argument. The numerical check alone does not validate them.

