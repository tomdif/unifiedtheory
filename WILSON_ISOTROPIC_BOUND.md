# A stronger bound for the ordinary isotropic SU(2) lattice

21 December 2026 · [Verifier](scripts/wilson_isotropic_bound.py) · [Witnesses and results](data/wilson_isotropic_bound.json) · [Lean propagation](scripts/CheckWilsonIsotropicBound.lean)

[A subsequent calculation](WILSON_STRONG_EXTENSION.md) improves the lattice estimate to $1/3$ through $b=0.81$. The earlier result below retains a separate verifier and witnesses.

**Research result in lattice units.** Take four-dimensional periodic SU(2) with ordinary Wilson weight $\exp(b\sum_p\operatorname{Tr}U_p/2)$ and the same $b$ in every plane. Under the analytic inputs below, for $0\le b\le161/200=0.805$ the normalized one-step transfer on every spatial rectangle with periods at least five has

$$
\sup_{i>0} \lambda_i/\lambda_0\ \le\ 0.777\ < e^{-1/4}.
$$

This includes all eight electric center sectors. The periodic infinite-volume site-reflection gap is at least **0.25** under the same identification of the transfer. The earlier calculation through $0.80$ gave $0.177$. The interval still ends at finite bare coupling. A bound along the continuum trajectory $b\to\infty$ remains open.

The new step is to **average overlapping gauge cuts**. A cut gives an inequality on projections associated with its boundary links. We vary the coefficients link by link and average the cut over the symmetries of a fixed link. Several cuts can then share boundary links without exceeding the available coefficient on any pair. We also keep a positive projection term in the unequal pair coefficients and use the resulting estimate in every flux sector. This gives a fourth moment small enough to start a longer comparison of periodic boxes.

## Scope and inputs

The proof builds on the local sibling checkout `yang_mills_mass_gap/circle/plaquette_gap_20261211`. Paths in this list are relative to its `physical/` directory.

* `fourlink/path.md` §§1–5 and `memory/loops.md` give the gauge-projected transfer, a positive bound on the sum of squared features by closed paths and the determinant computation with short returns. We use the formulas with the new endpoint $B=0.805$. Their scalar restrictions, including $5c_1(B)<1$, are checked again.
* `../proof.md` §§4–7, `sharp/local.md`, `star/pair.md` and `star/square.md` give the conditional correlation bounds and the Gram constraints for one plaquette. The verifier recomputes the exterior-field enclosures and checks new integer dual witnesses. The old local gap is never extrapolated in $b$.
* `star/cuts.md` (S3)–(S5) supply the gauge orthogonality and two-projection comparison used in §2. The cut weights, allocations and resulting estimates here are new.
* `fourlink/seed.md` §7 and `sharp/moment.md` (M1)–(M5) supply the feature compression and elementary-loop calculation. The periodic-limit argument is `fourlink/growth.md` §12.

These are analytic inputs to this research draft. The computations check their numerical hypotheses. Lean handles the subsequent implication for an abstract periodic spectrum. Neither the Wilson operator identities nor the passage to the infinite-volume gauge-invariant Hilbert space have been formalized here.

## 1. Local inequalities at the new endpoint

Use the magnetic measure on a spatial $5^3$ slice. Let $E_i$ average link $i$ conditionally on the other links, $P_i=I-E_i$, $H=\sum_i P_i$, and $A_{ij}$ project onto $\operatorname{ran}P_i\cap\operatorname{ran}P_j$. For links that share no plaquette, $P_iP_j=A_{ij}$. Call two distinct sides of a common plaquette a corner pair or an opposite pair according to their geometry.

The two-link conditional maximal correlation for cofacial links is bounded above by $C=0.1975$. With $h_p=\sum_{i\in p}P_i$ the strengthened local inequality is

$$
h_p^2\succeq\mu h_p+\alpha\sum_{i\ne j\in p} A_{ij},
\qquad \mu=0.738,\quad\alpha=0.5 .
\tag{1}
$$

All pair sums are **ordered**. Here is how to reproduce the new inputs.

1. In the two-spin Gram estimate the tilted norms lie in $[0,4B]$. Divide the interval into 52 pieces of width at most $64/1024$, rounding the final endpoint up to the grid. The largest pair bound is below 0.19742860.
2. For each of the four original exterior fields use $[0,3B]$ and pieces of width at most $170/1024$ with the same outward convention. The 15 pieces give 3,060 nondecreasing four-tuples of intervals. The scalar bounds use all indices and are equivariant under relabeling. The group factors themselves are never reordered.
3. For each box recompute the six upper bounds $(C,T,R,S,D,Q)$ of `sharp/local.md` (L1). Use the better uniform $C$ when available and lower the upper bound on $Q$ to $C^2+(1-C^2)D$ if smaller, as in `star/square.md`. Round up to millionths. One of five stored upper tuples covers it componentwise.
4. For each covering tuple, assume failure of (1) and use the affine matrix constraints in `star/template.py`. Sum the quadratic forms against the integer vectors in `local_duals`. The constant coefficient plus the sum of the absolute values of the eleven variable coefficients is strictly negative in rational arithmetic. This contradicts positive semidefiniteness since the variables are in $[-1,1]$.

## 2. Averaging trees around a fixed link

Fix $i$ from the origin to $e_1$. Use a tree $U$ containing the origin and some neighbors other than $e_1$. Write $J=\partial U\setminus\{i\}$. The templates used in the record add one of the following lists of neighbors.

| Steps in the record | Neighbors included |
|---|---|
| 1 | $-e_1$ |
| 1, 2 | $-e_1,e_2$ |
| 2, 3 | $e_2,-e_2$ |
| 1, 2, 3 | $-e_1,e_2,-e_2$ |

For any gauge-invariant $g$, the cut estimate is

$$
\sum_{j\in J}w_j\|A_{ij}g\|^2\ge\lambda\|P_i g\|^2 .
\tag{2}
$$

For clarity, the input from (S3)–(S5) says that on $\operatorname{ran}P_i$ the projections $A_{ij}$ have a two-projection cosine bound and $P_i g$ is perpendicular to the common kernel on $J$. The latter uses gauge transformations preserving the internal links of the tree. At its root such a transformation varies $i$ transitively and can change only links omitted from the other test function. The matrix sufficient for (2) has diagonal and off-diagonal entries

$$
M_{jj}=(1-\lambda/w_j)(1-c_{ij}^2),\qquad
M_{jk}=-c_{jk}-c_{ij}c_{ik},\qquad
c_{ij}=C\,1_{i,j\text{ cofacial}} .
$$

Every $w_j,\lambda$ in `tree_cuts` is an integer number of millionths. The weight order is `memory/lattice.py`'s deterministic `boundary` order. Exact rational elimination gives positive pivots for each matrix.

**Combining the estimates.** Let $O$ be an orbit of the second link under signed axis permutations and translations preserving the *unoriented* first link. Average (2) over this finite stabilizer, then sum over templates $T$. For each $j\in O$ the coefficient is exactly

$$
\frac{1}{|O|}\sum_T\sum_{k\in J_T\cap O}w_{T,k}.
\tag{3}
$$

The right side of (2) now has coefficient $\Lambda=\sum_T\lambda_T$. The proof needs no independence between cuts. To check that (3) fits an available coefficient $a_O$ it suffices to check $\sum_T\sum_{k\in J_T\cap O}w_{T,k}\le |O|a_O$. The program enumerates the orbits on the actual torus using ordered edge pairs. There are eight corner partners and four opposite partners per edge.

First choose $a_O=\alpha$ on cofacial pairs and $1$ elsewhere. The first packet gives $\Lambda\ge0.59806999$. Sum (1) over plaquettes and restore the commuting pairs from different plaquettes. Each link appears four times in plaquette diagonals. Using (2)–(3) gives, on gauge invariants,

$$
H^2\succeq(4\mu-3+\Lambda)H\succeq0.55 H .
$$

The kernel consists of constants by equivalence with product Haar in finite volume. Denote the lower bound on the centered subspace by $\gamma=0.55$.

The weight search can be reproduced as a semidefinite optimization. Put $M_0=M|_{\lambda=0}$ and $D=\operatorname{diag}(1-c_{ij}^2)$. For $M_0$ positive definite, the condition above is equivalent to $\operatorname{diag}(w)\succeq\lambda D^{1/2}M_0^{-1}D^{1/2}$. Maximize the sum of the $\lambda$'s subject to these linear matrix inequalities and (3). Rounding and checking the original matrices eliminates any dependence on solver accuracy.

## 3. Keeping the joint projections in all eight sectors

Write $f\in(\mathbb Z/2)^3$ for the winding parity, and $D_f$ for the compression of the positive transfer to centered gauge-invariant functions in sector $f$ on the magnetic slice. Use the normalization of `fourlink/path.md` (1), so the constant feature has coefficient one. For the positive path weights $w(k)$ dominating the feature traces, omit the empty feature in the neutral sector. Let

$$
X=\sum_k w(k),\qquad
Y_i=\sum_{k:i\in S(k)} w(k),\qquad
W_{ij}=\sum_{k:i,j\in S(k)} w(k),\qquad
y=\max_i Y_i,\qquad d_{ij}=1-W_{ij}/y .
$$

Here $S(k)$ is the edge support. The factor $y$ has been divided out of $d_{ij}$. The computations allow $y$ rounded up. By the feature expansion, $\operatorname{Tr}D_f\le X$ and for $F=Hg$ in this space,

$$
\langle F,D_fF\rangle\le\sum_k w(k)\Big\|\sum_{i\in S(k)} P_i g\Big\|^2 .
$$

Indeed $P_i$ kills the feature outside its support. Subtract the right side from $y\|Hg\|^2$. Dropping nonnegative diagonal terms leaves the ordered pairs $y d_{ij}\operatorname{Re}\langle P_i g,P_j g\rangle$.

For each number $r$ of odd directions, compute lower and upper bounds $\underline d_O,\overline d_O$ over every sector of that type for one representative of each required orbit. Rotating the pair can permute the flux, which is why the verifier ranges over all sectors of the same type. Write subscripts $c,o$ for corner and opposite. Set $\eta=\underline d_c\le\underline d_o$.

For cofacial pairs use (1) on the common part $\eta$. On the excess $d_{ij}-\eta$ retain the joint projection by writing $g=A_{ij}g+(I-A_{ij})g$ before applying the two-projection bound. This yields

$$
\operatorname{Re}\langle P_i g,P_jg\rangle
\ge (1+C)\|A_{ij}g\|^2
 -\tfrac C2(\|P_i g\|^2+\|P_j g\|^2).
$$

Thus the available coefficients in (3) are

$$
a_O=\begin{cases}
\alpha\eta+(1+C)(\underline d_O-\eta),& O=c,o,\\
\underline d_O,&\text{otherwise}.
\end{cases}
$$

The remaining four packets check (2) and (3) for $r=0,1,2,3$ respectively. Other commuting pairs may be discarded. Each link sees four plaquettes, with two corner partners and one opposite partner in each. The loss is therefore bounded by

$$
J=4(1-\mu)\eta+4C(2\overline d_c+\overline d_o-3\eta)-\Lambda_r.
$$

The difference of forms above is at least $-yJ\langle g,Hg\rangle$. Since $J>0$ in the estimates and $H$ preserves the symmetry subspaces, we obtain

$$
0\preceq D_f\preceq A_f=y(I+JH^{-1})\preceq v I,
\qquad v=y(1+J/\gamma).
\tag{4}
$$

The following are outward bounds per sector. The path calculation uses the revised loop factors in `memory/loops.md`, explicit enumeration through length 12, the four-step return penalty for longer loops and all eight seam signs. The inverse minors in `memory/resolvent.py` include the required noncofacial pairs.

| $r$ | Count | $X$ upper | $y$ upper | $\Lambda_r$ lower | $J$ upper | $v$ upper |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1.91076284 | 0.06231039 | 0.48486599 | 0.33050773 | 0.09975414 |
| 1 | 3 | 0.35537596 | 0.03133197 | 0.48593299 | 0.39700509 | 0.05394824 |
| 2 | 3 | 0.18093900 | 0.02094637 | 0.47065899 | 0.36410860 | 0.03481319 |
| 3 | 1 | 0.13085413 | 0.01736403 | 0.46423899 | 0.33405936 | 0.02791060 |

## 4. From a fourth moment to every rectangle

Let $U(t)=\sum_{i>0}(\lambda_i/\lambda_0)^t$. Interlacing with the neutral compression and $\lambda_0\ge1$ give $U(4)\le\sum_f\operatorname{Tr}D_f^4$. The first estimate $\sum_f X_f v_f^3$ is below $0.00208985$. To improve it, use $\operatorname{Tr}D_f^4\le\operatorname{Tr}(D_f A_f^3)$ by applying scalar Jensen to each eigenvector of $D_f$ in (4).

In the neutral sector $y/v<0.63$. For $h\ge\gamma$ the scalar check gives

$$
(0.63+0.37\gamma/h)^3\le0.325+0.925(1-h/4)^2.
$$

On $[\gamma,4]$ the calculation compares the left endpoint of the decreasing left side with the right endpoint of the decreasing right side on 8,192 subintervals. Above four the constant alone suffices. For the elementary Wilson loop the conditional residual calculation in `sharp/moment.md` (M4)–(M5) uses $0\le b\le B$, outside field lengths up to $3B$ and majorant $0.03+1.07t^2$ in its angular variable $t$. There are 5,604 accepted interval boxes, giving residual $D_*<0.34395879$.

Write $u=I_2(B)/I_1(B)$ and $Q$ for the elementary plaquette trace bound of `fourlink/path.md` (6). The 375 isolated squares each have weight $Q u^4$ in the upper sum. Replacing $Q$ only for their contribution to the last trace by $P_*=0.325Q+0.925D_*<0.68743763$ gives

$$
\boxed{U_{5,5,5}(4)\le
\sum_f X_f v_f^3-375 u^4 v_0^3(Q-P_*)<0.00184317<0.001844.}
$$

The underlying transfer is positive in every axis. With the vacuum factors restored, the raw traces agree under axis exchange. By `fourlink/integer.md` (I1)–(I2), increasing one spatial period from $l$ to $k$ at time $t\le l$ with initial bound $U(t)\le x$ permits the new bound $r^t$ whenever $0<r<1$ and

$$
(1+x)^k(1+r^l)^t<(1+r^t)^l .
$$

Apply this three times per row of `route_100000`, with the three rational ratios in units of $10^{-5}$, then advance time to the next row by the power-sum bound. The route begins at $(t,l)=(4,5)$, $x=0.001844$. It uses 16 rows and reaches $(50,100)$ with $U(50)\le1/1600$ and $81U(50)\le0.777^{50}$. These inequalities hold also with each spatial length clipped to any prescribed target at least five.

The dyadic iteration in `fourlink/RectTail.lean` propagates both inequalities to every doubled clock. The [new Lean proof](scripts/CheckWilsonIsotropicBound.lean) applies that theorem to the rational route and proves the spectral bound together with

$$
9 U_{L_1,L_2,L_3}(n)\le0.777^n
\quad(n\ge50,\quad 5\le L_j\le2n).
$$

The numerical conversion uses $0.777<(1023/1024)^{256}\le e^{-1/4}$. For the periodic limit the last thermal estimate makes the change from shortening a longest period by one summably small for any bounded observable of fixed slab width. On each infinite-time cylinder the centered site-reflection correlation is bounded by the same power of the normalized transfer. Passing these form inequalities to the periodic limit gives the stated gap there. This uses the finite-range gluing and reflection argument of `fourlink/growth.md` §12 and selects the periodic state.

## Reproduction

~~~sh
python3 -B scripts/wilson_isotropic_bound.py --lean
~~~

The verifier needs `python-flint` and the sibling checkout described above. Override the location with `--source /path/to/plaquette_gap_20261211/physical`. The JSON contains the integer witnesses as well as bounds. No optimization solver is needed to check them. Omitting `--lean` runs the rational and interval checks, including all 48 spatial enlargements. With `--lean` the program also builds the sibling rectangle modules in a temporary directory and checks the new route with Lean 4.28 and mathlib.

The finite-volume calculation bounds the full excited fourth moment. The rectangular argument then transfers this estimate to every larger box without resolving individual excited levels.
