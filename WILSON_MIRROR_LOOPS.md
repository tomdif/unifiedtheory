# A nonnegative difference on one periodic Wilson box has the exact gap exponent

25 December 2026 AST · Proof for review · [Simple loop separation and the word span](WILSON_BINARY_LOOPS.md) · [Alternative with walls](WILSON_SLICE_DETECTOR.md) · [One-box purity criterion](WILSON_PIN_SCREEN.md)

## 1. The two measurements

Use a spatial rectangle with periods at least three, arbitrary Wilson $SU(2)$ coefficient $b>0$ and integer stride $d\ge1$. Let $h_0,h_1,\ldots$ be the periodic list of real half traces in the [bit theorem](WILSON_BINARY_LOOPS.md). It uses the small four- and six-link generators with three winding loops. Set $a_j=2^{-j-2}$ or use any fixed sequence $0<a_j<1$ with $\sum a_j<\infty$. Let $n\ge1$, $w=w_n\ge0$ an integer, $w_n\to\infty$ arbitrarily slowly. In particular $w_n=\lfloor\log_2(n+1)\rfloor$ works. Use the time period
$$
                            T=d(5n+2w).
$$
Write $X_k$ for the spatial slice at fine time $dk$ on this ordinary torus. For $s=n,2n$ use the two positive readings
$$
  R_s^\pm=
      \prod_{j=0}^{w}
       \frac{1+a_j h_j(X_{t^\pm_j})h_j(X_{2w+s-t^\pm_j})}{1+a_j},
                 \qquad  t^+_j=j,\quad t^-_j=w-j .                    \tag{1}
$$
Each is at most one. Both orientations on the same field can simply be averaged. Define
$$
                D_n=\mathbb E_T\frac{R_n^++R_n^- - R_{2n}^+-R_{2n}^-}{2}.
$$
No limiting vacuum, transfer eigenvector, unknown normalization or auxiliary field is needed to specify the measurement. If $z(t)$ is the trace in Perron units and $\gamma$ the log gap per fine tick in all sectors, then
$$
   \boxed{\displaystyle
     0\le D_n\le\frac{z(dn)-1}{z(T)},\qquad
      \lim_{n\to\infty} e^{dn\gamma}D_n=c_{b,\mathrm{box},d,a,h}
                                                       \in(0,1/2].}     \tag{2}
$$
In particular $-\log D_n/(dn)\to\gamma$. No lower bound independent of the box on the coefficient $c$ is asserted. One may keep all readings as close to 1 as desired by decreasing the fixed positive weights. The positive limit in (2) can then be very small.

There is also a version with only local contractible loops in §4. It detects the whole neutral sector. This distinction matters for a putative gap proved only for local fields.

## 2. A positive spectral formula at every finite clock

Let $P=Q^d$ be the normalized transfer on the physical cut, $\lambda_i$ the eigenvalues of $Q$ including multiplicities and $\phi_0=1$ in the stationary inner product. Use $x_i=\lambda_i^{dn}$. For $I\subset\{0,\ldots,w\}$ put $M_j$ equal to multiplication by $h_j$ if $j\in I$, and the identity otherwise. Define
$$
      A_I=M_0P M_1P\cdots P M_w,\qquad
      p_w(I)=\prod_{j\in I}a_j\ \bigg/\prod_{j=0}^w(1+a_j).
$$
All $A_I$ are contractions and the $p_w(I)$ sum to one. Expanding the product (1) gives the trace
$\operatorname{Tr}(A_I P^s A_I^* P^{5n-s})/z(T)$
for each term in the plus version. In the minus version exchange $A_I,A_I^*$. The total power includes the $2w$ internal steps. Multiplications commute with gauge projection and the Perron transform cancels around the trace. In particular these are exact periodic Wilson expectations. Expanding in the eigenbasis and averaging the orientations gives
$$
 z(T)D_n=\frac12\sum_I p_w(I)\sum_{i,j}
          |\langle\phi_i,A_I\phi_j\rangle|^2
             x_i x_j(x_i-x_j)^2(x_i+x_j) .                           \tag{3}
$$
Indeed $xy^4+yx^4-x^2y^3-y^2x^3=xy(x-y)^2(x+y)$. One can equivalently use the squared Hilbert–Schmidt norm of a weighted commutator. The two orientations give a definite sign even for words which are far from self-adjoint.

On $0\le y\le x\le1$, $(x-y)^2(x+y)\le x^3$ because $(1-t)^2(1+t)\le1$. Thus the factor in (3) is at most $\min(x_i,x_j)$. The double vacuum term vanishes. Sum the rows with $i>0$ using the bound $x_i$, and the remaining column terms with $j>0$ using $x_j$. This costs at most $2\sum_{i>0}x_i$ by contraction, proving the upper bound. The trace sums are finite, for example the one-step kernel is bounded at fixed lattice so the transfer is Hilbert–Schmidt, and its trace is finite by positivity and the continuous diagonal (or by the absolutely summable one-link expansion). For the large-clock assertions the Hilbert–Schmidt bound alone suffices.

## 3. Why the leading term must occur

Let $\Pi_1$ be projection onto the full first excited eigenspace. Divide (3) by $x_1=e^{-dn\gamma}$. The terms with both indices nonconstant are bounded, before division, by $x_1^3\sum_{i>0}x_i$ using the row bound with the additional factor $\max(x_i,x_j)^3$. Terms with precisely one vacuum index and the other strictly above the first energy are $o(x_1)$ by trace summability and compactness. Uniformly in $I$ the remaining expression after division is
$$
      \frac12\big(\|\Pi_1 A_I 1\|^2+\|\Pi_1 A_I^*1\|^2\big)
                                  (1-x_1)^2(1+x_1) .
$$

Use an infinite random subset with independent inclusion probabilities $a_j/(1+a_j)$. It is finite almost surely and every fixed finite subset has positive probability. Its restriction to the window has exactly the weights in (3). For a fixed finite subset $I$, $A_I1$ stops changing when the window has included it, since $P1=1$. Denote the resulting vector by $v_I$. The projection $\Pi_1 A_I^*1$ tends to zero since the reversed word now begins with increasingly many applications of $P$. Dominated convergence and $z(T)\to1$ therefore give
$$
                  c=\frac12\sum_{I\ {\rm finite}}
                  \frac{\prod_{j\in I}a_j}{\prod_{j\ge0}(1+a_j)}
                                      \|\Pi_1 v_I\|^2 .               \tag{4}
$$
The $v_I$ span a dense subspace by [the separated-time multiplication argument](WILSON_BINARY_LOOPS.md#4-the-word-span-and-separated-insertion-times). In fact these are exactly the conditional expectations used there, with the known coin biases removed. At least one projection in (4) is nonzero. This proves (2), even with $c\le1/2$. Strict positivity of the transfer eigenvalues on the invariant space is used in the density argument.

## 4. Local loops alone and the neutral gap

Let $\gamma_{\rm neu}$ denote the first positive energy on the subspace invariant under all three flat center twists. These sign flips multiply the edges crossing a fixed spatial dual section by $-1$ and commute with $Q$. Omitting the three windings from the list of readings gives an algebra dense in exactly this invariant space. Indeed the cube joining proof still determines the connection up to gauge and flat signs. Those signs differ from a product of the three twists by vertex signs. Apply the compact-subset argument on the quotient by both groups. The word argument also restricts to this space.

One must take care with the complementary part of a periodic trace. Multiplication by local loops preserves every electric sector. A pair of excited indices in (3) can lie in the **same nontrivial** sector even when all vacuum overlaps with that sector vanish. To avoid this issue use an integer $m_n\ge4$ with $m_n\to\infty$, for example $4+\lceil\log(n+1)\rceil$, and $T=d(m_n n+2w)$, with both separations in (1) unchanged. The factor in (3) becomes
$$
              xy(x-y)(x^{m_n-3}-y^{m_n-3}).
$$
It is nonnegative and at most $\min(x,y)\max(x,y)^{m_n-1}$. Thus the sum with both indices nonconstant is at most $x_1^{m_n-1}\sum_{i>0}x_i$ before normalization. This is $o(e^{-dn\gamma_{\rm neu}})$ at every fixed lattice, using its strictly positive finite-volume gap in all sectors. Among the terms with one vacuum index, only neutral states occur. Repeating §3 gives
$$
                  e^{dn\gamma_{\rm neu}}D_n\longrightarrow c_{\rm neu}>0
$$
with the corresponding projection in (4). This uses ordinary periodic fields and no twist insertions. The larger period is optional in the all-sector version, where the same estimate also proves (2).

## 5. What would suffice

With the first schedule choose $d$ equal to an integer physical clock $D$ on each lattice. A uniform positive $\eta$ such that $D_n\le C_{b,\mathrm{box}}e^{-\eta n}$ for arbitrarily large $n$ on each lattice implies $D\gamma\ge\eta$ there. This remains true with any subexponential loss at fixed lattice or an arbitrarily sparse such subsequence. With the local schedule and the longer periods the same conclusion applies to $D\gamma_{\rm neu}$. The converse estimates follow at once from the limits. A positive uniform rate and the existence of a nontrivial continuum limit are separate open inputs. A measurement at just one small clock is insufficient in this reduction.


## 6. Exact examples

[Replay](scripts/wilson_mirror_loops.py) · [Record](data/wilson_mirror_loops.json)

On three signs use a chain mixing holding, reversing all signs and uniform refreshing with probabilities $11/20,6/20,3/20$. The individual sign functions have eigenvalue $1/4$. All three pair products have the larger eigenvalue $17/20$ and span the first excited space. The three slots of a cyclic schedule suffice to detect all three states, using distinct times. The direct recursion on the two arms and the spectral formula agree in exact rational arithmetic on seven choices of clock, width and period multiplier, including multipliers 4, 5 and 7.

The second example shows why §4 needs care even for strictly positive finite transfers. On two classes with two sheets apiece the even and odd blocks are positive matrices diagonalized by the two-point Walsh basis, with eigenvalues $(1,10^{-4})$ and $(9/20,7/20)$ respectively. Each full matrix entry is half the sum or difference of the corresponding block entries and is strictly positive. The signed class reading is even under the sheet flip. It interchanges the two Walsh vectors in each block. At multiplier 5 the excited pair gives base $(9/20)^4(7/20)>0.014$, above the neutral $10^{-4}$. Increasing the multiplier suppresses it. The example concerns the transfer inference and makes no claim that these eigenvalues occur in Wilson theory.

[Lean module](UnifiedTheory/Audit/WilsonMirrorLoops.lean) · [Axiom replay](scripts/CheckWilsonMirrorLoops.lean). Sixteen theorems check the scalar orientation identity, positivity, the general multiplier, the leading and tail bounds including finite row sums and the example's rational comparison. The geometric and infinite-dimensional arguments remain analytic.
