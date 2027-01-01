# Which state is the first excitation of the winding graph?

21 December 2026 · [Model](CONSERVED_FLUX_SHAPES.md) · [Exact arithmetic](scripts/winding_hamiltonian_gap.py) · [Certificates](data/winding_hamiltonian_gap.json) · [Lean](UnifiedTheory/Audit/WindingHamiltonianGap.lean)

**Result.** The compact U(1) gauge Hamiltonian on the decorated graph has a unique ground state and a gap of at least $2g^2/a$ at every $g>0$. At $g=0.83$ the first excitation is a neutral square mode. An interval of width $2\cdot10^{-13}/a$ contains its energy above the vacuum. The bound survives adding arbitrarily many independent arms. Section 4 gives a non-Abelian extension with edge-disjoint squares. [The separate Wilson calculation](WILSON_LINE_GAP.md) treats shared edges in a restricted coupling range.

These are fixed-spatial-mesh results. The gap here belongs to the **limiting gauge generator alone**, with neither a dynamical shape nor auxiliary matter. The charge selection in [the fermion example](WINDING_VACUUM_SELECTION.md) changes the spectrum.

## 1. An inward shift gives a gap at every coupling

Write energies in units of $1/a$. In a conserved winding $w$ the one-arm quadratic form on $\ell^2(\mathbb Z)$ is

$$
Q_w(f)=\frac{g^2}{2}\sum_k D_w(k)|f_k|^2+
 \frac1{2g^2}\sum_k |f_{k+1}-f_k|^2,\qquad
D_w(k)=(w-k)^2+3k^2+5w^2 .
$$

The growing diagonal and bounded hopping give compact resolvent. The ground vector is strictly positive and simple by connected nearest-neighbor hopping. For example, replacing a minimizing vector by its modulus lowers the form, the eigenvalue recurrence excludes a zero in a nonnegative ground vector, and two independent ground vectors would give a nonzero combination vanishing at a site. Denote the ordered levels by $E_{w,j}$ from $j=0$.

Consider the codimension-one subspace $f_0=0$. The two half-lines now have additive energies, including their bonds to zero. Shift the positive half one step toward zero and extend by zero on the other side. This preserves both its norm and the **whole** magnetic form. For $k\ge1$ the electric energy saved per unit squared amplitude is

$$
\frac{g^2}2[D_w(k)-D_w(k-1)]=\frac{g^2}2(8k-4-2w).
$$

The negative half gives the same estimate with $-w$. Each shifted vector has energy at least $E_{w,0}$ times its squared norm. Adding the two estimates and applying the min-max principle therefore gives

$$
E_{w,1}-E_{w,0}\ \ge\ (2-|w|)g^2\quad (|w|\le1).
$$

In the neutral sector the bottom of this restriction is the first excited level exactly. The positive half-line minimizer has an odd extension that satisfies the missing equation at zero. This eigenvector is orthogonal to the even ground state, and min-max gives the reverse inequality. The square observable $\sin\Theta$ sees that level. In angle variables the ground function is strictly positive and even, while the lowest odd state is the positive first Dirichlet mode on $(0,\pi)$ up to phase. The integral of their product against $\sin\Theta$ on that interval is positive, and reflection doubles it. The connected Euclidean autocorrelation thus has this leading exponential rate.

The [winding estimate](CONSERVED_FLUX_SHAPES.md#1-where-the-two-charges-come-from) gives
$E_{w,0}-E_{0,0}\ge23g^2w^2/8$ by completing the square and taking the modulus in angle space. This exceeds $2g^2$ whenever $w\ne0$. Together the two estimates control **all** gauge-invariant states. The bound alone need not order the two kinds of excitations, so we compare them more precisely below.

## 2. An interval with no omitted-current error

At $g=83/100$ our bounds on the dimensionless energies are

| Quantity | Lower | Upper |
|---|---:|---:|
| $E_{0,0}$ | 0.8844556066396 | 0.8844556066397 |
| $E_{0,1}$ | 2.7042976136362 | 2.7042976136363 |
| $E_{1,0}$ | 2.8834835407720 | 2.8834835407721 |
| $E_{1,1}$ | 4.4199941158959 | 4.4199941158960 |
| $E_{0,1}-E_{0,0}$ | 1.8198420069965 | 1.8198420069967 |
| $E_{1,1}-E_{1,0}$ | 1.5365105751238 | 1.5365105751240 |
| $E_{1,0}-E_{0,0}$ | 1.9990279341323 | 1.9990279341325 |

Here is the certification argument.

1. Delete the two magnetic bonds from $[-K,K]$ to the tails. Both were positive squares. The resulting direct sum bounds the original operator from below. Its central block has magnetic diagonal $1/(2g^2)$ at the endpoints and $1/g^2$ in the interior. Each tail starts above $3g^2(K+1)^2/2$, by the bypass term alone. At $K=8$ that exceeds all tested levels.
2. For an upper bound use vectors supported in the block, retaining both bonds to zero outside. The magnetic diagonal is now $1/g^2$ everywhere. The two comparisons are min-max inequalities for the original infinite operator.
3. At each displayed single-level endpoint $t$ count eigenvalues below $t$ in the appropriate block. For $A=6889$, $B=10000$, multiply $H-tI$ by $2AB\cdot10^{13}$. The result has integer diagonal $d_k$ and off-diagonal $-h=-B^2\cdot10^{13}$. Starting with $p_{-1}=0,p_0=1$, append $p_{j+1}=d_{-K+j}p_j-h^2 p_{j-1}$. At the eight thresholds for $K=8$ every $p_j$ with $j\ge0$ is nonzero. Symmetric elimination has pivots $p_{j+1}/p_j$, so the sign changes count the negative eigenvalues. For level $j$ the lower block at its lower endpoint gives $j$ and the upper block at its upper endpoint gives $j+1$.

The neutral upper bound is below $23g^2/8=1.9805875$. No charged arm can beat it. For the two-arm system either square may carry the first excitation. In a **fixed** pair of unit sectors the smaller within-sector gap in the table applies instead.

## 3. What increasing the volume means here

Attach any finite number of arms, sharing the base vertex or joining their bases by bridges in a tree. Every bridge current vanishes by summing Gauss balance on the finite component cut off by the bridge. The Hamiltonian is a sum of independent arm Hamiltonians. Excitation energies add, so no factor of the volume enters the bound. The same inequality holds in the infinite product vacuum representation. Finite excitations in a product eigenbasis span a dense subspace and diagonalize the nonnegative energy above the vacuum. Every nonvacuum basis vector costs at least the one-arm gap. This limit has no propagation between arms.

## 4. Non-Abelian extension with disjoint plaquette edges

Take a finite spatial graph with four distinct vertices and four distinct edges in every square, each edge occurring in at most one active square. Additional links with electric energy alone are allowed. Use Haar measure and the following explicitly normalized SU(2) Hamiltonian

$$
aH=\frac{g^2}2\sum_e C_e+\frac1{g^2}\sum_p(1-\tfrac12\operatorname{Tr}U_p),
\qquad C=-\tfrac14\Delta_{S^3}.
$$

The unit quaternions form $S^3$ and $C$ has eigenvalues $l(l+2)/4$ for $l=0,1,\ldots$. The full link Hilbert space splits into square and unused-link factors. Each square has a smooth strictly positive simple ground function $h$ by ellipticity and positivity of the heat kernel on the connected compact product. It is invariant under each vertex gauge group by uniqueness. Its gap on the full four-link space has two contributions.

**Invariant functions.** Tree gauge fixing leaves a single holonomy up to conjugation. For class angle $\theta$ the normalized radial measure is $(2/\pi)\sin^2\theta\,d\theta$. The characters $\sin((l+1)\theta)/\sin\theta$ are an orthonormal basis by the ordinary sine expansion. Each link contributes the same Casimir by Haar invariance. Multiplication by $\cos\theta$ shifts $l$ by one in either direction with coefficient $1/2$, omitting the nonexistent $-1$ state. Thus the diagonal is $g^2l(l+2)/2+g^{-2}$ and the off-diagonal is constant. Delete $l=0$ by the same codimension-one restriction. Shifting the support inward preserves the constant diagonal part and hopping and saves at least $3g^2/2$ because $l(l+2)-(l-1)(l+1)=2l+1\ge3$.

**Other vertex representations.** Write a vector as $hf$. Integration by parts with the ground equation gives the energy above the square ground as $(g^2/2)\sum_e\int h^2|D_e f|^2$, with the derivative norm normalized to $C$. The four vertex averages commute. Decompose using each average and its complement. In any summand outside the invariant part, some vertex average vanishes. On that gauge orbit Haar Poincaré has constant $3/4$ in the energy-lower-bound convention, directly from the spectrum of $C$. Integrate the orbit inequality over $h^2$ times product Haar, invariant under that action. The vertex derivative is a sum of the two incident left or right derivatives, so its squared norm is bounded by twice the sum of their squared norms. Hence the energy is at least $(3g^2/16)\|hf\|^2$. The splitting is orthogonal for both norm and form by invariance.

An unused link has gap $3g^2/8$. The product ground is invariant even at shared vertices. Restricting the product spectrum to Gauss states keeps this vacuum and cannot lower the gap. We obtain a volume-independent lower bound **$3g^2/(16a)$** on these graphs. Edge sharing breaks the product decomposition. Neither this SU(2) extension nor the arm proof yields a bound for the continuum theory.

## 5. Replay and scope

~~~sh
python3 -B scripts/winding_hamiltonian_gap.py
lake build UnifiedTheory.Audit.WindingHamiltonianGap
lake env lean scripts/CheckWindingHamiltonianGap.lean
~~~

Python repeats the integer comparisons at cuts 6, 8 and 10. Lean checks the local energy inequalities and independently evaluates the eight integer sign counts at cut 8 in the kernel. The operator arguments, including min-max, the interpretation of the determinants, and the gauge orbit reduction, are written proofs.
