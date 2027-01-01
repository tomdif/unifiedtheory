# Counting low states at fixed momentum by fully invariant states

26 December 2026 · Proof for review · [Earlier single-vector argument](WILSON_KLEIN_TUBES.md#2-from-one-momentum-line-to-the-plane-at-the-pivot) · [Companion phase argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_phase.md)

## 1. A finite symmetry estimate

Let $P$ be a self-adjoint positive semidefinite compact Markov operator on $L^2(\pi)$, with stationary step $(X,Y)$ and a finite group of measure-preserving symmetries commuting with $P$. Let $A$ be an abelian subgroup, $s$ its index, and $H=D(I-P)$ with $D>0$. For a character $\chi$ of $A$ consider the $\chi$-subspace, taking complex scalars. Let $N_{\rm inv}(g)$ count states of energy **strictly less than** $g$ in the full group invariants, including constants. For $0<g<D$ and $0\le a<g/2$,
$$
 \boxed{\displaystyle
      N_\chi(\le a)\ \le\ \frac{s}{1-2a/g}\,N_{\rm inv}(g).}          \tag{1}
$$
It is enough to have the symmetry and the spectral count on a gauge-invariant Hilbert space if the test functions produced below stay in that space. All energies in this formula are for $H$. The group, the character and the probability space may change at every cutoff. Neither the group order nor $\|\phi\|_\infty$ for a low eigenvector enters the constants.

For the ordinary $SU(2)$ Wilson transfer on a cubic spatial torus use the Perron-normalized stationary kernel. Take $A$ to be **all spatial translations**, so only a momentum is fixed. Include all three electric center flips and the full cubic point group in the larger symmetry. Then $s\le 8\cdot48=384$. Translations of the flip seams differ by gauge transformations. On the physical quotient translations are therefore normal in the symmetry group generated this way, with the asserted bound on the index. The strictly positive Perron function is invariant. Alternatively include the center flips in $A$ as well and sum (1) over the eight characters. The final invariant test is solely on zero momentum, electric neutrality and the trivial cubic representation, including reflections.

## 2. A matrix made from an orthonormal family

Take $m$ orthonormal functions $f_i$ of the same character, with finite energies $d_i=\langle f_i,H f_i\rangle$. Choose one representative $\sigma_l$ for each left coset modulo $A$, writing group elements as $\sigma_l a$. Form the $m\times s$ matrix of functions
$$
       U_{il}=\frac1{\sqrt s}\,\sigma_l f_i,\qquad
       B=(UU^*)^{1/2}.
$$
We use the ordinary unitary action on functions. Under a group element the columns of $U$ are permuted with unit complex factors independent of the row. Thus every entry of $B$ is invariant. The squared Hilbert–Schmidt norm in space satisfies
$$
                  \sum_{i,j}\|B_{ij}\|_2^2
                        ={\bf E}_\pi\operatorname{tr}UU^*=m.         \tag{2}
$$
Here and below pointwise matrix operations are measurable. Use the partial isometry in the polar decomposition, $U=B V$, so $B=U V^*$ and $\operatorname{tr}(V^*V)\le s$ pointwise, including at rank drops.

For any single unit function $h$ one has
$$
                    \sum_{i,j}|\langle h,B_{ij}\rangle|^2\le s.     \tag{3}
$$
Indeed Cauchy across the $s$ columns gives
$$
   |\langle h,B_{ij}\rangle|^2
       \le \sum_l |\langle h V_{jl},\sigma_l f_i\rangle|^2.
$$
Sum in $i$ using Bessel for each $l$, then sum in $j,l$ and use the pointwise partial-isometry bound. This controls the overlap with **any** collection of exceptional invariant states, regardless of their degeneracy or localization.

We also have
$$
                \sum_{i,j}\langle B_{ij},H B_{ij}\rangle
                              \le 2\sum_i d_i.                      \tag{4}
$$
For rectangular matrices $M,N$, use the self-adjoint dilations with $M,N$ in the upper right corner, their adjoints in the lower left and zeros on the diagonal. For self-adjoint $S,T$, $\||S|-|T|\|_{\rm HS}\le\|S-T\|_{\rm HS}$ follows by summing $(|\lambda|-|\mu|)^2\le(\lambda-\mu)^2$ against the squared overlaps of the two eigenbases. Retaining just the upper left block of the absolute dilations gives
$$
         \|(MM^*)^{1/2}-(NN^*)^{1/2}\|_{\rm HS}^2
                                 \le 2\|M-N\|_{\rm HS}^2 .
$$
Apply to $U(X),U(Y)$, multiply by $D/2$ and average. Each translate has the same Dirichlet energy, proving (4). No matrix entry has to be differentiable at zero.

## 3. Restricted spectral count and trace

By (3), at most $sN_{\rm inv}(g)$ of the squared norm (2) can be in invariant energies below $g$. Thus
$$
            g(m-sN_{\rm inv}(g))\le 2\sum_i d_i .
$$
Taking all states of the chosen character through $a$ gives (1). For example at $a=g/4$ the bound is $2sN_{\rm inv}(g)$ even if the lowest invariant energies are merely small rather than exactly zero.

In fact let $\epsilon_i$ be the ordered invariant energies with repetitions, repeated **again** $s$ times each in the list $\tilde\epsilon_i$. Include the spectral subspace of $P=0$ at energy $D$ when necessary. From (2)–(3), filling the lowest energies first gives the stronger partial-sum inequality
$$
                    \sum_{i=1}^m\tilde\epsilon_i\le2\sum_{i=1}^m d_i .
                                                                    \tag{5}
$$
There are enough entries when the invariant space is finite dimensional since (2)–(3) already imply $m\le s\dim\mathcal H_{\rm inv}$. In particular for $0<g<D$,
$$
          \sum_{i\ {\rm in}\ \chi}(g-2d_i)_+
                    \le s\sum_{i\ {\rm invariant}}(g-\epsilon_i)_+,
                                                                    \tag{6}
$$
using eigenstates below $g/2$ on the left. This is a bound on a spectral sum, independent of any assumption on the moving gaps.

For a positive transfer eigenvalue $\lambda$ in Perron units the logarithmic energy is $E=-D\log\lambda$. Thus $D(1-e^{-E/D})\le E$, with the left side tending to $E$ at fixed $E$ as $D\to\infty$. If all but at most $R$ invariant states have logarithmic energy at least $G>0$, then for any fixed $a<G/2$ the number **at each momentum** with logarithmic energy at most $a$ is uniformly bounded for sufficiently large $D$. Use (1) with $g$ strictly between $2a$ and $G$. In the opposite direction, divergence of the count through $a$ along any momenta forces divergence in the fully invariant space below every $G>2a$.


## 4. Sharpness for Markov operators and exact finite tests

The constant two in (4)–(6) cannot be decreased for arbitrary symmetric positive Markov operators, even for the purpose of bounding multiplicity. On $n$ independent stationary uniform signs let each sign have one-step autocorrelation $u\in(0,1)$. The Walsh monomials of degree $k$ have eigenvalue $u^k$. Use only the symmetry that flips **all** signs and take that group also as $A$. There are $n$ odd states at linear energy $a=D(1-u)$, while the first nonconstant invariant level is $g=D(1-u^2)=(1+u)a$. The count strictly below $g$ in the invariants is one. A uniform threshold $a<g/c$ with $c<2$ would therefore permit arbitrarily many states in the odd character at fixed $u>c-1$. In logarithmic energies the ratio is exactly two. This example concerns the symmetry estimate, without Wilson plaquettes.

[Exact finite checks](scripts/wilson_invariant_multiplicity.py) · [Results](data/wilson_invariant_multiplicity.json). The tests split the signs into blocks, flipping each block separately and optionally including every permutation within each block. If $k_j$ coordinates of block $j$ enter a monomial, its character is given by $k_j\bmod 2$. There are $\prod_j\binom{n_j}{k_j}$ choices. With the permutations imposed the invariant part has just one orbit sum per list of even $k_j$. The program checks (5) at 36,564 prefixes in 66 finite models. On the invariant lists it also checks 1,062 Newton identities and 864 two-sided bounds for [the clock ratios](WILSON_INVARIANT_CUBE_TEST.md#3-a-finite-test-using-projected-partition-functions), all with integers after common scaling. These are reproducible tests of the bounds in examples.

[Lean scalar checks](UnifiedTheory/Audit/WilsonInvariantMultiplicity.lean) and [axiom list](scripts/CheckWilsonInvariantMultiplicity.lean) cover 14 finite identities and inequalities, including the spectral overlap calculation conditional on the eigenbasis expansion, the count after the energy and Bessel bounds and the threshold arithmetic. They leave the operator construction and limits to the mathematical argument.
