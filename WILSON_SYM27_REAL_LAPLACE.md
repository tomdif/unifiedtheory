# Real fluctuation integrals at arbitrary fixed order

23 December 2026 · Research proof for review · [Stationary and rough comparison](WILSON_SYM27_BLENDED.md) · [Fixed-depth integral](WILSON_SYM27_INTEGRAL.md) · [One-loop terms](WILSON_SYM27_ONE_LOOP.md)

## 1. A local Laplace estimate

The aim here is to keep the bulk normalization through a prescribed number of inverse powers of $b$. The argument uses integration by parts on a real, small fluctuation region. Its constants can depend on the order. It applies on subsets with holes, and permits fields outside the subset to be frozen at their stationary values. Excursions outside the small region must be estimated separately.

Let $X$ have $n$ real coordinates, grouped into vectors of uniformly bounded dimension (three for a free link). Each coordinate has a site in a rectangular lattice torus, with a bounded number of coordinates per site. Delete any subset of the vectors if desired. Distances below are distances in the original torus, allowing distance zero for distinct coordinates. We use that the number of indices within distance $a$ is bounded by a fixed polynomial in $1+a$. Write $\mathcal D_r$ for the product of open balls of radius $r$ in the vectors. Use real functions $F,G$ on $\mathcal D_{3r}$, with
$$
  F(0)=0,\quad F'(0)=0,\quad H=F''(0)\succeq h I,\quad G(0)=0,
                            \qquad h>0 .
$$
For a prescribed integer $P\ge1$ assume sufficient smoothness and the bounds
$$
 \sup_{i_1}\sum_{i_2,\ldots,i_d}
       e^{s\,\mathrm{diam}(i_1,\ldots,i_d)}
       \sup_{\mathcal D_{3r}}|\partial_{i_1}\cdots\partial_{i_d} L|
                        \le C_d                                      \tag{1}
$$
for $L=F,G$, through order $2P+4$. For $F$ one can start at $d=2$, for $G$ at $d=1$. All constants are uniform in the number of coordinates. A site-dependent perturbation of $H$ will be allowed as long as these assumptions hold uniformly. Take a sufficiently small **fixed** $r>0$ and sufficiently large $b$ in terms of the bounds. Then
$$
 \begin{aligned}
 -\log\int_{\mathcal D_r} e^{-bF(X)-G(X)}\,dX
      &=\frac n2\log\frac b{2\pi}+\frac12\log\det H
                  +\sum_{l=1}^{P-1} b^{-l} Q_l(F,G)+O_P(n b^{-P}).
 \end{aligned}                                                       \tag{2}
$$
Lebesgue measure is used here. Haar constants must be included when applying the result on links. The error does not require $n b^{-P}$ to be small.

With $t=b^{-1/2}$, define for $a\ge1$ the polynomial
$$
      P_a(Y)=\frac{F^{(a+2)}(0)[Y^{a+2}]}{(a+2)!}
                       +\frac{G^{(a)}(0)[Y^a]}{a!}.
$$
Here the bracket is repeated multilinear evaluation. $Q_l$ is exactly the coefficient of $t^{2l}$ in the formal series
$$
      -\log\mathbb E_H\exp\left(-\sum_{a\ge1}t^a P_a(Y)\right),        \tag{3}
$$
with centered real Gaussian covariance $H^{-1}$. Truncate all series at the desired degree. In particular
$$
                  Q_1=\mathbb E_H P_2-\tfrac12\mathbb E_H P_1^2 .
$$
The coefficients have size $O_l(n)$ with the stronger locality in §5. One may take $G$ to depend on $b$ in a bounded set satisfying (1), evaluating the coefficients at that $G$ for each $b$. If $G$ is a polynomial in $b^{-1}$ with bounded coefficients one can collect powers again, discarding terms of degree at least $P$ at the same error.

## 2. A real extension and moments independent of volume

We record why the high-dimensional tails may be treated locally. For each vector separately take a smooth map $S$ equal to the identity up to radius $r$, equal to zero beyond $2r$ and given by a radial cutoff times the vector in between. Use a fixed scaled cutoff with derivatives of order $d$ bounded by $C_d r^{1-d}$. Put
$$
 \mathcal F(X)=\tfrac12 X^T H X+F(SX)-\tfrac12 (SX)^T H(SX),
                   \qquad \mathcal G(X)=G(SX).
$$
Here $SX$ denotes the product map. For $\mathcal F-\tfrac12 X^T H X$, second derivatives have absolute row sums at most $C r$ on all of real space. Indeed the remainder before composition has second and first derivatives of size $O(r)$ in row sums and $O(r^2)$ per coordinate by (1) and Taylor's formula. The second derivative of the cutoff costs $O(1/r)$ only within one vector. For all fixed higher orders the extended bounds (1) hold with constants allowed to depend on $r$. The derivatives of $\mathcal G$ have the analogous fixed bounds. These statements also hold if some vector groups have only a single coordinate.

The inverse $C=H^{-1}$ has a uniform exponential row sum. In detail, conjugating $H$ by the diagonal weights $\exp(\nu\,\mathrm{dist}(i,i_0))$ changes its operator norm by at most $C'\nu$ in the sense of the norm of the difference, by (1), symmetry and the row and column sum bound. For small $\nu$ the conjugated inverse has norm at most $2/h$ by a Neumann series. Taking $i_0$ to be the column site proves the entry bound. Summing at a smaller exponent proves the row bound.

Change variables $X=tY$. On all of $\mathbb R^n$ use the interpolating probability density proportional to
$$
  \exp[-\Psi_u(Y)],\quad
  \Psi_u(Y)=\tfrac12 Y^T H Y+u R_t(Y),\qquad
  R_t=t^{-2}\mathcal F(tY)-\tfrac12 Y^T H Y+\mathcal G(tY),
                         \qquad 0\le u\le1.
$$
The real Hessian is bounded below by $hI/2$ after reducing $r$ and then $t$. All integrations by parts with polynomials are justified for each finite $n$. The gradient at zero has entries $O(t)$. The absolute row sums of $\partial^2 R_t$ are at most $C r+C_r t^2$. Here and below we use sums of entrywise suprema, so these estimates also apply to random arguments.

Write $\mathbb E_u$ for this expectation and $M_p=\max_i\|Y_i\|_{L^{2p}}$ for $p\ge1$. Integration by parts gives, for polynomials $D$,
$$
    \mathbb E_u Y_i D
     =\sum_j C_{ij}\mathbb E_u
              \left(\partial_j D-u D\,\partial_j R_t\right).          \tag{4}
$$
Use $D=Y_i^{2p-1}$ at a maximizing $i$. Hölder and the row bounds give
$$
   M_p^{2p}\le (2p-1)\|C\|_{\rm op} M_p^{2p-2}
      + \|C\|_{\rm row} M_p^{2p-1}
                 \left(C_r t+(C r+C_r t^2)M_p\right).
$$
The last coefficient after multiplication by the inverse row bound can be made at most $1/2$, uniformly in $p$. Division yields $M_p\le C_*\sqrt p$. The moment series (or integer Markov bounds) therefore gives
$$
          \sup_{i,u}\mathbb E_u e^{c_* |Y_i|^2}\le C_*.               \tag{5}
$$
The same holds for each bounded-dimensional vector with adjusted constants. This gives scale-independent moment bounds without taking a union over the lattice.

## 3. Cost of the restriction to a product of balls

Write $B=r/t$ and suppose $B\ge1$. In scaled variables compress each Euclidean vector radially by the increasing function
$$
       f_B(a)=
       \begin{cases}
           a,&0\le a\le B/2,\\
           B-\tfrac B2 e^{-2(a-B/2)/B},&a>B/2.
       \end{cases}
$$
This gives a one-to-one continuously differentiable map $J$ onto $\mathcal D_B$, with positive Jacobian. On a vector of dimension $d$ the determinant is $f_B'(a)(f_B(a)/a)^{d-1}$. Its negative logarithm is at most $C_d(1+a)\mathbf1_{a>B/2}$ by the displayed formula. The displacement is at most $a\mathbf1_{a>B/2}$. By (5) the expectation of the negative log Jacobian is $O(n e^{-c b})$ at $u=1$. Along the straight segment from $Y$ to $JY$ each component of each vector has magnitude at most its original magnitude. The row bounds on the Hessian and the bound on the gradient at zero give a uniform second moment for each component of $\nabla\Psi_1$ all along the segment. Cauchy–Schwarz and (5) show that the expectation of $|\Psi_1(JY)-\Psi_1(Y)|$ is also $O(n e^{-c b})$.

Change variables and apply Jensen under the unrestricted interpolating measure:
$$
 0\ \ge\
 \log\frac{\int_{\mathcal D_B} e^{-\Psi_1}}{\int_{\mathbb R^n} e^{-\Psi_1}}
   =\log\mathbb E_1\exp\{\Psi_1(Y)-\Psi_1(JY)+\log\det J'(Y)\}
        \ \ge\ -C n e^{-c b}.                                       \tag{6}
$$
In particular there is no loss from dividing by a lower estimate on the probability that *all* coordinates are small. The extension equals the desired action throughout the restricted region.


## 4. Computing the logarithm without an extensive Taylor parameter

The difference between the two unrestricted negative log integrals at $u=1,0$ equals $\int_0^1\mathbb E_u R_t\,du$. We expand **one local monomial at a time** using (4).

For $L=2P-1$, Taylor expansion at zero gives
$$
 \begin{split}
  R_t(Y)&=\sum_{a=1}^{L}t^a P_a(Y)+\mathcal E(Y),\\
  \partial_j R_t(Y)&=\sum_{a=1}^{L}t^a\partial_j P_a(Y)+\mathcal E_j(Y).
 \end{split}
$$
Uniformly for $u\in[0,1]$ the absolute expectation of the first remainder is at most $C n t^{L+1}$, and that of $D\mathcal E_j$ at most $C_{\deg D}t^{L+1}$ for any single coordinate monomial $D$ with coefficient one. Indeed use the integral Taylor remainder on the entire segment from zero, (1) for the extended functions and Hölder with (5) on each product. The factors $t^{-2}$ require two additional derivatives of $\mathcal F$. There is a single unconstrained anchor for the first expansion, while $j$ fixes the anchor in the second. The sum of the absolute coefficients in $\partial_j P_a$ is uniformly bounded.

For a monomial of positive degree put one factor $Y_i$ on the left of (4), using the remaining monomial for $D$. The first term on the right lowers the degree by two. In the remaining terms replace $\partial_j R_t$ by the expansion up to the remaining order. Every such term spends at least one power of $t$, increases the degree by at most $a$ when spending $a$, and has total absolute coefficient bounded uniformly after summing $j$. At remaining order zero the derivative of the remainder action is $O(t)$ in any fixed moment against the other factors. Stop at constants. This recursion terminates at any fixed order, since the pair (remaining order, degree) decreases lexicographically with bounded degree at finite order. The error is uniform in the coordinate labels and $u$. Applied to the first expansion, whose absolute coefficient sum at each order is at most $C n$, it gives $\mathbb E_u R_t$ through degree $2P-1$ with error $O_P(n t^{2P})$.

For each finite dimension the same recursion holds formally for Gaussian polynomial expectations weighted by $\exp(-u\sum_{a\ge1}t^a P_a)$ divided by their formal normalizer. This is Gaussian integration by parts on each coefficient, and a constant has the same normalized expectation in both procedures. Induction through the recursion therefore identifies every computed coefficient. Integrate in $u$ to obtain (3). The transformation $(t,Y)\mapsto(-t,-Y)$ leaves all the polynomials with their powers of $t$ invariant, so only even orders survive. The unrestricted Gaussian integral at zero and (6) give (2).

This use of finite-order expansion does not bound the Taylor series of an extensive exponential uniformly in dimension. Taking an absolute error estimate directly on that exponential would generally cost powers of the volume.

## 5. Locality and changes in the input data

The coefficients in (3) are finite sums of connected contractions. To see this directly, expand the exponential with labeled vertices $P_a$ and pair Gaussian slots by the moment formula. Connected components of a pairing have disjoint labels and factorize after summing their slots. The exponential generating function for arbitrary components is the exponential of the one for connected components, by distributing labels with the multinomial count. Taking the formal log selects connected contractions with the indicated sign. The number of vertices, slots and diagrams is bounded in terms of $l$ alone.

Each vertex weight has the exponential sum in (1) with any one of its indices fixed. Each edge $C_{ij}$ has a uniform exponential row and column sum. Starting with any one index fixed, traverse a spanning tree of the diagram. Bound unused edges by their entry suprema. This sums the absolute value with a uniform bound depending only on $l$. There is also an exponential weight in the diameter of all sites of the diagram, since it is no larger than the sum of the vertex diameters and tree edge lengths. Without a fixed index this gives $O_l(n)$. Differentiating one specified vertex or changing any one factor is estimated by starting the tree there.

Here are quantitative comparison rules. Pad missing coordinates with isolated variables having identity Hessian and no other interactions, including no gradient. Count the missing Gaussian powers of $2\pi/b$ separately in (2). For two sets of data satisfying the same bounds let $D_0$ bound the sum of the absolute differences of their Hessian entries and of their other Taylor arrays through the orders used in (3), with all indices summed. Then
$$
       |\log\det H-\log\det\widetilde H|
           + \sum_{l=1}^{P-1}|Q_l-\widetilde Q_l|\le C_P D_0.          \tag{7}
$$
For the logarithm integrate the inverse along the segment of positive Hessians. The entry supremum of that inverse is at most $1/\min(h,1)$. For the graphs telescope the changes, using
$C-\widetilde C=C(\widetilde H-H)\widetilde C$
for each changed edge. The sum of absolute values of this edge difference is at most $C' D_0$ by the row and column bounds. For each changed vertex or edge sum all other factors with its indices fixed, then sum that difference. The same proof gives $O(l_0)$ for removing $l_0$ coordinates from a uniformly positive array and setting those variables to zero, since the missing Taylor arrays have at least one removed index.

There is a local version even when a comparison field regular everywhere is unavailable. Assign each graph to one of its slots at a lattice site, with a fixed convention for its labels. In the log determinant use the diagonal densities of
$$
      \log H=\int_0^1 (I+t(H-I))^{-1}(H-I)\,dt .
$$
Assume the two domains agree on a ball of radius $L$ around the anchor and that Taylor data in its middle half agree up to an error $C e^{-\sigma L}$ in the sums (1) restricted to those indices. The anchored densities then differ by $C_P e^{-\sigma' L}$ for some $\sigma'>0$. Indeed a graph leaving the middle quarter is exponentially small by the diameter estimate. For the inverse use the resolvent identity between the two matrices padded on their common union, taking identity on unused indices. A change outside the middle half connecting to inner indices costs an exponential by the inverse tails, or by (1) on an entry crossing the intervening distance. The same argument applies uniformly to the segment in the log formula. Polynomial factors from the number of inner indices can be absorbed in a smaller exponent. When comparing different periods one can first restrict both operators to a common embedded ball by the same identity, then compare the restricted operators. For infinite domains the anchored graph sums converge absolutely and the diagonal integral of the bounded positive operator defines the same density. These arguments do not assign a determinant to the infinite operator.

Consequently, if near each exterior anchor the data coincide up to the stated tails with a regular completion to distance proportional to its distance from a set $D$ of exceptional cells, the summed coefficient mismatch is at most $C_P|D|$, plus $C_P n e^{-c m}$ if comparisons with the cover are stopped at a fixed fraction of the shortest period $m$. This uses the summability of the exponential against polynomial ball growth. The comparison can use a different regular completion for every anchor.

## 6. Two uses and a restriction

For a small uniform tube about a stationary solution in cell tree coordinates, $F$ is the action minus its stationary value, and $G$ includes all higher corrections minus their constants and minus the log of the Haar Jacobian. In three exponential coordinates the Haar density is $(2\pi^2)^{-1}(\sin |X|/|X|)^2$. The constant belongs outside (2), the smooth log belongs in $G$. All fixed derivative bounds in (1) follow for a convergent path expansion with spare length and insertion weights by marking the differentiated slots.

A change $- \sum_h z_h |X_h|^2$ in $F$, with $z_h\ge0$ of sufficiently small supremum, changes the terms in (2) apart from the Gaussian power and the error by at most $C_P\sum z_h$, by (7). This permits an extensive fluctuation integral with a small local quadratic allowance near cuts.

Equation (2) controls a *logarithm* at any fixed order. The constants in it are not estimates on growth with $P$. An error $O(n b^{-P})$ can be small on any prescribed polynomial family by choosing the order first. It is unsuitable by itself for lattices with $n$ exponential in $b$. The estimates here require a positive Hessian on the variables being integrated and do not apply to the unpinned infrared modes of the original Wilson action.

