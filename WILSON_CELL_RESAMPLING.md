# Removing disjoint balls from a family of 24-cell updates

29 December 2026 · Finite inequalities for review · [Local test](WILSON_CELL_RESPONSE.md) · [Physical consequence](WILSON_CELL_PROPAGATION.md) · [Status](WILSON_MASS_GAP_PROGRESS.md)

The goal is to update entire regions of fixed physical diameter. A conditional expectation handles the regions between them. The estimate below has the same coefficient as for an interaction graph having just the 24 shortest vectors, although the marginal on which the dynamics runs has longer interactions.

## 1. A cover

Work first in normalized coordinates with four equal, large even integer periods. Write
$$
  \Lambda=D_4=\{x\in\mathbb Z^4:\ \sum x_i\ \text{even}\},\qquad
  \mathcal B=(\mathbb Z^4\setminus\Lambda)
              \cup(\mathbb Z^4+\tfrac12\mathbf1).
$$
Take centers modulo the periods. The 24 roots are the signed permutations of $(1,1,0,0)$. Use outgoing links at the sites in these closed regions, with $m=63/64$,
$$
  A_i=i+\{x:|x|_\infty\le m,\ |x|_1\le 2m\},\quad i\in\Lambda,
   \qquad B_j=\{x:|x-j|_2\le1/4\},\quad j\in\mathcal B .
$$
A common offset is arbitrary. The following facts hold on any sufficiently fine mesh.

* No plaquette sees two distinct $B$'s, since their centers are at least one apart.
* Two different $A$'s can meet a common plaquette only at root displacement. All longer displacements have maximum norm at least two or 1-norm at least four, giving a positive margin by $m<1$.
* An $A$ and a $B$ can meet a common plaquette only at center distance one. A longer displacement to an odd integer site has 1-norm at least three, while the 1-norm radius of a ball is at most $1/2$. A longer displacement to a half-integer site has maximum norm at least $3/2$.
* Write $N_j=\{i\in\Lambda: |i-j|=1\}$. Each $N_j$ about $j$ consists of four orthogonal antipodal pairs of unit vectors. For the half-integer case these are the sixteen sign choices divided by two with one prescribed parity of minus signs. There are eight such choices, with nonopposite distinct vectors differing at exactly two coordinates. Conversely each $i$ has 24 possible $B$ neighbors.

Every Euclidean ball of radius $1/32$ lies in one of the regions. To check it, subtract the nearest $i\in\Lambda$ from its center. The displacement $x$ has $|x_k|+|x_l|\le1$ for distinct coordinates by comparison with the roots. Put $\epsilon=3/64$. If $|x|_\infty\le1-\epsilon$ and $|x|_1\le2-2\epsilon$, use $A_i$. If some $|x_k|>1-\epsilon$, the center is within $2\epsilon$ of the corresponding odd integer neighbor. Otherwise, if $|x|_1>2-2\epsilon$, each absolute coordinate exceeds $1/2-2\epsilon$ since the other three sum to at most $3/2$. Each is also below $1/2+\epsilon$ since the other three are at most one minus that coordinate in absolute value. The center is within $4\epsilon$ of a half-integer site. In both exceptional cases add $1/32$ to the distance and use the ball of radius $1/4$.

## 2. An operator on the remaining variables

Take the original Wilson probability, or any positive probability with the same plaquette factorization. Let $Q_i$ be identity minus conditional expectation omitting $A_i$ and $R_j$ the corresponding projection for $B_j$. The $R_j$ commute by conditional independence. Write
$$
  \Pi=\prod_j(1-R_j),\qquad \mathcal H=\operatorname{ran}\Pi,\qquad
  T_i=\Pi Q_i\Pi\big|_{\mathcal H},\qquad H=\sum_i T_i.
$$
Thus $\mathcal H$ consists of readings ignoring the balls. Throughout, use the marginal on the remaining links, or identify it isometrically with $\mathcal H$ inside the full space. The $T_i$ are positive contractions, and $1-T_i$ are reversible Markov operators there. For $h\in\mathcal H$ the cost
$$
            E_i(h)=\langle h,T_i h\rangle=\|Q_i h\|^2                \tag{1}
$$
uses the **original** law. In particular the portion of a ball lying outside $A_i$ stays pinned during this conditional update. Taking a full conditional expectation on the reduced set of variables could change the cost.

Let $q_i=Q_i h$. Use the mutually orthogonal projections
$$
  \Pi_S=\prod_{j\in S} R_j\prod_{j\notin S}(1-R_j).
$$
Their sum is identity and $\Pi_\varnothing=\Pi$. For any $j\in S$,
$$
                  \Pi_S q_i=0\quad\text{unless }i\in N_j .         \tag{2}
$$
Indeed $R_j$ commutes with $Q_i$ outside $N_j$ and kills $h$. Also $\langle q_i,q_k\rangle=\|Q_i Q_k h\|^2\ge0$ whenever $i,k$ are distinct and their difference is not a root.

## 3. The sum of squared local actions

Use a nonzero, nonnegative, finitely supported profile $p$ on $\Lambda$. Take periods much larger than the support diameter, so the autocorrelation
$$
          C(v)=\sum_x p(x)p(x+v)
$$
can be treated on the infinite lattice with no ambiguity on its support. Suppose $C(0)=M$, $C(u)=C_*$ independent of the root $u$, $C(v)\le C_*$ for all $v\ne0$, and $C(d)=C_2$ for every displacement of Euclidean length two. Put
$$
   A_z^p=\sum_i p(i-z)T_i,\quad z\in\Lambda,\qquad a_0=M-C_*.
$$
Then for every $h\in\mathcal H$,
$$
 \boxed{\displaystyle
   \sum_z\|A_z^p h\|^2\le C_*\|Hh\|^2+a_0\langle h,Hh\rangle .}       \tag{3}
$$

First replace $T_i h$ by $q_i$. Expanding by pairs proves
$$
   \sum_z\left\|\sum_i p(i-z)q_i\right\|^2
       \le C_*\left\|\sum_i q_i\right\|^2+a_0\sum_i E_i(h)
$$
by the sign in §2. We can subtract off all the nonempty $S$ on both sides without changing the diagonal cost. In fact for $j\in S$ and $v_i=\Pi_S q_i$ it suffices to show
$$
   \sum_z\left\|\sum_{i\in N_j} p(i-z)v_i\right\|^2
                            \ge C_*\left\|\sum_{i\in N_j}v_i\right\|^2. \tag{4}
$$
The eight-by-eight Gram matrix on this set has diagonal $M$, entries $C_*$ between distinct nonopposites and entries $C(d)$ at each opposite pair. For any two opposite pairs take their oriented unit vectors $u,w$ from $j$. Then $r=u+w$ and $s=u-w$ are roots and
$$
  0\le \|(1-\tau_r)(1-\tau_s)p\|^2
          =4M-8 C_*+2 C(2u)+2 C(2w).
$$
Thus $M+C_2-2 C_*\ge0$. Subtract the matrix with all entries $C_*$ from the Gram matrix. The result consists of four blocks with diagonal $M-C_*$ and off-diagonal $C(2u)-C_*$. Each is positive semidefinite by this last inequality and $C(2u)\le M$. This proves (4) and (3).

## 4. Profile symmetry

In (3) one can replace the common opposite value by the four inequalities $M+C(2u)\ge2 C_*$ for the neighbors of each ball. The mixed difference formula by itself bounds a pair average when values differ. In our application signed coordinate permutations and the orthogonal matrix with rows
$$
   \tfrac12(1,1,1,1),\quad \tfrac12(1,1,-1,-1),\quad
   \tfrac12(1,-1,1,-1),\quad \tfrac12(1,-1,-1,1)
$$
preserve the profile. The matrix is an involution preserving $\Lambda$ (the outputs are integral and their sum is twice the first input). It sends an axial displacement of length two to four signed ones. Thus the condition holds exactly. The next note constructs [finite profiles and the resulting constants](WILSON_CELL_RESPONSE.md#1-exit-times).

[Replay](scripts/wilson_cell_response_checks.py) · [Data](data/wilson_cell_response_checks.json) · [Selected algebra in Lean](UnifiedTheory/Audit/WilsonCellResponseBounds.lean)

