# A discrete thermal ring with a large trace and almost independent bounded tests

28 December 2026 · Finite construction for review · [Covariance proof](WILSON_RANK_STEP_COVARIANCE.md) · [Refinement obstruction](WILSON_RANK_STEP_REFINEMENT.md) · [Proposed single-period test](WILSON_SLAB_PATCH_CRITERION.md)

## 1. Why consider this ring?

Removing the earlier observations from the [slab argument](WILSON_SLAB_PATCH_CRITERION.md) would give small covariance of separated bounded readings. Could one then infer a small thermal trace just by positivity and the transfer algebra on that period? The following example rules this out, even with *all* tests on the two arcs. It has no Wilson action and does not admit the requisite positive mesh refinement.

Let $q$ be a prime, $2\le m<d$ integers and $G$ the additive space of $d$ by $d$ matrices over $\mathbb F_q$. Start with the symmetric stochastic transfer $Q$ that adds $uv^\top$ with $u,v$ independent uniform $d$-vectors. Use counting measure. The ring law has period $2m$, with probability proportional to the cyclic product of transfer entries. Write $z(t)=\operatorname{Tr}Q^t$. Then
$$
  z(2m)\asymp q^{(d-m)^2},\qquad
  \sup_{|F|,|H|\le1}
    |\operatorname{Cov}(F(X_0,\ldots,X_{m-1}),
                       H(X_m,\ldots,X_{2m-1}))|
                 \le\frac{53}{q-1} .                              \tag{1}
$$
The constants are uniform in $m,d$ for $q\ge3$. The covariance proof is given [separately](WILSON_RANK_STEP_COVARIANCE.md). Shorter observations on the same two arcs are included by ignoring arguments. One can take $8\mid m$ and any of the [two pair placements](WILSON_TWO_CUT_PAIRS.md#1-the-test) with integer $g\ge1$. A strictly positive entrywise version of $Q$ also works.

## 2. Spectrum and size of the trace

Use the characters $\chi_T(x)=\exp(2\pi i\,\operatorname{tr}(T^\top x)/q)$ of $G$. Their eigenvalues are
$$
                 \mathbb E\chi_T(uv^\top)
                   =\Pr(Tv=0)=q^{-\operatorname{rank}T}.
$$
Thus the operator is positive definite and its Perron eigenvalue one is simple. Write $F_{d,j}=q^{dj}f_{d,j}$ for the count of full column rank $d$ by $j$ matrices and $H_j=q^{j^2}h_j$ for $|\mathrm{GL}_j(\mathbb F_q)|$. Then
$$
       f_{d,j}=\prod_{i=0}^{j-1}(1-q^{i-d}),
       \qquad h_j=f_{j,j},\qquad
       N_j=\frac{F_{d,j}^2}{H_j}.
$$
The first two counts follow by adding columns one at a time, and the number $N_j$ of rank $j$ matrices follows by factoring into $LR^\top$ and dividing by basis changes. All counts at $j=0$ are one. Put $r=1/(q-1)$. Then $1-r\le f_{d,j},h_j\le1$ by the geometric sum. Consequently
$$
 Z_*=\frac{z(2m)}{q^{(d-m)^2}}
   =\sum_{j=0}^d q^{-(j-(d-m))^2}\frac{f_{d,j}^2}{h_j}
           \in\left[(1-r)^2,\frac{1+2r}{1-r}\right].              \tag{2}
$$
The thermal counting probability concentrates on **one rank**, $j=d-m$, up to $O(1/q)$ mass. The vacuum probability can be tiny.

## 3. Counting typical paths

Let $p_t(x)$ be the mass of the sum of $t$ independent increments. The initial state $x=X_0$ is uniform and independent of the increments conditioned on their sum being zero. Write $l=m-1$ and
$$
    X_l=x+U,\qquad X_{2m-1}=x+A,\qquad
    X_m=x+A+V=x+U+B .
$$
The probability of $(U,V,A,B)$ subject to $V-U=B-A$ is
$$
       p_l(U)p_l(V)p_1(A)p_1(B)/p_{2m}(0),\qquad
                   p_{2m}(0)=q^{-d^2}z(2m).                      \tag{3}
$$
The minus signs from traversing two edges in reverse are absorbed by symmetry. Conditional on the four endpoints the two interiors are independent bridges depending only on their own two endpoints.

Generate independent uniform $d$ by $m$ matrices, with columns written
$$
       [L,c,e],\quad [R,b,f],\qquad
       C=LR^\top,\quad D=cb^\top,\quad E=ef^\top .
$$
Here $L,R$ have $m-2$ columns. Set
$$
 \begin{aligned}
    U&=C+D,\quad V=C+E,\quad X=[c,e],\quad Y=[-b,f],\\
    A&=-X\Pi Y^\top,\qquad B=X(1-\Pi)Y^\top ,
 \end{aligned}                                                     \tag{4}
$$
where $\Pi$ is an independent uniform **idempotent** of rank one on $\mathbb F_q^2$. Its image and kernel are any ordered pair of distinct lines. In particular $B-A=E-D$.

When both generating matrices have full column rank, $U,V$ have rank $l$, $A,B$ rank one, and the resulting tuple is uniform on its image. To check the count, the column spaces of $C,D,E$ are recovered as the pairwise intersections of those of $U,V,V-U$ in that order (using $(U,V),(U,V-U),(V,V-U)$). Their direct sums determine the column projections extracting $C,D$ from $U$ and $E$ from $V$. Independent basis changes give $H_{m-2}H_1^2$ factorizations. For each of these, $\Pi$ is uniquely recovered from $A$ since $X,Y$ have full column rank. A rescaling of the two column pairs just conjugates $\Pi$ by an invertible diagonal matrix. Thus the number of tuples is
$$
                  \frac{F_{d,m}^2}{H_{m-2}H_1^2}
                        \cdot\frac{H_2}{H_1^2}.
$$

At rank $j$, $p_j=H_j q^{-2dj}$ by the same basis count, since the sum of $j$ increments is a product of two random rectangular matrices. Hence (3) is constant on these tuples, giving them total mass
$$
      \frac{f_{d,m}^2 h_{m-1}^2 h_2}{h_{m-2}h_1^2 Z_*}
                        \ge\frac{(1-r)^6}{1+2r}\ge1-8r.            \tag{5}
$$
Under (4) full column ranks hold with probability at least $(1-r)^2$. The two laws therefore contain a common subprobability of mass at least $1-8r$ (use the uniform image law). The **unconditioned** experiment (4), with uniform independent $x$, is within TV $8r$ of the four actual endpoints. Keeping the unconditioned matrices in the next step avoids any conditional counting errors.

## 4. Strictly positive entries

For $0<\theta\le 1/(2mq)$ replace $Q$ by $(1-\theta)Q+\theta J$, with $J$ the uniform restart kernel. This has strictly positive entries, a simple Perron value one and all eigenvalues positive. The new trace at $2m$ is
$$
             1+(1-\theta)^{2m}(z(2m)-1).
$$
A cyclic word with at least one restart has trace one since $JQ=QJ=J$. The probability of such a word after normalization is at most $2m\theta\le1/q$. The remaining word gives the original ring law. Thus (1) holds with $59$ in place of $53$, by TV comparison of one joint and two marginal expectations. The large-trace conclusion is unchanged.
