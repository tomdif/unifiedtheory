# Binary prediction on alternate strips

28 December 2026 · Conditional criterion for review · [One resolution](WILSON_FIXED_LEVEL_HEAT.md) · [Propagation proof](WILSON_STRIP_PROPAGATION.md)

## 1. A probability estimate with fixed relative loss

Use the common-coefficient, sampling and reconstruction inputs of [the sparse test](WILSON_FIXED_LEVEL_HEAT.md#1-the-sparse-test). Fix $0<\tau\le1/2$, let $\ell=\log(2P)$ and use
$$
      q=16\lceil 8192\tau^{-2}\ell\rceil,\qquad r=C_0\ell .
$$
Take $P$ sufficiently large that $q\le P/(16r)$. On that single physical cube read every other one of the $q$ disjoint level-zero strips of radius $r$, of center spacing $P/q$. Denote the even and odd lists by $U,V$. They have their **true joint marginal**. One may keep the full links in these strips or replace the links by labels of the fixed partition of §3.

Here is a sufficient **open estimate**. Put $\epsilon=P^{-132}$. For every event $E$ on $U$ with $\epsilon\le\Pr(E)\le1/2$ and every event $F$ on $V$ require
$$
      \boxed{\displaystyle
             \Pr(E\mathbin{\triangle} F)\ge\tau\Pr(E).}              \tag{1}
$$
For example at $\tau=1/4$ the error in any prediction of the rarer outcome must be at least one quarter of its probability. Equivalently, for $p(V)=\Pr(E\mid V)$, the left side minimized over $F$ equals $\mathbb E\min(p(V),1-p(V))$. No reverse test is needed. The desired bound would imply a selected physical gap of at least $1/(60P)$ by [the propagation argument](WILSON_STRIP_PROPAGATION.md).

Both the number of strips and the minimum mass in (1) are fixed before sending the mesh to zero. This is a condition uniform in the required reference and refinement family. The supply of events is large, including rare and collective properties of many strips. A calculation on a prescribed list of elementary Wilson loops does not establish (1).

## 2. The weak variance inequality

For an arbitrary pair $U,V$ on standard Borel spaces satisfying (1), let $U'$ be an independent draw given $V$, and set
$$
       \mathcal D(f)=\mathbb E\operatorname{Var}(f(U)\mid V)
                         =\tfrac12\mathbb E(f(U)-f(U'))^2 .
$$
Then for any real $|f|\le1$,
$$
 \boxed{\displaystyle
       \operatorname{Var}(f(U))\le 8\tau^{-2}\mathcal D(f)
                                                  +16\epsilon.}     \tag{2}
$$
Indeed for every event on $U$ of mass $a\le1/2$, its probability of disagreement on $U,U'$ is $\mathbb E\,2p(1-p)\ge\tau(a-\epsilon)$, since $2p(1-p)\ge\min(p,1-p)$. The subtraction covers events of mass below the cutoff.

Choose a median $b\in[-1,1]$ of $f(U)$. For $g=(f-b)_+$ or $(b-f)_+$ we have $\Pr(g>0)\le1/2$. Integrate the disagreement bound for $\{g^2>t\}$ from $0$ to $4$. With $x=\mathbb E g^2$ this gives
$$
   \tau(x-4\epsilon)
          \le\mathbb E|g(U)^2-g(U')^2|
          \le\sqrt{8x\,\mathcal D(g)}
          \le\tfrac12\tau x+4\mathcal D(g)/\tau .
$$
The second inequality is Cauchy–Schwarz applied to the difference times the sum. Thus $x\le8\epsilon+8\mathcal D(g)/\tau^2$. The two squared differences of the positive and negative parts sum to at most the squared difference of $f$ pointwise. Adding proves (2) by bounding variance by the mean squared deviation from $b$.

## 3. A finite version without a power loss in cell size

There is a choice of finite labels using only inverse-polynomial precision on the link coordinates. For the argument **regenerate** each link from independent Haar measure restricted to its label cell. The regenerated field has the correct label law. Its full joint density on the strips relative to the true one lies in $[e^{-a},e^a]$ where $a=C b_1 p d$ for $p$ retained links and per-link cell diameter $d$, by the [last noise estimate](WILSON_SLAB_PATCH_DISCRETIZATION.md#3-uniformity-with-respect-to-refinement). Choose $a\le\log 2$. Thus $d$ can be of order $1/p$ at fixed calendar. Here $p=O_\tau(P^3\log^2 P)$.

If (1) holds on the labels, (2) holds on the regenerated field with the same constants. More generally, for **any** two separate channels from $U,V$, (2) still holds on their outputs $X,Y$. Indeed put $g(U)=\mathbb E[f(X)\mid U]$ and $v=\mathbb E\operatorname{Var}(f(X)\mid U)$. Then
$$
  \operatorname{Var}(f(X))=v+\operatorname{Var}(g(U)),\qquad
  \mathbb E\operatorname{Var}(f(X)\mid Y)
                \ge v+\mathbb E\operatorname{Var}(g(U)\mid V).
$$
This follows from the Markov chain $X,U,V,Y$ and optimal prediction. The coefficient $8/\tau^2$ is at least one, proving the claim.

A bounded density ratio transfers the resulting weak inequality from regenerated to true strips. Each variance is the infimum of squared losses over constants or predictors, so in both directions a factor $e^a$ suffices. Hence on the true $U,V$ in either the original or the label formulation,
$$
       \operatorname{Var}(f(U))\le 32\tau^{-2}\mathcal D(f)
                                                 +32\epsilon .      \tag{3}
$$
The same bound holds after any two separate channels. The density ratio is used multiplicatively. Comparing the two laws by TV alone in this step would require much smaller cells.

The finite version is a question about a table of probabilities of two discrete records. No computation of these probabilities or uniform verification of their inequalities is provided here.
