# Localizing the information cost of an observed wall

28 December 2026 · Conditional independence lemma · [Finite segment](WILSON_FINITE_WALL_INFORMATION.md) · [Wilson boxes](WILSON_FIXED_WALL_PATCHES.md)

## 1. A local bound for either sign of the interaction

Use random variables with the conditional informations below finite. Let $X,Y$ be the two records and $W=(W_1,\ldots,W_N)$ an ordered list of other records. For each $i$ write $D_i=(W_1,\ldots,W_{i-1})$. Choose one of $X,Y$ as $A_i$ and call the other $B_i$, allowing a different choice at each $i$. Suppose $(A_i,D_i)$ can be partitioned into $(P_i,E_i)$ with some further record $O_i$ satisfying
$$
            W_i\ \perp\ (B_i,E_i)\ \mid\ (P_i,O_i).                \tag{1}
$$
Entries of $E_i$ or $B_i$ already contained in $O_i$ are permitted, with repeated coordinates identified. Then
$$
       \boxed{\displaystyle
        I(X;Y\mid W)\ \le\ I(X;Y)
                    +\sum_{i=1}^N I(W_i;O_i\mid P_i).}             \tag{2}
$$
In particular, neither the size nor the internal correlations of the exterior record $E_i$ have to be controlled. All information terms here use the original law.

Indeed, suppress subscripts for one increment. The two expansions of $I(A,W_i;B\mid D)$ give
$$
 \begin{aligned}
 I(A;B\mid D,W_i)-I(A;B\mid D)
   &= I(W_i;B\mid A,D)-I(W_i;B\mid D)\\
   &\le I(W_i;B\mid P,E)\\
   &\le I(W_i;B,E,O\mid P)=I(W_i;O\mid P).
 \end{aligned}
$$
The second inequality adds $I(W_i;E\mid P)$ and $I(W_i;O\mid P,E,B)$, both nonnegative. The last equality is (1). Summing gives (2). Even if a local estimate is very poor at a few indices, only the sum is relevant.

## 2. Use with a local Gibbs law

View link variables as vertices of the interaction graph, joining any two appearing in the same action term. Let a finite interior contain the current patch $W_i$ and let a surrounding set $O_i$ separate it from the graph exterior. Suppose at least one of the two endpoint records is entirely outside the interior. Use such a record for $B_i$. Choose $P_i$ as exactly those entries of $A_i,D_i$ inside, with the remaining entries put in $E_i$.

In a finite Gibbs law, including a subregion of a stationary Gibbs cylinder, the conditional density inside depends only on $O_i$. Fixing some further interior coordinates $P_i$ preserves the independence from the exterior, which proves (1). It is enough that the density in each finite region have this property. Neither a Gibbs uniqueness statement in the spatial infinite-volume limit nor a boundary mixing estimate has been assumed in (2).

The pin set $P_i$ is essential. For example let $W_i,O_i$ be independent uniform letters in a finite cyclic group of order $N$ and $P_i=W_i+O_i$. The unconditional information vanishes but $I(W_i;O_i\mid P_i)=\log N$. The phenomenon persists to arbitrary accuracy with strictly positive laws by mixing in a small uniform refreshment of $P_i$. This example concerns the information comparison alone, with no assertion about a Wilson action.
