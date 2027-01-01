# Finding a common update radius on a finite list of evolutions

27 December 2026 (New York) · Finite proof for review · [Two-sided comparison](WILSON_POSTERIOR_DISSIPATION.md) · [Mass application](WILSON_PADDED_CUBE_CRITERION.md)

## 1. A bound independent of Hilbert space dimension

Let $J$ be a finite set of indices. For each $i\in J$ suppose we have orthogonal projections in a nested list
$$
         D_{i,1}^-\le D_{i,1}^+\le D_{i,2}^-\le D_{i,2}^+
                 \le\cdots\le D_{i,Q}^+ .
$$
Write $P_{i,j}=1-D_{i,j}^+$, $G_{i,j}=D_{i,j}^+-D_{i,j}^-$. Then the $G_{i,j}$ are pairwise orthogonal for fixed $i$. Different $i$ need not commute. Let $v$ range over $b$ given vectors of norms at most one.

For positive integer $l$ and $0<\eta<1$ there is an explicit $Q_*(b,|J|,l,\eta)$ such that at all but at most $Q_*$ choices of $j$,
$$
       \|G_{i,j} W_j v\|\le\eta
   \quad(i\in J,\ |W|\le l,\ v\text{ in the given list}).          \tag{1}
$$
Here $W_j$ uses the **same** $j$ in every factor of a word in the $P_{i,j}$, including the empty word. For instance take
$$
    Q_*=\frac{4 b|J|}{\eta^2}
            \sum_{q=0}^l
                   \left[|J|\left(1+4l^2/\eta^2\right)\right]^q .
                                                                    \tag{2}
$$
No precompactness or convergence of the underlying observables is assumed.

Indeed for any fixed $u$ of norm at most one the list $P_{i,j}u$ in decreasing projection order has a net of radius $\rho=\eta/(2l)$ and size at most $1+1/\rho^2$. Start at the first entry and move to the first later entry farther than $\rho$ from the last choice. Differences between successive choices are orthogonal and their squared norms sum to at most one. All selected points have norm at most one. Inductively for a fixed word of length $q$, the vectors $W_jv$ have a net of radius $q\rho$ with at most $(1+1/\rho^2)^q$ points of norm at most one. At each extension use contraction for the earlier error and take the union of the new nets at the old centers. For each net point $u$ at most $4/\eta^2$ indices have $\|G_{i,j}u\|>\eta/2$ by orthogonality. Take the union over all words, initial vectors, sites and centers. This proves (1)–(2).

## 2. Two heat times at once

For a subset $I$ of $J$ put $K_{I,j}=\sum_{i\in I}D_{i,j}^+$. Fix finite $T,U$. On the same good list of $j$ in (1) one has
$$
    \|G_{i,j} e^{-uK_{B,j}} e^{-tK_{A,j}}v\|\le2\eta
       \quad(0\le u\le U,\ 0\le t\le T,\ A,B\subseteq J)           \tag{3}
$$
if $l$ is chosen sufficiently large. Each exponential is an average of words by its Poisson series. The total length is dominated by a Poisson variable with mean $|J|(U+T)$, so for example $l>|J|(U+T)/\eta$ suffices by Markov's inequality. On the complement of the tail apply (1), and on the tail use contraction. The same index works simultaneously for both time parameters, all subsets and the full initial list. For initial vectors bounded by $H$ in norm the bound is multiplied by $H$.

With conditional projections, the sup norm bounds are preserved as well. For a fixed finite problem the number of required radii can be extremely large. Only existence of arbitrary finite lists will enter the limiting application.

## 3. Local heat makes the required weighted comparison

Fix $j$ and $B$, abbreviate $K=K_{B,j}$ and $K'=\sum_{i\in B}c_i D_{i,j}^+$ with $0\le c_i\le c$. Let $\|h\|\le H$ and $h_u=e^{-uK}h$. Suppose only along this trajectory that
$$
           \|K h_u\|^2\ge\gamma E(u)-d,\quad
           E(u)=\langle h_u,K h_u\rangle,\quad 0\le u\le U,
                                                                    \tag{4}
$$
where $\gamma>0,d\ge0$. Then for each $a>0$,
$$
 \begin{aligned}
 \|K'h\|^2\ge{}&2a\langle h,K'h\rangle
                       -\frac{a^2}{\gamma}E(0)\\
               &-2ac\sqrt{E(0)}
                      \left(e^{-\gamma U}\sqrt{E(0)}
                                    +\sqrt{d/\gamma}\right)
                      -2 a^2 d U/\gamma .                          \tag{5}
 \end{aligned}
$$
Indeed $E'(u)=-2\|K h_u\|^2$ gives $E(u)\le e^{-2\gamma u} E(0)+d/\gamma$. Set $y=h-h_U$. The spectral inequality $(1-e^{-Ux})^2\le 1-e^{-2Ux}$ at $x\ge0$ gives
$$
        \|y\|^2\le\|h\|^2-\|h_U\|^2
                =2\int_0^U E(u)\,du\le E(0)/\gamma+2dU/\gamma .
$$
Also $|\langle K'h,h_U\rangle|\le c\sqrt{E(0) E(U)}$. Use $\|K'h-a y\|^2\ge0$. This proves (5).

In particular the two errors on the last line can be made smaller than any fixed tolerance by first taking $U$ large, then $d$ small, since $E(0)\le |B|H^2$. For $h=e^{-tK_{A,j}}v$ the estimate (3) controls the collar errors in [the transfer inequality (2)](WILSON_POSTERIOR_DISSIPATION.md#2-from-a-squared-norm-on-one-grid-to-the-other) for **every** $h_u$ needed in (4). Thus one gets the weighted lower bound on the selected evolutions without assuming an operator inequality on the other fine-field readings at the chosen radius.
