# From a squared gradient to a first absolute moment

27 December 2026 (New York) · Proof for review · [The cut update](WILSON_FOUR_CUT_ANGLES.md) · [Application](WILSON_FOUR_CUT_ALLOWANCE.md)

## 1. A smoothing inequality

Let $P$ be any reversible Markov operator on a probability space. Use $\mathcal E(g)=\langle g,(1-P)g\rangle$. Suppose for a positive integer $T$ that
$$
             \mathcal E(P^T g)\le \eta
                         \qquad(\text{all real }|g|\le1) .         \tag{1}
$$
Set $Q=P^{2T}$ and $h=Q f$ for one fixed real $|f|\le1$. For a stationary transition $(X,Y)$ of $P$ and any integer $k\ge1$ we have
$$
 \boxed{\displaystyle
           \mathbb E|h(X)-h(Y)|
                         \le 4\cdot2^{-k}+50kT\eta .}              \tag{2}
$$
Cauchy–Schwarz with the squared gradient alone would give $\sqrt{2\eta}$. The key here is that the same smoothing hypothesis holds for all bounded functions, even discontinuous decisions. Neither a lower bound on atom probabilities nor a bound on the number of states is used.

For bounded real tests with absolute value at most one, reversibility gives
$$
                |\langle v,(1-P)Q g\rangle|
                   =|\langle P^T v,(1-P)P^T g\rangle|\le \eta .
$$
This uses Schwarz on the differences over a stationary transition. Thus $\|(1-P)Qg\|_1\le\eta$ and
$$
                 \|(1-Q)Qg\|_1\le 2T\eta .
$$
Also $\mathcal E(Qg)\le\eta$ by applying (1) to $P^T g$. For $u=Q g$ the identity
$$
   (1-P)(hu)=h(1-P)u+u(1-P)h
       -\mathbb E[(h(Y)-h(X))(u(Y)-u(X))\mid X]
$$
shows $\|(1-P)(hu)\|_1\le4\eta$. Indeed the last term costs at most $2\sqrt{\mathcal E(h)\mathcal E(u)}$. Hence $\|(1-Q)(hu)\|_1\le 8T\eta$.

## 2. Products with an arbitrary decision

Let $R=P^n$ where $n=2T$ or $2T+1$, and retain $h=Q f$. For $|g|\le1$ we claim
$$
                         \|R(gh)-h Rg\|_1\le 8n\eta.               \tag{3}
$$
For real $|v|\le1$ the pairing on the left before absolute values is
$$
              \langle g,h Rv\rangle-\langle v,h Rg\rangle .
$$
Each term differs from $\langle Rg,h Rv\rangle$ by at most $4n\eta$. For example the cost in the first term is bounded by $\|(1-R)(h Rv)\|_1$. Since $Rv=Q(P^{n-2T}v)$ the product estimate above applies, summed over $n$ steps. Use the same estimate in the second term and commute multiplication to see that both comparison terms coincide.

For a stationary transition $(X,Z)$ of $R=Q$ or $R=PQ$, (3) gives
$$
     |\mathbb E[v(X)g(Z)(h(Z)-h(X))]|\le 24T\eta .                \tag{4}
$$
To use a sign depending on both endpoints, partition $[-1,1]$ into $2^k$ consecutive equal intervals, assigning boundary points consistently. Give each interval its binary index of length $k$, starting at zero. At each bit $j$ take $\sigma_j$ equal to $1$ for a one and $-1$ for a zero. The sign of the difference of the two indices, in order $Z$ minus $X$, is exactly
$$
       \sum_{j=1}^k \mathbf1_{\{\text{prefix of length }j-1\text{ agrees}\}}
                       \frac{\sigma_j(Z)-\sigma_j(X)}2 .
$$
Use the bits of the indices of the values of $h$. At each $j$, equality of the prefixes is the expectation of the product of two signs looked up in the same table of independent fair signs indexed by the prefixes. Conditional on this table, each of the two terms with coefficient $1/2$ uses just a product of bounded tests, as in (4). Therefore
$$
          \mathbb E|h(Z)-h(X)|\le 2^{1-k}+24kT\eta .
$$
The first term covers values in the same interval. Take a path from $X$ to $Y$ by $P$, then to $Z$ by $Q$. Use the two estimates on $X,Z$ and $Y,Z$ and the triangle inequality. This proves (2), with slack.

## 3. Inactive endpoints by the number of updates

For the application let $P=m^{-1}\sum_{i=1}^m P_i$ be the interior update on $m+2$ consecutive cuts with both endpoints inactive, as in [the stopped estimate](WILSON_CLOCK_TRANSPORT.md#2-a-stopped-interval-of-updates). If $D_i=1-P_i$,
$$
       \sum_{i=1}^m \|D_i h\|_1
                       \le m(4\cdot 2^{-k}+50 k T\eta)              \tag{5}
$$
by Jensen for the conditional update. Suppose $f$ reads just two neighboring interior sites at distance at least $L$ from the two extreme interior sites. For $i=0,m+1$ let $D_i$ denote the residual after conditioning on all the other sites, including the opposite endpoint. Then
$$
                \|D_i h\|_1 \le 2 {2T\choose L}m^{-L}
                              \le 2(2e T/(mL))^L.                 \tag{6}
$$
Indeed expand $Q$ into the expectation of ordered words of independent uniform updates, in their order of application to $f$. For each word start with the specified two-site support. An update outside the current support does nothing. An update in it can add only the two adjacent sites, by the Markov property of the full cuts. Reaching the chosen end requires at least $L$ specified sites to be updated in succession toward the end, allowing arbitrary intervening updates. A union bound over the positions in the word gives the first factor in (6). Before reaching that endpoint the function does not read it, and on all other words the sup norm of the residual is at most two. This works even though the two endpoints interact across a long complementary arc in the marginal law.
