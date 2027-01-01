# A prediction bound that charges a reading once per color

29 December 2026 · Finite probability argument for review · [Independent records](WILSON_PARALLEL_SUM_RECORDS.md) · [Wilson application](WILSON_WEIGHTED_RECORD_GRAPHS.md)

## 1. Conditional independent observations

Let $H$ be a hidden random element, with given data $I$ which may be a function of $H$. Conditional on $H,I$, record independent $S_i$, $1\le i\le M$, with densities relative to fixed probability laws $P_i$ given by
$$
          1+\theta_i z_i,\qquad
          |\theta_i(H,I)|\le4,\quad |z_i(S_i)|\le1/8,\quad
          \mathbb E_{P_i}z_i=0,\quad \mathbb E_{P_i} z_i^2\le t.
$$
The prior can have arbitrary dependence. For a real hidden reading $|B|\le A$ define
$$
          d(B)=\mathbb E\,\operatorname{Var}
                          (\mathbb E[B\mid I,S]\mid I).
$$
We use color classes only for the following decomposition. For each class $a$ let $\mathcal O_a$ be hidden information including $I$ such that, conditional on it, the remaining variables form independent pieces, one per index in $a$. For every $i$ in $a$, $\theta_i$ uses only $\mathcal O_a$ and piece $i$. Moreover **each** of the $M$ parameters uses at most one piece besides $\mathcal O_a$. Suppose at most $J$ parameters touch any one piece. The decompositions may differ between colors.

Write $K$ for the number of colors and $a(i)$ for the color of index $i$. For arbitrary $I$-measurable $c_i$ set
$$
          r_i=\mathbb E|\mathbb E[\theta_i\mid\mathcal O_{a(i)}]-c_i|^2.
$$
Then with a numerical constant $C$,
$$
           \boxed{d(B)\le C Kt\,\mathbb E\operatorname{Var}(B\mid I)
                    + C A^2 t\left(\sum_i r_i+M J t\right).}         \tag{1}
$$
The first cost does not carry $M$. In the prediction error $r_i$ one may use a larger exterior containing $\mathcal O_{a(i)}$ since the squared error of the projected deviation then increases.

## 2. A martingale and an orthogonal family

Use any order and write $\mathcal G_i=\sigma(I,S_1,\ldots,S_{i-1})$. Bayes' formula gives the increment
$$
 \mathbb E[B\mid\mathcal G_i,S_i]-\mathbb E[B\mid\mathcal G_i]
            =\frac{z_i\operatorname{Cov}(B,\theta_i\mid\mathcal G_i)}
                         {1+z_i\mathbb E[\theta_i\mid\mathcal G_i]} .
$$
Since the conditional density is the denominator and it is at least $1/2$,
$$
             d(B)\le 2t\sum_i\mathbb E
                              |\operatorname{Cov}(B,\theta_i\mid\mathcal G_i)|^2 .
                                                                    \tag{2}
$$
Fix a color $a$ and $\mathcal H=\sigma(\mathcal O_a,S)$ using **all** observations. Conditional on $\mathcal H$ the pieces are still independent, by the product likelihood with at most one piece in each factor. For each $i$ of that color put $B_i=B-\mathbb E[B\mid\mathcal G_i]$. The covariance in (2) equals $\mathbb E[B_i(\theta_i-c_i)\mid\mathcal G_i]$. First condition on $\mathcal H$, obtaining
$$
        \operatorname{Cov}(B,\theta_i\mid\mathcal H)
                +\mathbb E[B_i\mid\mathcal H]
                    (\mathbb E[\theta_i\mid\mathcal H]-c_i).
$$
Jensen bounds the squared norm by twice the sum of the two squared norms. For the first term use the orthogonality of the centered $\theta_i$ given $\mathcal H$ as $i$ ranges over this color. By Bessel's inequality,
$$
      \sum_{i\in a}|\operatorname{Cov}(B,\theta_i\mid\mathcal H)|^2
                            \le16\,\operatorname{Var}(B\mid\mathcal H).
$$
Zero conditional variances simply give zero terms. After averaging the right side is bounded by $16\mathbb E\operatorname{Var}(B\mid I)$.

For the second term $|B_i|\le2A$. By orthogonal projection,
$$
 \mathbb E|\mathbb E[\theta_i\mid\mathcal H]-c_i|^2
       =r_i+\mathbb E\operatorname{Var}
                      (\mathbb E[\theta_i\mid\mathcal H]\mid\mathcal O_a).
$$
Given $\mathcal O_a$, only the at most $J$ observations touching piece $i$ influence its conditional mean. Apply (2) with reading $\theta_i$ to these observations with this exterior held fixed. Each conditional covariance in that application is bounded by 16. The last term is thus at most $512Jt$. This proves (1).

## 3. Stability

For fixed prior, if a second observation channel on the same space differs by at most $\epsilon$ in total variation at every input, the two disclosed variances differ by at most $8A^2\epsilon$, with total variation normalized as a supremum over events. Indeed the expected conditional variance is the infimum of squared prediction risk, and all predictors can be clipped to $[-A,A]$. The risks are bounded by $4A^2$ and integrations differ by at most twice that bound times $\epsilon$. The initial variance is unchanged. This argument also works with the prior average of the conditional total variation.

The method estimates an arbitrary bounded scalar reading uniformly. Bounding the mutual information about **the entire field** by the same expression would in general be false. In a product law many small independent channels can carry a large total amount of information even when their strongest scalar correlation is small.
