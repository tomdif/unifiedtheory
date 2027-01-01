# Hiding a positive fraction of old links at a Wilson crossing

31 December 2026 · Finite argument for review · [Earlier pair erasure](WILSON_SHIFT_SWEEPS.md#4-independently-hiding-many-pairs-of-spatial-links) · [Mixed closing](WILSON_SHIFT_FORCE.md#2-passing-from-a-random-closing-to-the-ordinary-measure) · [Checks](scripts/check_wilson_dynamics.py)

## 1. Result

Use the four-dimensional periodic $SU(2)$ Wilson cube, all electric sectors, edge length $L=PD=2n\ge8$ in ticks and half-trace coefficient $b>0$. In the mixed closing choose two independent fair labels $\sigma,\tau$ before weighting, use the anchor $Y$ or its spatial half-translate $HY$ at either end according to the labels, and weight by the ordinary Wilson kernels. Write $Q$ for the gauge-projected transfer in Perron units and $V$ for translation by $H$. Define
$$
 \chi=\frac{\operatorname{Tr}VQ^L}{\operatorname{Tr}Q^L},
 \qquad \rho=\frac{1-\chi}{1+\chi},
 \qquad W_i=\mathbb E[\sigma\mid Y,X_i],
 \qquad \xi_i=\mathbb E W_i^2 .
$$
These are mixed-law expectations. The anchor includes no sign. The [two-arm identity](WILSON_SHIFT_FORCE.md#2-passing-from-a-random-closing-to-the-ordinary-measure) gives $1\ge\xi_i\ge\xi_{i+1}$ and $\xi_n=\rho>0$.

Take $1\le i<n$. There is a record
$$
             \mathcal R_i=(Y,E,(x_e)_{e\notin E}),\qquad x=X_i,
$$
giving only the anchor, a random set of missing positions and the remaining **old** spatial links. It has two properties.

* There are $m=L^3/2$ eligible positions. For each fixed $0<q<e^{-12}$ there are $C_q,c_q>0$ independent of $i,L,b$ for which $\Pr(|E|<qm)\le C_q e^{-c_qm}$. This density statement also holds on the ordinary periodic cube. Every eligible edge individually has probability at least a positive constant of being erased, uniformly over the coefficients and volumes.
* The record lies between successive slices in the prediction of the starting label. In particular
$$
 \boxed{\displaystyle
   \sum_{i=1}^{n-1}
       \frac{\mathbb E\operatorname{Var}(W_i\mid\mathcal R_i)}
            {\xi_i}\le -\log\rho .}                                  \tag{1}
$$

The [independent masks](WILSON_SHIFT_SWEEPS.md#4-independently-hiding-many-pairs-of-spatial-links) have erasure probability $e^{-2b}$ and retain values from both slices. The new set $E$ depends on the field and can carry information. It is sampled at a crossing using both slices. No values from the newer slice are delivered. The argument below accounts for the dependence exactly.

## 2. A separable part centered on a spatial staple

Use direction 1 for the eligible edges, taking those based at even second coordinate. For each such edge use the three other old links of its positive $(1,2)$ square to give the parallel transport $h_e$ between its endpoints in the orientation of $x_e$. All three are ineligible. Write $y=X_{i+1}^g$ in the old temporal frame. Set $S(v,u)=1-v\cdot u=|v-u|^2/2$ for unit quaternions.

Omitting a constant, the temporal factor is $K(x,y)=\exp[-b S(x,y)]$ per edge. On each eligible edge use the nonnegative splitting $K=R+(K-R)$, where
$$
 R(x,y;h)=e^{-3b S(x,h)}e^{-(3b/2)S(y,h)},\qquad
 \frac R K
     =\exp\!\left[-\frac b4 |2(x-h)+(y-h)|^2\right]\le1 .            \tag{2}
$$
The identity follows by expanding squared lengths. Independently given the crossing choose $e\in E$ with probability $R/K$.

Conditional on $Y$, the two-slice density for each incoming sign is proportional to
$$
         a_{\sigma,Y}(x)\,b_Y(y)\prod_e K(x_e,y_e).
$$
Here $a$ includes the incoming arm and the old spatial half weight, and $b_Y$ the outgoing arm summed over the ending label and the new half weight. The upper array is integrated in the common frame. Its outgoing weight is gauge invariant, so the change of frame preserves this formula.

Given the record, terms for erased positions are products of a function of $x_e$ and a function of $y_e$ with known $h_e$. At eligible retained positions the factor $K-R$ depends only on known data and $y$. The same holds for the unmodified factors. This proves that $y$ is independent of $(\sigma,x_E)$ given $\mathcal R_i$. In particular the conditional distribution for a **redraw of the missing old links** is proportional to
$$
     \left(\sum_\sigma a_{\sigma,Y}(x)\right)
                         \prod_{e\in E} e^{-3b S(x_e,h_e)}\,dx_E .    \tag{3}
$$
The entire outgoing arm has disappeared from this conditional law. The incoming arm generally couples the missing links. They are to be drawn jointly.

Conditional on $(Y,x)$ the generation of $y,E$ is independent of $\sigma$. Thus we have the Markov chain
$$
           \sigma\longrightarrow(Y,x)\longrightarrow
                    \mathcal R_i\longrightarrow (Y,y).
$$
The last prediction is $W_{i+1}$ in the transported frame by gauge invariance. Orthogonal projection gives $\mathbb E\operatorname{Var}(W_i\mid\mathcal R_i)\le\xi_i-\xi_{i+1}$. Divide by $\xi_i$ and sum using $1-r\le-\log r$ to prove (1).

## 3. The masks really hide a fixed fraction

Put $A_e=bS(x_e,y_e)$ and $B_e=bS(x_e,h_e)$. For $0<u<1$, the [common direction face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) gives
$$
 \mathbb E e^{u\sum_e A_e}\le(1-u)^{-3m/2},\qquad
 \mathbb E e^{u\sum_e B_e}\le2(1-u)^{-3m/2}.                          \tag{4}
$$
Here and in this section sums are over eligible positions. For the ordinary ring the extra 2 is unnecessary. For the mixed temporal estimate insert the modified transfer $T_u$ at the marked step. In the normalization where $T_0=Q$, positive operator order gives $T_u\preceq(1-u)^{-3m/2}Q$. Trace against the positive operator $JQ^{L-1}$, $J=(1+V)/2$, since the projection commutes with $Q$. For the spatial estimate the mixed one-cut marginal has density at most twice the ordinary one. Indeed $Q^L(x,Hx)\le Q^L(x,x)$ by kernel Cauchy–Schwarz and translation invariance, and $\operatorname{Tr}JQ^L\ge\operatorname{Tr}Q^L/2$. The marked spatial squares are distinct and share the first axis.

Let $\bar A,\bar B$ be the two sample averages. For fixed $a>3/2$ the probability of either exceeding $a$ is at most $3\exp[-m(a-3/2-(3/2)\log(2a/3))]$, using $u=1-3/(2a)$. If both are at most $a$, the mean of the exponents in (2) taken with positive sign is bounded by
$$
   \frac1{4m}\sum_e b|3(x_e-h_e)+(y_e-x_e)|^2
              \le\tfrac12(3\sqrt{\bar B}+\sqrt{\bar A})^2\le8a.
$$
Thus the conditional mean of $|E|$ is at least $me^{-8a}$ by Jensen. Choose $a$ just above $3/2$ with $q<e^{-8a}$. Conditional Bernoulli concentration proves §1. For a single edge, $\mathbb E A_e\le3/2$ and $\mathbb E B_e\le3$ by the marginal comparison, so a further Jensen bound gives $\Pr(e\in E)\ge \exp[-(3\sqrt3+\sqrt{3/2})^2/2]$. These conservative constants certify scaling.

This also controls the density after tilting observations by $W_i^2/\xi_i$. The exceptional probability increases by at most $1/\rho$. Under the [one-shift hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) with finite physical mass, $-\log\rho=O(P)$ on the ordered tails. The exceptional probability still vanishes exponentially in $m$.

## 4. Repeated updates and the gap

At fixed $i$ start from the stationary pair $(Y,x)$. Generate the record by its conditional law given the pair, then redraw the missing entries by (3). Denote the operator by $T_i$. It is the product of the conditional expectation to the record and its adjoint, so $0\preceq T_i\preceq I$. One can randomize the spatial direction and parity independently each round, keeping the choice in the record. For integer $k\ge1$ put $C_i(k)=\langle W_i,T_i^k W_i\rangle/\xi_i$. Jensen applied to the spectral probability of $T_i$ gives
$$
   C_i(k)\ge C_i(1)^k\ge(\xi_{i+1}/\xi_i)^k,\qquad
   -\log\rho\ge -\frac1k\sum_{i=1}^{n-1}\log C_i(k).
$$
Take $k=\lceil aD\rceil$ for fixed $a>0$. Under the same one-shift assumptions, with the mesh limit inside the period limit,
$$
    m_{\rm phys}\ge\frac1{2a}
         \limsup_P\limsup_D
            \left[-\log\left(\frac1{n-1}\sum_{i=1}^{n-1} C_i(k)\right)\right].
                                                                         \tag{5}
$$
The finite bound uses $-\log\rho=-\log(1-\chi)+\log(1+\chi)$, with a bounded last term. If the limiting mass were zero, then the mean relative squared change after these rounds would tend to zero, since it is twice the average of $1-C_i(k)$. This holds even though fresh masks of positive density are used in every round with overwhelming stationary probability. **What is missing is a lower bound on the cumulative score change.** Counting erased positions does not give that bound.

## 5. Why forgetting the mask dependence would be dangerous

Even the same product crossing with arbitrary positive arm weights can exhibit a large obstruction to independent old-only deletion. Consider $M$ odd independent fair signs $X_j$ a priori and a newer slice supported on two arrays with all spins equal to $Y'=\pm1$. Choose the old weight proportional to $1/(2\cosh(b\sum_j X_j))$ with respect to uniform spins. Use constant newer weights on the two arrays and crossing weight $\prod_j e^{bX_jY'}$. This makes the ordinary old marginal uniform. One may give the other newer configurations arbitrarily small positive weight and adjust the old weight by the resulting denominator.

The reading $F=\operatorname{sign}\sum_j X_j$ is predicted by $Y'$ with mean square error at most $4\mathbb E e^{-2b|\sum_jX_j|}=O_b(M^{-1/2})$, using the largest binomial atom. In contrast hide each old sign independently with a fixed probability $p>0$ and reveal only the retained signs and mask. With probability bounded below the number hidden is at least $pM/2$ while the visible sum has modulus at most $\sqrt{pM}/4$. This follows from binomial concentration and the central limit theorem for the visible sum. Conditional on such a record, either sign of $F$ has probability bounded below by an absolute constant for large $M$, by the central limit theorem for the hidden fair signs. Its mean conditional variance thus stays positive. Strictly positive examples follow by continuity at each finite $M$.

This obstruction concerns arbitrary arm weights. It leaves the Wilson marginals open. The proof of (1) uses the actual conditional probabilities of the erasures at every step.

## 6. How many links have actually been redrawn?

For any $0<\lambda<1/8$, after $k$ rounds at fixed $i$ with the same eligible set, all but $O_\lambda(m(k+1)^{-\lambda})$ eligible positions have been redrawn, except with probability
$$
           \frac{C_\lambda k}{\rho}
                 \exp[-c_\lambda m (k+1)^{-\lambda}].              \tag{6}
$$
This includes a tilt of the **initial** law by $W_i^2/\xi_i$. The factor $1/\rho$ can be dropped at stationarity. Cycling through six direction and parity choices gives the corresponding conclusion on the full slice using $k$ rounds per choice. On $k\asymp D$ rounds the exceptional probability vanishes on the ordered tails under the assumptions of §3.

For a proof put $p_e=R/K$ given the crossing. We have $-\log p_e\le6B_e+2A_e$ by a weighted square inequality. Apply (4) on any specified subset $J$ with Hölder exponents $4/3$ for $B_e$ and $4$ for $A_e$. Since $8\lambda<1$,
$$
     \Pr(p_e<\delta\ \forall e\in J)\le
                                (C_\lambda\delta^\lambda)^{|J|}.
$$
At round $j=1,\ldots,k$ put $\delta_j=1/(j+1)$ and $s_j=C'_\lambda m(j+1)^{-\lambda}$. Except with probability $\le C e^{-c s_j}$ at most $s_j$ positions have $p_e<\delta_j$. Indeed take a union bound over sets of $\lfloor s_j\rfloor+1$ positions, using $\binom m r\le(em/r)^r$ and choosing $C'_\lambda$ large. This uses stationarity at each round, without assuming independence between rounds.

Let $N_j$ be the count never redrawn through round $j$, initially $N_0=m$. Put $a_j=\log(1+(j+1)/(k+1))$ for $0\le j\le k$. On a good crossing at round $j$, condition on the history and the crossing just before the independent mask coins. The conditional expectation of $e^{a_j N_j}$ is bounded above by
$$
        \exp[a_{j-1}N_{j-1}+s_j(a_j-a_{j-1})],
$$
because $e^{a_{j-1}}-1=(1-\delta_j)(e^{a_j}-1)$. Iterate with the indicator that each crossing so far is good. Since $a_j-a_{j-1}\le1/(k+1)$, the exponential cost is at most $\exp[C_\lambda m(k+1)^{-\lambda}]$ including $ma_0$. Use $a_k=\log2$, exponential Markov at a sufficiently large multiple of $m(k+1)^{-\lambda}$ and the union bound for bad rounds. For cyclic choices, ignore rounds for other colors in the count and use stationarity of each composition. The initial tilt costs at most $1/\rho$. This proves (6).

Consequently persistence of a normalized score cannot be explained by a fixed positive density of never-updated links on these clocks. Retention on a thinner set, and transmission to fresh values during the redraws, are still possible.
