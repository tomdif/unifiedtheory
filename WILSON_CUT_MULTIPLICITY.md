# A polynomial count of large singular values suffices for a physical gap

27 December 2026 (New York) · Conditional proof for review · [Time products](WILSON_TIME_PRODUCTS.md) · [Alternating projections](WILSON_TEMPORAL_HEAT_SWEEP.md) · [Field assumptions](WILSON_LOCAL_TO_SELECTED.md)

## 1. A test on the original four-cube

Use the ordinary periodic fine Wilson four-cube with physical side $P=2M$, $D$ ticks per physical unit. At each **integer** time retain the entire spatial cut of fine links. Write $X$ for the list of cuts at the even integers and $Y$ for those at the odd integers. Let
$$
         C:L^2(X)\longrightarrow L^2(Y),\qquad Cf=\mathbb E[f(X)\mid Y],
          \qquad R=C^*C .
$$
These are real spaces in the proof. Use the actual joint law. At each finite cutoff the kernel relative to the two marginals is continuous on compact spaces and bounded by positivity, so $C$ is compact. The singular values include one. The operator uses the ordinary temporal transfer, with no choice of blocked action.

Assume the fixed-volume bound (1) of the first link and the common reconstruction and primary sampling hypotheses of [the local passage](WILSON_LOCAL_TO_SELECTED.md#1-statement). Choose $0<s<1$ and $k=1$ or any positive **even** integer $k$. The additional **open** estimate is
$$
  \boxed{\quad
   \limsup_{P\to\infty}\limsup_{D\to\infty}
      P^{-k}\#\{j:\sigma_j(C)>s\}=0 .\quad}                         \tag{1}
$$
Multiplicity is counted. Then the selected Wightman theory has a gap at least
$$
                   \boxed{m=\operatorname{arcosh}(s^{-1/k}).}       \tag{2}
$$
Consequently any fixed polynomial upper bound in $P$ on this count at one $s<1$ suffices, taking $k$ strictly larger than its degree. If the selected theory is gapless, every such polynomial bound fails. The proof gives lower bounds on ordered upper limits. It does not by itself give eventual lower bounds at every cutoff.

There is a relaxation allowing additive errors from rare records in §5. There is no uniformity in an exterior configuration, and no bound on how close the allowed large singular values may be to one. The four-cube used in (1) is the same one as for the field limits.

## 2. Only one class of vectors

Let $\tau$ translate by two physical time units. Regard the even and odd conditional expectations $E,O$ as orthogonal projections from the full fine probability space. The restriction of $EOE$ to the even space is $R$. Both projections commute with $\tau$. For a bounded local real reading $F$, $|F|\le1$, in fixed positive time, and any fixed integer $q>2k$, put
$$
                  f=E(1-\tau)^q F .
$$
Then (1) implies, for every $a>s^{1/k}$,
$$
      \limsup_{P}\limsup_D
                 \|\mathbf1_{[a^2,1]}(R) f\|^2=0 .                 \tag{3}
$$
The boundedness and locality in this statement are important. The analogous claim for arbitrary unit vectors is not required.

Suppose (3) fails, so on a subsequence its left-hand quantity before the limits is at least $\delta>0$. It suffices throughout to take $P\to\infty$ with $D$ at each such $P$ arbitrarily far along its sequence so all fixed-volume bounds and (1) apply. Fix $s^{1/k}<c<a$. Choose an integer $j$ independent of the volume so
$$
                  g=R^j f,\qquad \|Cg\|\ge c\|g\|,
               \qquad \|g\|^2\ge a^{4j}\delta=:\eta>0.             \tag{4}
$$
Indeed the integral of $x^{2j}(x-c^2)$ against the spectral measure of $f$ gets at least $\delta a^{4j}(a^2-c^2)$ and loses at most $2^{2q}c^{4j+2}$. Use $a\le1$, the only case needed.

Crucially $g=(1-\tau)^q F_0$ for $F_0=R^j EF$ of modulus at most one and **bounded time width** independent of $P,D$. Given all the even cuts, disjoint two-unit time strips are independent bridges. Thus $EF$ uses just the even cuts in and bracketing its support. On a list of cuts of one parity, a projection onto the other parity extends the support by at most one unit at each end by the same bridge property. This proves the assertion for every fixed $j$. The spatial support can grow to the whole torus.

## 3. Normalizing products without a loss from small probabilities

For the $M$ positions take the two real vectors of readings
$$
        u_i=\tau^i g,\qquad v_i=\frac{\|g\|}{\|Cg\|}\tau^i Cg .
$$
The first depends only on $X$, the second only on $Y$. They obey
$$
           \mathbb E|u|^2=\mathbb E|v|^2=N=M\|g\|^2,
                    \qquad \mathbb E(u\cdot v)\ge cN .
$$
Coordinate sup norms are at most $2^q/c$. For a real vector $z$ define
$$
    \mathcal T(z)=
     \begin{cases} z^{\otimes k}/|z|^{k-1},&z\ne0,\\0,&z=0 .\end{cases}
$$
Use all ordered tuples as coordinates. Write $U=\mathcal T(u),V=\mathcal T(v)$. These have unchanged pointwise lengths, and
$$
                      \mathbb E(U\cdot V)\ge c^k N .                 \tag{5}
$$
For real $-1\le t\le1$ use $t^k\ge k c^{k-1}t-(k-1)c^k$ by convexity for the specified $k$. Apply it to the cosine between the vectors and multiply by $|u||v|$. The cross term involving $|u||v|$ has a nonpositive coefficient and $\mathbb E|u||v|\le N$. This proves (5), including possible zero vectors. No independence between the positions or bound of the form $\|g\|_\infty\le C\|g\|_2$ uniform in $j$ is used.

For every orthogonal projection $A$ in $L^2(X)$ of rank $o(M^k)$ we claim
$$
                       \sum_I \|A U_I\|^2=o(N).                     \tag{6}
$$
To see it, first discard $|u|<\epsilon\sqrt M$. This costs squared norm at most $\epsilon^2 M$ summed over all coordinates. On the complement write
$$
                  U_I=L(u)\prod_{i\in I}u_i,\qquad
          L(u)=\mathbf1_{\{|u|\ge\epsilon\sqrt M\}}|u|^{1-k}
$$
with the discarded part set to zero. Both this multiplier and the one in the case $k=1$ have norm at most $(\epsilon\sqrt M)^{1-k}$. The number of tuples with two positions within $\sqrt M$ is $O_k(M^{k-1/2})$. Their total squared norm on the complement is $O_{k,q,\epsilon}(M^{1/2})$ by the coordinate bounds. For the remaining tuples use [the product Gram estimate](WILSON_TIME_PRODUCTS.md#1-statement). The synthesis map before multiplication has squared operator norm bounded by a constant depending only on $k,q$ and the fixed width. Composing with multiplication by $L(u)$ and projecting gives a sum of squared norms at most
$$
                  C\,(\epsilon\sqrt M)^{2-2k}\operatorname{rank} A
                        =o(M).
$$
This follows by summing the squared adjoint estimates over an orthonormal basis of the projection range. Use the triangle inequality for the direct sum, $N\ge\eta M$, and then send $\epsilon$ to zero. This proves (6). In particular one never divides by a random empirical norm without controlling the small values.

Use (6) with $A=\mathbf1_{(s^2,1]}(R)$. Its rank qualifies by (1). On the orthogonal complement $C$ has norm at most $s$, so
$$
             \mathbb E(U\cdot V)=\sum_I\langle C U_I,V_I\rangle
                                 \le (s+o(1))N .
$$
This contradicts (5) because $c^k>s$. It proves (3).

## 4. Return to the positive Hamiltonian

Set $b=s^{1/k}$. In any ordered weak limit the $R$ spectral measure in $f$ is supported in $[0,b^2]$ by (3). At each fixed degree $l$ use
$$
            p_l(x)=\frac{T_l(2x/b^2-1)}{T_l(2/b^2-1)} ,
$$
where $T_l$ is the Chebyshev polynomial. We have $p_l(1)=1$ and $\max_{[0,b^2]}|p_l|\le2e^{-2l\operatorname{arcosh}(1/b)}$.

Let $G=(1-\tau)^q F$. In the ordinary pairing between $\Theta G$ and the positive translate of $G$ by $n$ physical units we can move the translate to the first reading and hence use $G$ itself as the second. Replace $G$ by $p_l(R)f$ for $2l+6\le n$ once the other gap around the circle is also at least this large. The pairing is unchanged. Indeed the first projection onto even cuts integrates independent open strips which cannot meet both supports. Each subsequent projection onto the opposite parity expands the second support by only one further unit on either side. Up to $2l$ of these projections are used, and each preserves the pairing by the same conditional independence. The other side remains a bounded fine reading. This argument is the [two-parity propagation](WILSON_TEMPORAL_HEAT_SWEEP.md#5-returning-to-ordinary-local-readings) on the unit clock. An extra fixed margin depending on the initial box is harmless.

Take the largest allowed $l$ at fixed $n$ and pass to the ordered limits first. By Cauchy–Schwarz the absolute pairing is then at most $C_q e^{-mn}$, with $m$ in (2). In the signed transfer measure at delay zero of the original $F$ this pairing integrates
$$
                         (1-e^{-2E})^{2q}\,e^{-nE}.
$$
The measure is positive even before limits and $E$ may have either sign. On $0<u\le E\le v<m$ the integrand is at least $(1-e^{-2u})^{2q}e^{-nv}$. Send $n$ to infinity to get exactly the hypothesis of [the local-to-selected theorem](WILSON_LOCAL_TO_SELECTED.md#1-statement). Real and imaginary parts suffice by positivity of the spectral forms. This proves (2).

## 5. Allowing an error in the joint law

It suffices that the bilinear cross operator of $X,Y$ in their **true marginal** spaces decompose as
$$
              C=C_0+C_1+\mathcal R,\qquad
         \|C_0\|\le s,\quad \|C_1\|=O(1),\quad
                \operatorname{rank} C_1=o(P^k),
$$
where the pairing of $\mathcal R$ is integration against a signed joint measure of total variation tending to zero in the ordered limits. For (6) take the row space of $C_1$, and for the remainder use the sup bound $|U||V|\le M 2^{2q}/c$ on the product space. This costs $o(M)=o(N)$. All actual projections and powers used to make $g$ are unchanged. For example one can discard rare pairs in this way if the truncated bilinear operator has the required singular bound and count. Restriction of the positive joint law to any event is still a contraction in the true marginal spaces by Cauchy–Schwarz.

The contrapositive is useful when comparing hypotheses. Even after discarding any vanishing fraction of pairs, a gapless selected theory would require, for every fixed $0<s<1$ and every even $k$, a positive ordered upper limit of $P^{-k}$ times the count above $s$ of the remaining operator. The statement concerns singular values of a joint cut law, not the eigenvalues of an individual temporal transfer step.

