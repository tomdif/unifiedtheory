# An event inequality at one physical energy

27 December 2026 (New York) · Conditional proof for review · [Rotation argument](WILSON_ONE_ENERGY_GAP.md) · [Binomial kernel](WILSON_SPECTRAL_BINOMIAL.md) · [Grid error](WILSON_REFLECTED_GRID_ERROR.md)

## 1. Sufficient condition on the ordinary Wilson ensemble

Assume the hypotheses in the three links, including the same extraction, generic limits, field, rotation, sampling and M20–M26 inputs. Fix any bounded open rectangular box $B$ with closure in positive time and an integer $\ell>0$. For each fine-field event $A$ in $B$ write
$$
              p_j(A)=\Pr(\Theta A\ \text{and}\ \tau_{j\ell}A)
$$
on the **ordinary periodic four-cube**. For any sufficiently large even $n$ define
$$
 \begin{split}
       J_n(A)&=4^n\sum_{j=0}^{n}(-1)^j{n\choose j}p_{n+j}(A),\\
       q_n&=n^{-1/2}\exp(-(\log n)^{1/3}),\\
       d_n&=\exp(-(\log n)^{3/2}).
 \end{split}                                                       \tag{1}
$$
Here $J_n(A)$ means the form of the indicator. The empty event gives zero. For fixed $n$ sufficiently large periods admit all the delays.

If along **any unbounded sequence** of even integers $n$
$$
   \boxed{\displaystyle
       \limsup_{P\to\infty}\limsup_{N\to\infty}
              \sup_{A\text{ in } B}\big[J_n(A)-q_n p_0(A)\big]
                                             \le d_n ,}             \tag{2}
$$
then the selected theory has a mass gap of at least $(\log2)/\ell$. Here $N$ is the fine depth. Events may depend on both cutoffs. Only probabilities of a single event and its translates with reflection enter. In particular the condition permits a fixed power improvement $q_n=n^{-1/2-\delta}$ for any $\delta>0$, with the same additive allowance or none. One may also use just the absolute bound $J_n(A)\le d_n$ in ordered upper limit, without the $p_0$ term.

All field and cutoff comparisons below are analytical implications. The estimate (2) itself is **unproved**. Although a polynomial relative gain suffices, the cost of estimating the alternating combination by sampling each probability separately can be exponential.

## 2. From event bounds to complex functions

Take a fixed large even $n$. At a given cutoff write $d\ge0$ for the actual supremum in (2). Write $C_0(F)=\mathbb E[(\Theta F)F]$ with conjugate reflection and use the nonnegative form $J_n(F)$ from [the polynomial comparison](WILSON_REFLECTED_GRID_ERROR.md#3-a-stable-polynomial-comparison-on-growing-periodic-cubes). For a real $0\le G\le R$ in $B$, $R\ge1$, use the triangle inequality in its seminorm on $G=\int_0^R \mathbf1_{\{G>u\}}du$. Equivalently first use bounded simple functions and take limits in the finitely many ordinary pairings. Then
$$
 \begin{split}
    \sqrt{J_n(G)}
      &\le R\sqrt d+\sqrt{q_n}\int_0^R\sqrt{p_0(G>u)}\,du,\\
    \int_0^R\sqrt{p_0(G>u)}\,du
      &\le 1+\sqrt{\tfrac12(\log R)\, C_0(G)} .                    \tag{3}
 \end{split}
$$
Indeed on $[1,R]$ use Cauchy–Schwarz with $du/u$. The other integral uses
$$
    \int_0^R 2u\,p_0(G>u)du
          =\mathbb E[\min(\Theta G,G)^2]\le C_0(G).
$$
The **joint** reflected probability is important. For a complex reading $F$ of modulus at most $R$, split the real and imaginary parts into positive and negative parts. Each of the four functions is at most $|F|$, so (3) gives
$$
      \sqrt{J_n(F)}
         \le4R\sqrt d+
                  4\sqrt{q_n}\left(1+\sqrt{\tfrac12(\log R) C_0(|F|)}\right).
                                                                    \tag{4}
$$
This costs just a logarithm of the sup bound in the relative term. There is no inverse of the probability of a rare event.

## 3. Choice of grid and recovery of true primaries

Fix any word of $k$ points at strictly ordered times in a smaller box with closure inside $B$. Use two copies approximated at different placements on level $h=h(n)$ with all spatial coordinate projections distinct over the combined list. Round within $O_k(1/D_h)$ of the desired positions. For large $n$ the strict time margins are uniform. Take $h$ the first sufficiently high level with
$$
             b_h\ge (\log n)^{2/37}.
$$
We have $b_h\le 2(\log n)^{2/37}$ eventually, by the adjacent growth bound of the grid argument. This choice uses only the common grid history. For either placement, let $V_N$ denote the true fine word, $V_h$ the sampled approximation averaged conditionally on the fine field. The sampling cone stays in $B$ for all sufficiently large $h$.

Apply (4) with $R=e^{k b_h^{27}}$ and the [absolute product bound and difference estimate](WILSON_REFLECTED_GRID_ERROR.md). Use the triangle inequality for $V_N=V_h+(V_N-V_h)$ in $\sqrt{J_n}$. In ordered upper limit, suppressing a change of the constant depending on $k$ and the fixed labels, this gives
$$
 \limsup_P\limsup_N J_n(V_N)
     \le C_k\left[e^{-b_h^{19}/2}
                  + d_n e^{2k b_h^{27}}
                  + q_n e^{C_k b_h^6}(1+k b_h^{27})\right].          \tag{5}
$$
Every term is $o(n^{-1/2})$. The three strict power comparisons are
$$
               38/37>1,\qquad 54/37<3/2,\qquad 12/37<1/3 .
$$
No simultaneous bound in the word length is required. Applying the replacement estimate term by term in (1) would instead encounter the factor $8^n$.

For the two **different** placements take the cross term. By Cauchy–Schwarz in $J_n$ and (5), its ordered upper absolute limit is $o(n^{-1/2})$. For each fixed $n$ the actual finite sum defining that cross term uses true primary words with all spatial projections distinct and no time ties. Hence the ordered limits give the corresponding continuum cross term by the generic convergence hypotheses. No assertion of convergence is needed at the reflected diagonal. The two placements approach the same word $V$. The moving-placement limit in [the binomial proof](WILSON_SPECTRAL_BINOMIAL.md#1-a-binomial-test-with-a-fixed-normalization) gives
$$
               \frac{\sqrt\pi}{\ell}\rho_V((\log 2)/\ell)=0 .
$$
Apply [the one-energy theorem](WILSON_ONE_ENERGY_GAP.md) to every word in the smaller box. This completes the conditional implication.

## 4. Reading the threshold

The natural power $n^{-1/2}$ here comes from the width of a spectral peak about a **positive** energy. For a word with nonzero continuous density there, $J_n$ is asymptotic to a positive constant times $n^{-1/2}$. If the selected gap is smaller than $(\log2)/\ell$, some word in every such box must have that behavior. The argument has enough margin to pay for the bounded approximations by a relative factor $e^{-(\log n)^{1/3}}$. These exponents are sufficient choices, without a claim of optimality. The grid and event estimates do not assume rotational covariance of fine events or of any blocked field.

