# Pairing configuration derivatives with spatial differences in a Wilson sample

27 December 2026 (New York) · Proof for review · [Original-frame identity](WILSON_LOCAL_DERIVATIVE_TESTS.md) · [Cell pairing](WILSON_BOCHNER_CELL_SQUARE.md)

## 1. Choice of finite tests and statement

Adopt [the integrated assumptions (3)–(4)](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration), the original-frame derivative test [of (2)](WILSON_LOCAL_DERIVATIVE_TESTS.md#1-a-centered-finite-filter) and the same conventions for translations, including $g_i=e^{ip_i}-1$, $w=\sum |g_i|^2$. In four dimensions take for each $k$ a matrix of real finite convolutions $t_k=(t_{ijk})_{ij}$ with
$$
               t_k=w\,s_k,\qquad t_k g=0,\qquad g^* t_k=0             \tag{1}
$$
as symbols, where $s_k$ is also finite. Assume also $t_{iik}(0)=0$ for every $i,k$ in **displacement coordinates**, as discussed in §3. Thus (1) of the original-frame identity holds. For a constant direction list $v$ and edge input $a$, the frozen matrix is
$$
              (T(v)a)_i=\sum_{j,k}t_{ijk}(a_j\times v_k).
$$
Inside finite filters $v$ is always held fixed unless otherwise specified. Define the linear local array on the regular gauge field by
$$
      Y_t(X;v)_{\ell i}(x)
            =\left(\delta_\ell\sum_{j,k}
                     t_{ijk}(X_j\times v_k)\right)(x),\qquad
                  Y_t(X;f)_{\ell i}(x)=Y_t(X;f(x))_{\ell i}(x).
$$
Write $q=\delta f/h$ in this gauge and $N=\nabla^{\rm conf}f$. Then
$$
 \boxed{\displaystyle
       \mathbb E\langle N,\mathcal T_b(f)\rangle_{\rm HS}
           =\mathbb E[{\bf1}_{\mathscr G}\langle q,Y_t(X;f)\rangle]
                                                           +o(1) .}   \tag{2}
$$
The matrix on the left uses the covariant paths in the original-frame construction. The equality is an integrated assertion, for each fixed test. Below we prove it without imposing any independence of $f$ and the sample.

## 2. A replacement rule with random macroscopic fields

For a quadratic $A_x$ in a fixed finite list of $X$ entries (also allowing constant and lower-degree terms), let $\bar A$ denote the corresponding constant Gaussian expectation using the four-dimensional field $\mathcal X$ of [the transverse approximation](WILSON_TRANSVERSE_APPROXIMATION.md). Work on $\mathscr G$. For any pair of fixed components of $f$,
$$
         \mathbb E\left[{\bf1}_{\mathscr G}
            \left|m^{-4}\sum_x (A_x-\bar A) f_i^a(x) f_j^c(x)\right|\right]
                                                       \longrightarrow0 . \tag{3}
$$
For proof first take fields with $\|q\|+\|f\|\le K$. The convergence is uniform in these fields in probability. Indeed along every subsequence one may pass to a further one with the empirical properties [of §3 there](WILSON_TRANSVERSE_APPROXIMATION.md#3-deterministic-consequences-on-selected-samples). For such deterministic samples any contradicting list of fields has a strongly convergent subsequence in $L^{32/15}$ by discrete compactness. Then use weak $L^{16}$ convergence of the coefficients. This proves the uniform assertion, also for the zero extensions on the larger cube where needed. Now the complement of this norm cutoff has small probability by (4) of the integrated estimate. The absolute cost in (3) is uniformly integrable over all the fields in question by [the moment estimate (5)](WILSON_LOCAL_DERIVATIVE_TESTS.md#3-estimates-for-passage-to-the-common-gauge), including its shifted versions. This proves (3).

## 3. Cancellation of the path and connection terms

Use [the derivative identity (3) and its expansions (4)](WILSON_LOCAL_DERIVATIVE_TESTS.md#2-exact-integration-by-parts-with-a-small-remainder). First evaluate the product involving $2 X[y,r]\times f_i(y)$ and the scaled score. Let $P_{\rm long}$ be the ordinary gradient projection with symbol $gg^*/w$, and $P_{\rm tr}=I-P_{\rm long}$. Let $e_{yj}$ be the ordinary unit link list. Let $\ell_{yr}$ denote the signed incidence list of the chosen path from $y$ to $y+r$. For one color, the Gaussian expectation of $X[y,r]$ times $(d_1^*d_1 X)_j(y)$ is
$$
                          \langle\ell_{yr},P_{\rm tr} e_{yj}\rangle .
$$
Indeed $d_1^*d_1$ has symbol $w P_{\rm tr}$ and the Gaussian covariance has symbol $P_{\rm tr}/w$. The color covariance is diagonal. By (3) we may use this expectation when multiplying the two field values at $y$. The factor $2 w_{rj}$ in the derivative of the reference path subtracts the same expression with $I$ in place of $P_{\rm tr}$, since $n_{rj}=\langle\ell_{yr},e_{yj}\rangle$. The common multiplier is $2\sum_c(E_c\times f_i(y))\cdot(E_c\times f_k(y))$, independent of $j,r$.

For fixed $i,k$ the difference of these two expressions summed against $t_{ijk}(r)$ is zero. In fact the sum with $P_{\rm long}$ is zero. Write the Fourier representation of $P_{\rm long}e_{yj}$ at $y+z$ on an edge in direction $l$ using $e^{ip\cdot z}g_l\bar g_j/w$. The signed sum over the path telescopes to $(e^{ip\cdot r}-1)\bar g_j/w$. Sum against $t_{ijk}(r)$ over $j,r$. The part with $-1$ vanishes by centering, and the other by $t_k(-p)\bar g(p)=0$ from (1). This also explains why detours and repeated links in the paths cause no change, provided they are fixed finite choices.

In the connection term of (3) of the derivative note it will be useful to require in addition
$$
                   \sum_i t_{iik}(0)\,v_i\cdot v_k
                   \ \text{summed over }k\text{ is zero for all }v.   \tag{4}
$$
Here $0$ is a **displacement**, not a frequency. We use the stronger condition $t_{iik}(0)=0$ for every $i,k$. It holds for the tests below because their diagonal symbols are imaginary and odd. For general tests satisfying just (1), retain the explicit term $-2\mathbb E[m^{-4}\sum_{y,i,k}t_{iik}(0) f_i(y)\cdot f_k(y)]$ on the right of (2), interpreting the common-site dot products in any gauge. With (4) it vanishes. The factor two comes from the sum over the color basis.

## 4. The remaining derivative of $f$

It remains to evaluate, on $\mathscr G$ and in expectation, the sum
$$
     m^{-4}\sum_{y,i,j,k,r}t_{ijk}(r)
       \frac{f_i(y+r)-f_i(y)}h\cdot
                       \big((d_1^*d_1 X)_j(y)\times f_k(y)\big).
$$
The part with $-f_i(y)$ is zero by centering. Apply summation by parts to $t_k=\delta^*\delta s_k$, using the first difference on $f_i$ to obtain $q_{\ell i}$ paired against the convolution by $\delta_\ell s_k$ of $(d_1^*d_1 X)_j\times f_k$. This identity is exact. It uses finite stencils on a lift, and outside a fixed enlargement of the field support both sides are zero.

Inside this new convolution replace each shifted $f_k$ by the value at the output site. The absolute cost in expectation tends to zero. Indeed the increments have $L^2$ norm at most $C_t h\|q\|$, hence go to zero in probability in this norm. On bounded $\|q\|+\|f\|$ events they go to zero also in $L^{32/15}$ by interpolation with the $L^4$ bound. The coefficient $d_1^*d_1 X$ is bounded in probability in $L^{32}$, and $\|q\|$ is tight on $\mathscr G$. This proves convergence in probability of the cost to zero. Its uniform integrability follows from (5) of the derivative note and the bounded second moment of $\|q\|$ on $\mathscr G$.

With $f$ frozen, $s_k(d_1^*d_1)=s_k(wI-gg^*)=t_k$ by (1), as a polynomial identity of infinite-lattice stencils. This proves (2) with (4). Both the sign and the placement of the ordinary difference on the right come from summation by parts with the multiplier $w$.
