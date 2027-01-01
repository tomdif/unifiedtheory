# Keeping exterior coefficients in limits of Wilson readings

28 December 2026 (New York) · Proof for review · [Finite mode approximation](WILSON_MODE_COMPACTNESS.md) · [Conditional spectrum](WILSON_CONDITIONAL_RATE_QUANTIZATION.md)

## 1. Taking a subsequence of the coefficients

Use [the same Wilson boxes and scaled configuration heat](WILSON_MODE_COMPACTNESS.md#1-a-conditional-compactness-estimate). Let $\mathscr G$ be the real $L^2$ of the independent standard normals indexed by the continuum relative modes. Use an orthonormal basis $\psi_0=1,\psi_1,\ldots$ formed by Gram–Schmidt from the constant and all sines and cosines of finite rational linear combinations of the normals, skipping dependent functions. This is complete by continuity in the frequency, uniqueness of the finite-dimensional Fourier transform and approximation by conditioning on finitely many coordinates. The basis is bounded function by function. Write $\psi_{a,B}$ for its realization on the [smooth Wilson modes](WILSON_CONDITIONAL_SLOW_READINGS.md). For each fixed finite sublist, the conditional Gram matrices given the exterior $Y$ converge to identity uniformly on the good exteriors by the conditional Gaussian law. Off those sets all entries are bounded for that sublist. Identities between finite trigonometric polynomials in Gaussian $L^2$ hold at every real argument by continuity and full support.

Take real $|u_B|\le C$ with $P_F u_B=0$, where $P_F$ conditions on $Y$. Define
$$
  c_{a,B}(Y)=P_F(\psi_{a,B}u_B),\quad
     v_{j,B}=\sum_{a=0}^j c_{a,B}(Y)\psi_{a,B},\quad
                          w_{j,B}=u_B-v_{j,B}.
$$
The $c_{a,B}$ are uniformly bounded for each fixed $a$ and $c_{0,B}=0$. Along a subsequence assume
$$
      \|u_B\|_2^2\to v,\qquad
               \mathbb E c_{a,B}c_{d,B}\to Q_{ad}\qquad(a,d\ge0).
$$
Such extraction is always possible by the countable list. With $R_j$ the projection in $\mathscr G$ onto $\psi_0,\ldots,\psi_j$, the matrix defines a positive trace class operator $Q$ with
$$
 \begin{aligned}
       &Q1=0,\qquad \operatorname{Tr} Q\le v,\\
       &\|v_{j,B}\|_2^2,\ \langle u_B,v_{j,B}\rangle
                      \longrightarrow\operatorname{Tr}(Q R_j),\\
       &\|w_{j,B}\|_2^2\longrightarrow v-\operatorname{Tr}(Q R_j).
 \end{aligned}                                                       \tag{1}
$$
Indeed the middle line follows from the conditional Gram convergence and the definition of the coefficients. Nonnegativity in the last line bounds every partial trace, proving the first line by positivity of all finite submatrices. Explicitly, the form is bounded by $v$ times the squared norm on finite sequences by the eigenvalue bound from the trace, and the positive operator it defines has summable diagonal. Also $P_F w_{j,B}\to0$ in $L^2$ at each fixed $j$, by the constant row of the same Gram estimate.

## 2. A rule for operators respecting the exterior

Suppose real bounded self-adjoint operators $A_B$ of uniformly bounded norm commute with multiplication by bounded functions of $Y$. Suppose for a bounded self-adjoint $A$ on $\mathscr G$ they satisfy
$$
                     A_B\psi_{a,B}\longrightarrow A\psi_a
$$
strongly in [the sense of the mode realization](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space). Approximants from the $\psi_d$ span suffice here. Real and imaginary parts, rational frequency approximation and bounded trigonometric functions give the same notion of strong convergence. Then for fixed $j$,
$$
 \begin{aligned}
     \langle u_B,A_B v_{j,B}\rangle
                       &\to\operatorname{Tr}(Q A R_j),\\
     \langle v_{j,B},A_B v_{j,B}\rangle
                       &\to\operatorname{Tr}(Q R_j A R_j).
 \end{aligned}                                                       \tag{2}
$$
For proof move the exterior multipliers past $A_B$ and approximate each $A_B\psi_{a,B}$ by $\sum_{d=0}^k\langle\psi_d,A\psi_a\rangle\psi_{d,B}$. For fixed $j$ the resulting error has vanishing upper limit as $k\to\infty$ since the exterior coefficients are bounded and the input norms are bounded. In the first pairing the remaining limit is the sum over $a\le j,d\le k$ of $\langle\psi_d,A\psi_a\rangle Q_{ad}$. In the second the Gram matrix restricts $d$ to $d\le j$. This proves (2).

Consequently
$$
         \lim_{j\to\infty}\lim_{B\to\infty}
                    \langle w_{j,B}, A_B v_{j,B}\rangle=0 .          \tag{3}
$$
Both traces in (2) tend to $\operatorname{Tr}(Q A)$ by the trace class property and strong convergence of the $R_j$. This step does not assert invariance of any particular finite span under $A$.

## 3. The heat pairing sees only the coefficient trace

Assume now $u_B$ is also invariant at the interior vertices. With $S_t^B=e^{-t\mathfrak L_B}$, $\mathfrak L_B=(m^2/b)L_F$, write $S_t^0$ for the independent Gaussian Ornstein–Uhlenbeck heat with rates $r_a=\pi^2 |q_a|^2$ on the **mode** coordinates, using $a$ here as a mode index, separate from the index of the basis functions $\psi_d$. At every fixed $t>0$,
$$
 \boxed{\begin{aligned}
         \lim_{B\to\infty}\langle u_B,S_t^B u_B\rangle
                       &=\operatorname{Tr}(Q S_t^0),\\
         \lim_{j\to\infty}\lim_{B\to\infty}
               \langle w_{j,B},S_t^B w_{j,B}\rangle&=0 .
 \end{aligned}}                                                       \tag{4}
$$
First, (2) applies to this heat. It acts fiberwise. [The actual heat formula (1)](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md#1-semigroup-estimate-uniform-in-time) gives $L^1$ convergence on each fixed sine or cosine and hence $L^2$ by boundedness. Its discrete rates converge to the displayed ones. For fixed $t$ this change in frequencies costs $o(1)$ in $L^2$ by the mode second moments. This proves the strong convergence needed in (2).

Now [the fixed dictionary approximation](WILSON_MODE_COMPACTNESS.md#4-a-fixed-dictionary) at $t>0$ approximates $S_t^B u_B$ in $L^2$ to any prescribed error $\eta$ for all sufficiently large $B$ by a sum $\sum_{a\le k}d_{a,B}(Y)\psi_{a,B}$ with $k$ fixed and bounded coefficients. For any fixed $j\ge k$,
$$
          P_F(\psi_{a,B} w_{j,B})\to0\quad\text{in }L^2
                                      \qquad(0\le a\le k)
$$
by the Gram estimate and the coefficient definition. Thus
$$
        \limsup_{B\to\infty}
            |\langle w_{j,B}, S_t^B u_B\rangle|
                      \le\sqrt v\,\eta\qquad(j\ge k).
$$
The norm bound used here is (1), after taking the limit with $j$ fixed. Let $j$ tend to infinity and then $\eta$ to zero. The first limit in (4) now follows from the first line of (2) and self-adjointness, using both upper and lower limits. Subtract the two pairings in (2) in the expansion for $w_{j,B}$ to obtain the second limit.

The order of limits avoids any uniform bound on the suprema of $v_{j,B}$ over $j$. The fixed dictionary approximation in this proof applies only to the heat of the original uniformly bounded family $u_B$. This distinction permits arbitrary exterior dependence throughout.

