# One energy from integer delays

27 December 2026 (New York) · Proof for review · [The common-zero theorem](WILSON_ONE_ENERGY_GAP.md) · [The density estimate](WILSON_ROTATION_DENSITY.md)

## 1. A binomial test with a fixed normalization

Under the hypotheses of the common-zero theorem take any integer $\ell>0$ and set $M=(\log 2)/\ell$. For a pair of words write $C_{A,B}(s)=\langle A,e^{-sH}B\rangle$ on the unselected OS space, with $C_A=C_{A,A}$. At positive integer $n$ use
$$
  J_n(A,B)=4^n\sum_{j=0}^n(-1)^j {n\choose j} C_{A,B}((n+j)\ell).
                                                                    \tag{1}
$$
Then, with $J_n(A)=J_n(A,A)$,
$$
 \begin{split}
   0\le J_n(A)&\le C_A(0),\\
   \boxed{\displaystyle
      \lim_{n\to\infty}\sqrt n\,J_n(A,B)
                    =\frac{\sqrt\pi}{\ell}\rho_{A,B}(M).}           \tag{2}
 \end{split}
$$
In particular one can use **only even** $n$. The condition
$$
                  \liminf_{n\to\infty}\sqrt n\,J_n(A)=0           \tag{3}
$$
for every word $A$ in any one small open box in positive time is equivalent to (1) of the [common-zero theorem](WILSON_ONE_ENERGY_GAP.md). Under the reconstruction assumptions there it implies the full selected mass bound $M$. The liminf can use different subsequences for different words. There is no need to fix $\ell$ in advance of finding estimates. Any strictly positive gap common to the unselected words permits choosing an integer $\ell$ large enough to put $M$ inside that gap.

To see (2), the spectral multiplier is
$$
       W_n(E)=\big[4e^{-\ell E}(1-e^{-\ell E})\big]^n
                       =[1-(2e^{-\ell E}-1)^2]^n .                  \tag{4}
$$
It lies between zero and one, vanishes at $E=0$ and is exponentially small off any fixed neighborhood of $M$. On $|v|\le1/2$, $v=2e^{-\ell E}-1$, change variable to $u=\sqrt n\,v$. The integral in (2) on this region has integrand
$$
   \left(1-\frac{u^2}{n}\right)^n
     \frac{\rho_{A,B}(M-\ell^{-1}\log(1+u/\sqrt n))}
                 {\ell(1+u/\sqrt n)} .
$$
It converges pointwise to $e^{-u^2}\rho_{A,B}(M)/\ell$ and is bounded by a constant times $e^{-u^2}$ after extension by zero outside the indicated region. This proves (2). A useful strengthening is that **$A,B$ may vary with $n$** in converging sequences of fixed labels and placements, preserving positive times and strict order at the limit. Indeed (5) of the common-zero theorem and polarization give uniform convergence of the densities on compact positive energy intervals. The masses are uniformly bounded by the separated kernels.

## 2. Two ways to avoid an apparent numerical implication

On a countable list as in §4 of the common-zero proof write
$$
     a_j=2^{-j}/\big(1+\|A_j\|^2+\sum_{i=1}^3\|K_i A_j\|^2\big).
$$
The single scalar $\sum_{j\le n}a_j\sqrt n\,J_n(A_j)$ converges to
$(\sqrt{\pi}/\ell)\sum_j a_j\rho_{A_j}(M)$. Indeed on $|v|\le1/2$ the density is bounded by a constant depending on $\ell$ times the derivative norm sum by (2) of the density proof. Elsewhere use $\sqrt n(3/4)^n\|A_j\|^2$. The result follows by summable domination. Its vanishing is equivalent to (3) on the whole list since all terms are nonnegative.

Alternatively, a sufficient summability test for each word is
$$
        \sum_{n\ge1}\frac{J_{2n}(A)}{\sqrt n}<\infty .              \tag{5}
$$
If the density were positive the sum would diverge at least logarithmically by (2). With $T=e^{-\ell H}$, membership of $A$ in the range of $|1-2T|^{1/2}$ suffices for (5). Indeed the scalar sum at spectral parameter $x$ of $T$ is bounded by $C/|1-2x|$ using $[1-(1-2x)^2]^{2n}\le e^{-2n(1-2x)^2}$ and comparison with the integral of $s^{-1/2}e^{-2s(1-2x)^2}$. A range vector has zero weight at $1/2$ and integrates this bound. No uniform inverse on the Hilbert space is assumed.

A calculated small value of (1) at a single $n$ establishes neither test. Also, the absolute coefficient sum before any spectral cancellation is $8^n$. The range and summability statements concern the positive spectral expression. A numerical estimate of the individual terms to fixed precision cannot be substituted.

## 3. Finite-law interpretation

For a fixed $n$ use the true primary words at two nearby placements on the original Wilson four-cubes, so that every spatial coordinate projection is distinct over the two lists. Take the conjugate reflected first word and translate the second by $(n+j)\ell$. Embed the placements from a fixed intermediate grid. Take first the mesh limit, then the period limit, then refine the intermediate grid. The [generic convergence and continuity inputs](WILSON_THREE_PROBABILITIES.md#3-passing-the-sign-to-all-local-primary-words) recover exactly the diagonal of (1). The strengthening in §1 allows using just **one** pair of such approximations on a grid $h(n)\to\infty$ at each $n$, provided the mesh and period limits for each fixed $n$ are taken first. There is no exponential accuracy requirement on the placement errors.

A separate [reflected norm argument](WILSON_REFLECTED_GRID_ERROR.md) addresses bounded approximations, for which replacing the $n+1$ terms in (1) individually would be too expensive. We have not established (3) for the Wilson fields.

