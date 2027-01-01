# A sharp budget for the sum of local variance coefficients

28 December 2026 · Conditional mass criterion for review · [Reference test](WILSON_REFERENCE_LINK_GAP.md) · [Exact Gaussian comparison](WILSON_GAUSSIAN_LINK_BUDGET.md) · [Removing gauge charges](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test)

## 1. A test without a prescribed profile

Keep the reference geometry, actual coefficients, other analytic hypotheses and order of limits of [the physical patch test](WILSON_REFERENCE_LINK_GAP.md#1-the-local-test). In particular $L=ad$ tends to infinity with $d$ ticks per physical unit and fixed $4\le a\le r/2-2$. Take the links $U$ touching the interior vertices $\{1,\ldots,L-1\}^4$ and the remaining links $Z$ in their incident faces. For real $|h(U,Z)|\le1$ write
$$
     V(h)=\mathbb E\operatorname{Var}(h\mid Z),\qquad
     E_e(h)=\mathbb E\operatorname{Var}(h\mid\text{all except }e).
$$
Here the law on the reference cube includes the random boundary. For any probability mixture of finitely many such tests write $\bar V,\bar E_e$ for their respective averages. The test index is public randomness, so each variance conditions on that index before averaging. The number of tests may grow with refinement.

On the unit four-cube let $u_s$ solve $(-\Delta+s^2)u_s=1$ with zero Dirichlet data, and write $I_s=\int u_s$. The following estimate for **any one fixed $s>0$** would suffice.
$$
       \boxed{\displaystyle
       \sup_{\rm mixtures}\{\bar V-32 I_s L^6\max_{e\in U}\bar E_e\}
                                        \longrightarrow0 .}        \tag{1}
$$
Then, with the other hypotheses, the selected physical gap obeys
$$
                    m_{\rm selected}\ge\frac{s}{\sqrt{12}\,a}.      \tag{2}
$$
In particular only families with $\max_e\bar E_e\le (32 I_s L^6)^{-1}$ can violate (1). For $\beta=o(L^2)$ it suffices to test interior-gauge-invariant readings. Indeed gauge averaging decreases every $E_e$, and [the star bound](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test) bounds the loss of $\bar V$ by $(1+16\beta)|U|\max_e\bar E_e=o(1)$ for a potentially violating mixture. Here $|U|=4L(L-1)^3$.

**The estimate (1) for Wilson is open.** Its constant is sharp for the translation argument below. In a pinned scalar Gaussian model the corresponding estimate detects every strictly positive mass at a fixed patch size. No free-field comparison between this model and Wilson is assumed.

## 2. Exact duality and the total budget

An equivalent condition at the same allowed nonnegative error $\delta$ is the existence of deterministic weights $w_e\ge0$ such that
$$
       V(h)\le L^2\sum_e w_e E_e(h)+\delta\quad\text{for all }h,
              \qquad \sum_e w_e\le 32 I_s L^4 .                    \tag{3}
$$
For one implication average (3) over the list. Conversely, for a fixed finite list the minimum over the probability simplex on links of the maximum over this list of
$V(h)-32 I_s L^6\sum_e p_e E_e(h)$
equals the maximum over mixtures on the list of the minimum over that simplex by finite minimax. The latter is precisely the maximum in (1) restricted to that list. Each test imposes a closed half-space on the compact simplex. The finite intersection property gives one distribution valid for every test. Take $w_e=32 I_s L^4p_e$. By convex hull dimension, lists of length at most $|U|+2$ already suffice. Swapping maximum and mixture separately for each test would not prove this conclusion.

The weights may be chosen invariant under signed permutations of the cube about its center by averaging. They need no monotonicity, regularity or pointwise upper bound and may change at every mesh. In a translation sum, each link of any given direction therefore receives the same total weight $W=\sum_e w_e/4\le8 I_s L^4$.

The budget form also allows any construction with
$$
          \limsup_{d\to\infty}\frac{\sum_e w_e}{4L^4}<8 I_0          \tag{4}
$$
with a common strict margin for the required periods. Indeed $I_s$ is continuous and strictly decreasing to zero, by its positive Dirichlet spectral expansion. Choose a sufficiently small positive $s$. The former unweighted coefficient 10 costs $1/10$ on the left of (4). The critical budget $8I_0$ exceeds $1/9.443$ by [the rational sine estimate](WILSON_PATCH_PROFILE_BOUND.md#3-choosing-the-multiplier). Vanishing excess over a chosen budget causes no problem either. Rescale to fit the budget and add at most the relative excess to $\delta$, since $V\le1$.

## 3. Transport and localization

For each fixed mesh choose the common weights before changing volumes. Multiply a test by the indicator that its deficit in (3) conditional on $Z$ is positive. The two forms restrict to this same event, and the conditional positive deficit is at most one. [The reference transfer argument](WILSON_REFERENCE_LINK_GAP.md#2-how-the-one-cube-inequality-is-used) thus gives the translated ambient inequalities
$$
              V_z(h)\le L^2\sum_e w_{e-z}E_e(h)+\delta',
                             \qquad\delta'\to0
$$
at each fixed large period for all bounded full-field tests. The weights are zero outside their patch. No sup bound on them enters the transfer.

Let $H=\sum_e Q_e$ be the unweighted generator on the ambient torus of $n$ sites, $B=L^2H$. Use a fixed symmetric smooth multiplier $p$ zero on the faces of the unit cube, extended by zero. Let $I=\int p>0$, $M=\int p^2$, $J=\int|\nabla p|^2$. Form $H_z$ with the endpoint averages of $p(x/L)$ as in [the multiplier proof](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms). These multipliers are chosen separately from the weights in (3). Write $S=\sum_x p(x/L)$. For any $\kappa>0$, comparison to $\kappa$ times the residual off that patch gives
$$
       \sum_z\|H_z h\|^2\ge
        (2\kappa S-\kappa^2 L^2 W)\langle h,Hh\rangle-\kappa^2 n\delta'.
$$
Take $\kappa=S/(8 I_s L^6)$. Comparing to the upper bound from the multiplier proof, for every fixed
$$
                  0<c<\frac{I^2/I_s-J}{8M}
$$
and sufficiently fine mesh we have
$$
            \|Bh\|^2\ge c\langle h,Bh\rangle
                          -C_{p,s}(n/L^4)\delta' .                  \tag{5}
$$
The factor $n/L^4$ stays bounded during refinement at fixed physical period.

The supremum of the displayed expression for $c$ is **exactly $s^2/8$**. With zero boundary values,
$$
       I^2=\left(\int\nabla u_s\cdot\nabla p+s^2 u_s p\right)^2
                       \le I_s(J+s^2 M) .
$$
Equality occurs for $p=u_s$ in $H^1_0$. Symmetric finite Dirichlet sine truncations converge there and have positive integral. Explicitly, for $k$ with all four components positive odd integers,
$$
          I_s=\sum_k\frac{4096}{\pi^8\prod_i k_i^2}
                                 \frac{1}{\pi^2|k|^2+s^2}.
$$
One first fixes any $c<s^2/8$, then a finite multiplier, before refining.

## 4. The zero atom with arbitrarily concentrated weights

The scaled open interval $(0,c)$ is excluded on bounded probes by applying (5) to $e^{-tB}h$ and taking the ordered limits as in [the spectral argument](WILSON_REFERENCE_LINK_GAP.md#3-removing-an-atom-without-assuming-stochastic-memory-loss). For zero, take the bounded difference $F=(f-\tau_2 f)/2$ used there and $G_t=(1+tB)^{-1}F$, so $\langle G_t,BG_t\rangle\le1/(4t)$.

A single translate of (3) might charge too much energy. For each cube of radius $.92$ in physical units there are at least $c_a L^4$ patch translates containing all its outgoing links, with $c_a>0$ fixed since $a\ge4$. The expected variance on omitting the small cube is bounded by the average of $V_z(G_t)$ over just these translates. The sum of their weights at any one link is at most $W$ by nonnegativity. Consequently the omission error is bounded by
$$
            \frac{W}{c_a L^4}\langle G_t,BG_t\rangle+\delta'
                  \le\frac{2 I_s}{c_a t}+\delta'.
$$
This is uniform over the small cubes. Now the [one-center repair and sign comparison](WILSON_REFERENCE_PATCH_GAP.md#3-from-a-missing-unit-cube-to-any-fixed-missing-cube) remove the zero atom for $F$ in the ordered limits. The [wave and transfer argument](WILSON_REFERENCE_LINK_GAP.md#4-physical-decay) gives $\sqrt{2c/3}/a$ for each such $c$. Taking $c\uparrow s^2/8$ proves (2).

## 5. A criterion for concentrating the remaining effort

Equivalently a failure of every positive budget parameter produces, along the appropriate subsequences, randomized tests with a nonvanishing mean conditional variance for each fixed failed parameter and a small maximum mean one-link variance. The lower bounds on the mean variance need not be uniform as $s\downarrow0$. The common budget permits shifting weight away from low-cost links, including the boundary, or increasing it near a corner where a fixed product profile was too small. The [Gaussian example](WILSON_GAUSSIAN_LINK_BUDGET.md) gives exact weights. In Wilson theory it remains necessary to control collective fluctuations spread over a growing set of links. The star estimate alone only controls the effect of gauge rotations.

## 6. One stationary time suffices

There is an equivalent formulation of (1) requiring no derivative measurements. At each mesh take $n=\lfloor32 I_s L^6\rfloor$ and run exactly $n$ single-link conditional resamplings on the reference patch, pins unchanged, starting in equilibrium. At each step draw the link independently with a common probability vector $p$ on $U$. For a mixture, use the **same** reading index at both ends. Write $\bar C_n(p)$ for the mean covariance between the two readings after subtracting their conditional means given the pins and index. Then (1) is equivalent to
$$
       \sup_{\rm mixtures}\inf_p\{\bar C_n(p)-e^{-1}\bar V\}
                                   \longrightarrow0 .             \tag{6}
$$
The order here allows a different $p$ for each full mixture, chosen before observing the pins, index or field. In fact a common $p$ for all tests would then exist up to vanishing error.

For sufficiency, write $P$ for conditional expectation off the patch. A single step has positive semidefinite Markov operator $M_p=1-\sum p_eQ_e$, with spectrum in $[0,1]$. Average its spectral measures on the vectors $(1-P)h$ over the mixture. Their total mass is $\bar V$ and their $n$th moment is $\bar C_n(p)$. Therefore whenever $\bar V>0$,
$$
     \bar C_n(p)\ge\bar V\left(1-\frac{\max_e\bar E_e}{\bar V}\right)^n .
$$
Each $E_e\le V$ by conditioning. On a subsequence violating (1) by $\xi>0$ we have $\bar V\ge\xi$, and the factor in parentheses is at least $1-(1-\xi)/(32 I_s L^6)$ since $\bar V\le1$. The resulting lower limit of the power is at least $e^{-1+\xi}$, contradicting (6) uniformly over $p$.

Conversely take the common simplex vector of §2 and put $N=32 I_s L^6$. On $u=e^{-t(1-M_p)}h$, still bounded by one, (3) gives $V'(t)\le-2(V(t)-\delta)/N$. The variance here is the variance of the evolving reading. By spectral calculus $x^n\le e^{-n(1-x)}$ on $[0,1]$. The covariance at step $n$ is thus at most $V(n/2)\le e^{-n/N}V(h)+\delta$. Average over the mixture. This proves necessity. Finite lists of chosen observables cannot establish the uniform supremum in (6).
