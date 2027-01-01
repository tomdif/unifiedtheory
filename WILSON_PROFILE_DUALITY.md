# A variational bound for spatially varying update rates

28 December 2026 · Conditional proof for review · [Ball test and assumptions](WILSON_BALL_RESPONSE_CRITERION.md) · [Explicit gain in the same cube](WILSON_BALL_FLOOR_GAIN.md) · [Finite checks](scripts/wilson_shell_resampling_checks.py)

## 1. Threshold for a specified profile

Keep all the other assumptions, radius $a$, mesh $R=ad$, reference cube, patch $F$, collar, $V$ and $E_i$ of [the original test](WILSON_BALL_RESPONSE_CRITERION.md#1-experiment-and-statement). Center the cube at the origin in radius coordinates and write $D=(-1,1)^4$. Let $C$ be a continuous, strictly positive function on the closed cube, invariant under signed permutations. Its value on a link of $F$ is the endpoint average $C_i$. Give that link rate $R^2 C_i$, and no rate off $F$. Use
$$
       H_C=R^2\sum_{i\in F} C_i Q_i,\qquad
       D_C(h)=\langle h,H_C(1+H_C)^{-1}h\rangle .
$$
Thus $D_C$ is half the mean square change at an independent exponential time of mean one. Here $C$ denotes the spatial coefficient and $D_C$ the response.

Let $v$ be any nonzero real profile with the same symmetries, zero on the boundary, Lipschitz after zero extension, piecewise smooth with finitely many smooth interfaces and bounded piecewise derivatives up to order two. Take interfaces with a tubular neighborhood of volume $O(t)$ at thickness $t$. Define
$$
 \Phi_C(v)=2\int_D v-\tfrac18\int_D|\nabla v|^2-\int_D v^2/C,
             \qquad M(v)=\int_D v^2 .
$$
Suppose for some $\alpha>0$ the following holds at each sufficiently large fixed physical period,
$$
 \sup_{\rm mixtures}
     \{\bar D_C+\alpha\bar V-K R^6\max_{i\in F}\bar E_i\}
                          \longrightarrow 0,\qquad 0<K<4\Phi_C(v).   \tag{1}
$$
Use finite public mixtures of real readings bounded by one on the patch and collar. Then the earlier reconstruction and transfer hypotheses give
$$
 \boxed{\displaystyle m_{\rm selected}\ge
     \frac1a\sqrt{\frac{4\Phi_C(v)-K}{6 M(v)}} .}                   \tag{2}
$$
The same conclusion holds without the variance term given the [separate qualitative condition](WILSON_BALL_RESPONSE_CRITERION.md#5-a-version-with-no-update-floor). Neither physical input is proved here.

## 2. Two squares and the overlap comparison

Let $v_i$ use the endpoint convention and $A(v)=R^2\sum_{i\in F} v_i Q_i$. For any reading $u$, the identity
$$
\begin{aligned}
 &\|h-u\|^2+\langle u,H_C u\rangle
       -2\langle h,A(v)h\rangle+\|A(v)h\|^2
                 +R^2\sum_{i\in F}(v_i^2/C_i) E_i(h)\\
 &\quad=\|h-u-A(v)h\|^2+
               R^2\sum_{i\in F}C_i\|Q_i u-(v_i/C_i)Q_i h\|^2
\end{aligned}                                                       \tag{3}
$$
uses only that the $Q_i$ are orthogonal projections. Minimize the left in $u$, attaining the response in its first two terms. The profile in the squares can be chosen separately from the rates of the dynamics.

Use an ambient torus with $n$ sites and $B=R^2\sum_i Q_i$. Sum over centers, writing $D_{C,z}$ for the translated response. The sum of weights $v_i$ on any link is $\sum_x v(x/R)$, since a nonzero endpoint forces the link into the patch. The sum of $v_i^2/C_i$ is independent of direction by symmetry and equals $R^4(\int_D v^2/C+o(1))$ by Riemann convergence. The [matched estimate](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form) applies to $v$, with the same first-difference proof for the stated interfaces. Consequently
$$
 \sum_z D_{C,z}(h)\ge R^4\left[
     (\Phi_C(v)-o(1))\langle h,Bh\rangle
                   -(M(v)+o(1))\|Bh\|^2\right].                    \tag{4}
$$
This lower bound holds for every $h$ regardless of the physical hypotheses. It also survives replacing any fixed collection of $Q_i$ by zero.

By the [minimax and collar argument](WILSON_BALL_RESPONSE_CRITERION.md#2-moving-the-test-to-all-translates), (1) gives
$$
 \sum_z [D_{C,z}(h)+\alpha V_z(h)]
       \le (K/4)R^4\langle h,Bh\rangle+n\,o(1)\qquad(|h|\le1).
$$
Indeed the positive conditional deficit is bounded by $1+\alpha$, the generator is fiberwise given the collar, and common link weights can be averaged over the cube symmetries. Combine with (4). For every positive $c<(4\Phi_C(v)-K)/(4M(v))$, the resulting bound at sufficiently fine mesh is
$$
 \|Bh\|^2\ge c\langle h,Bh\rangle+
       \frac{\alpha}{2M(v)R^4}\sum_z V_z(h)-(n/R^4)o(1).
$$
The [stationary and wave arguments](WILSON_BALL_RESPONSE_CRITERION.md#4-removing-the-stationary-contribution) give $\sqrt{2c/3}/a$ in the specified ordered limits. Increase $c$ to its supremum to obtain (2).

## 3. Optimizing this bound

For fixed $C$, the sharp threshold within (4) is specified by the Dirichlet problem
$$
              -\tfrac18\Delta v_*+v_*/C=1,\qquad v_*\in H^1_0(D).
$$
Indeed the quadratic part defines a Hilbert norm equivalent to the Dirichlet norm. The integral is continuous in that norm. The Riesz representative is $v_*$ and is invariant by uniqueness. Completion of the square gives
$$
       \Phi_C(v)=\int_D v_*-\tfrac18\int_D|\nabla(v-v_*)|^2
                                        -\int_D (v-v_*)^2/C .
$$
Smooth compactly supported approximants, symmetrized by averaging, approach this optimum. Thus any $K<4\int v_*$ permits a fixed smooth witness. Optimizing the mass bound itself at a desired rate $c$ uses the same problem with $1/C$ replaced by $1/C+c$.

At $C=p+\eta$ with $p=(1-|x|^2)_+$, $\eta>0$, the earlier proof effectively used $v=p/2$ and dropped the floor. Even this witness gives $4\Phi_C(p/2)=2I+\int_U p\eta/(p+\eta)$ with $I=\int p$ and $U$ the unit ball. The [boundary calculation](WILSON_BALL_FLOOR_GAIN.md) shows why the optimum improves at a larger order in $\eta$. This optimum concerns the scalar estimate (3)–(4). Additional structure in the Wilson measure could change the cost of (1).
