# A sharp transfer from truncated to exact Wilson purity

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Gemini's Wave 11 Theorem 11B](mass_gap_swarm_20261221/route_a_pressure/WAVE11_JOINT_PRESSURE_EXIT.md) · [Truncation](WILSON_SLAB_TRUNCATION.md#31-two-periodic-integrals-that-bound-the-retained-spectrum) · [Arithmetic](scripts/wilson_purity_angle.py) · [Record](data/wilson_purity_angle.json) · [Lean](UnifiedTheory/Audit/WilsonPurityAngle.lean)

## 1. What this changes

A separate [one-link test](WILSON_LINK_REVEAL.md#10-a-direct-bound-on-the-purity-shortfall) uses the exact ring and gives a sufficient upper bound on a sum of conditional affinity losses. It does not require a truncated transfer.

Gemini's Theorem 11B passes from a constrained slab integral to a purity condition on the exact Wilson theory. Its denominator estimate charges even the part of the error that merely rescales the transfer. A purity ratio is invariant under rescaling. The angular comparison in §2 reduces that loss. [Section 3](#3-a-sharp-bound-using-the-cycle-inequality) gives the **sharp threshold** under the stated operator assumptions by also using domination of the cycle integral.

Let $A=P^s$ be the exact normalized transfer on a spatial cube and $G=G_s$ the symmetric truncated kernel in the same normalization. Assume the finite [relative Schatten bound](WILSON_SLAB_TRUNCATION.md#31-two-periodic-integrals-that-bound-the-retained-spectrum)
$$
  0\le G(x,y)\le A(x,y),\qquad
  \|A-G\|_{2j}\le \epsilon\|A\|_{2j},\qquad
    (j,m)=(1,4)\text{ or }(2,9).
$$
Here $A$ is positive semidefinite. $G$ may have negative eigenvalues. In terms of ordinary periodic integrals with periods $2js,ms$ on the same spatial cube, write
$$
    p(B)=\frac{\operatorname{Tr}B^m}{(\operatorname{Tr}B^{2j})^{m/(2j)}},
                 \qquad B=A,G .
$$
Set $r=m/j$, $\eta=j\epsilon$, $t=q^{1/r}$ for the desired exact threshold $0<q<1$. If $\eta<\sqrt{1-t^2}$, then
$$
 \boxed{\displaystyle
   p(G)>\left[t\sqrt{1-\eta^2}+\eta\sqrt{1-t^2}\right]^r
                     \quad\Longrightarrow\quad p(A)>q .}          \tag{1}
$$
At $\epsilon=0$ the two ratios are equal. The numerical ceilings below include strict slack, so one can use a weak inequality against the displayed decimal. Each row holds at the specified error or any smaller error.

The two methods give the following upper ceilings on the required truncated purity.

| Exact target $q$ | $(j,m)$ | $\epsilon$ | Sufficient $p(G)$ using $q/(1-\epsilon)^m$ | Angular (1) | Sharp sufficient $p(G)$ by (2) |
|---:|:---:|---:|---:|---:|---:|
| 0.936899 | 1, 4 | 0.001 | 0.940656 | 0.937580 | **0.937569** |
| 0.936899 | 1, 4 | 0.005 | 0.955874 | 0.940268 | **0.940217** |
| 0.899425 | 2, 9 | 0.001 | 0.907561 | 0.901197 | **0.900228** |
| 0.899425 | 2, 9 | 0.005 | 0.940930 | 0.908145 | **0.903395** |
| 0.936900 | 1, 4 | 0.005 | 0.955875 | 0.940269 | **0.940218** |
| 0.936900 | 1, 4 | 0.05 | 1.150268 | 0.966666 | **0.966450** |

The first two targets are the rounded upper thresholds of [Gemini's records](mass_gap_swarm_20261221/route_a_pressure/wave11_joint_pressure_exit.json) at $(20,40)$ and $(20,45)$. We compare transfers at those given targets independently of the proofs of the corresponding amplification steps. The last target uses the [one-size result in this repository](WILSON_ENTROPY_SEED.md#1-results).

In particular, on the spatial cube of side $4s$ at sufficiently large $s$, a relative Hilbert–Schmidt error at most $1/200$ and a truncated ratio at least $0.940218$ by (2) imply, using that one-size result with $n=2s$, a per-tick gap of at least $1/(120s)$ on **all spatial cubes of side $L\ge4s$ at the same coefficient**. This would give a positive physical rate along cutoffs with $s/D$ bounded above for $D$ ticks per physical unit, subject to the field-limit conditions of that argument. A measurement at one bare coupling cannot establish the sequence. **The required truncated Wilson purity is unproved.**

## 2. Proof of the angular estimate

All operators can be taken real. The normalized traces are defined for the exponents used here because $A,G$ are Hilbert–Schmidt. For $m=9$ the numerator for $G$ is nonnegative by cyclic integration of its nonnegative kernel, even though it need not be the sum of ninth powers of singular values. Throughout,
$$
 0\le \operatorname{Tr}G^m\le\operatorname{Tr}|G|^m,\qquad
 \|G\|_{2j}\le\|A\|_{2j}.
$$
The second claim follows by pointwise kernel domination around the $2j$-cycle and self-adjointness. For $j=2$, Schatten Hölder gives
$$
 \|A^2-G^2\|_2
 \le\|A(A-G)\|_2+\|(A-G)G\|_2
 \le2\epsilon\|A\|_4^2 .
$$
For $j=1$ use the assumed estimate directly. No commutation is used. In either case
$$
   \|A^j-G^j\|_2\le\eta\|A^j\|_2 .
$$

Normalize $x=A^j/\|A^j\|_2$, $y=G^j/\|G^j\|_2$ as unit vectors in Hilbert–Schmidt space. Both denominators are positive since $\eta<1$. For $d=\|G^j\|_2/\|A^j\|_2$ and $c=\langle x,y\rangle$,
$$
      (d-c)^2+1-c^2=\|x-dy\|_2^2\le\eta^2 .
$$
The uncompleted square $1-2dc+d^2<1$ forces $c>0$, hence $c\ge C=\sqrt{1-\eta^2}$.

Now $\|x\|_r^r=p(A)$ and $\|y\|_r^r\ge p(G)$. Take a norming functional $z$ for $y$ in Schatten duality, for example its polar factor times $|y|^{r-1}/\|y\|_r^{r-1}$. Then
$$
 \langle z,y\rangle=\|y\|_r,\quad
 \langle x,z\rangle\le\|x\|_r,\quad
 \|z\|_2\le\|z\|_{r/(r-1)}=1 .
$$
Suppose $p(A)\le q$. Then $\langle x,z\rangle\le t$. Set $S=\sqrt{1-t^2}$ and $h=SC-\eta t>0$. Expanding a squared norm yields the identity
$$
\begin{aligned}
 2\eta S(\langle z,y\rangle-Ct-\eta S)
  &=\eta^2(\|z\|_2^2-1)\\
  &\quad+2h\{\eta(\langle x,z\rangle-t)-S(\langle x,y\rangle-C)\}\\
  &\quad-\|h x-(S y-\eta z)\|_2^2 .
\end{aligned}
$$
Every term on the right is nonpositive. For $\eta>0$ this implies $p(G)^{1/r}\le Ct+\eta S$, proving (1) by contraposition. The proof permits a larger error sine or a larger target cosine as long as $h$ stays positive. These two freedoms suffice for exact rational ceilings.

## 3. A sharp bound using the cycle inequality

We can improve (1) by using the order of the unnormalized numerators. Put $p=2j$ for the Schatten exponent, retain $p(B)$ for the ratio, and suppose $0<q<1$, $0\le\epsilon<1$. Let
$$
       T=q^{p/m},\qquad S=(1-T)^{1/p}.
$$
Then the following implication holds in both geometries.
$$
 \boxed{\displaystyle
   p(G)>\left[\frac{T}{T+(S-\epsilon)_+^p}\right]^{m/p}
                    \quad\Longrightarrow\quad p(A)>q .}           \tag{2}
$$
Here $x_+=\max(x,0)$. For a useful strict test one needs $\epsilon<S$. When $m=9,p=4,q=0.899425$ this allows errors up to about $0.46316$, although the required purity approaches one near that endpoint. The proof extends to every even integer $p\ge2$ and integer $m>p$ with the same hypotheses.

### A Lipschitz estimate

For a self-adjoint operator in Schatten $p$, define
$$
       D(B)=(\|B\|_p^p-\|B\|_m^p)^{1/p}.
$$
We claim
$$
                  |D(A)-D(G)|\le\|A-G\|_p .                      \tag{3}
$$
First consider real vectors $x$. By ordinary duality on the vector $|x_i|^p$,
$$
  (\|x\|_p^p-\|x\|_m^p)^{1/p}=
    \inf_{\substack{w_i\ge0\\ \|w\|_{m/(m-p)}\le1}}
         \left(\sum_i(1-w_i)|x_i|^p\right)^{1/p}.
$$
Each $w_i\le1$, so every function under the infimum is a seminorm bounded by the $p$-norm. The common Lipschitz constant one passes to the infimum.

For completeness, in finite dimension follow the ordered eigenvalues $\lambda_i(u)$ of $G+u(A-G)$ for $0\le u\le1$. One can first perturb $G$ to have distinct eigenvalues. The discriminant along the line is then a nonzero polynomial and has only finitely many roots. Between these roots each eigenvalue is simple. Differentiating its eigenvector equation against the unit eigenvector $v_i$ gives $\lambda_i'=\langle v_i,(A-G)v_i\rangle$. Jensen in the spectral measure of $A-G$ gives
$$
       \sum_i|\lambda_i'|^p\le
       \sum_i\langle v_i,|A-G|^p v_i\rangle=\|A-G\|_p^p.
$$
Integrate on these intervals and use continuity of ordered eigenvalues at crossings by min-max. The vector estimate applied to the two endpoint lists proves (3). Remove the perturbation by continuity. In infinite dimension approximate both operators in Schatten $p$ by spectral truncations acting on the common finite span of the two retained lists. Convergence in Schatten $m$ follows too. This proves (3) without any commutation assumption.

### Applying the estimate to the truncated integral

Rescale $A,G$ together so $\|A\|_p=1$. If $p(A)\le q$, then $\|A\|_m^p\le T$ by positivity, hence $D(G)\ge (S-\epsilon)_+$ by (3). On the other hand
$$
      0\le N=(\operatorname{Tr}G^m)^{p/m}
      \le (\operatorname{Tr}A^m)^{p/m}\le T .
$$
Here the middle inequality uses pointwise kernel comparison around the $m$-cycle, as in Gemini's Theorem 11B. For possibly indefinite $G$ we also have $N\le\|G\|_m^p$. Therefore
$$
        p(G)^{p/m}=\frac{N}{\|G\|_p^p}
               \le\frac{N}{N+D(G)^p}
               \le\frac{T}{T+(S-\epsilon)_+^p}.
$$
If $N=0$ the conclusion is immediate and no division by a possible zero is needed. This proves (2).

### Why the loss cannot be reduced from these assumptions alone

Work on $n+1$ points, with $n$ large. Put $a_n=(q-n^{1-m/p})^{1/m}$, $s_n=(1-a_n^p)^{1/p}$, and take diagonal matrices
$$
 A_n=\operatorname{diag}(a_n,s_n n^{-1/p},\ldots,s_n n^{-1/p}),\qquad
 G_n=\operatorname{diag}(a_n,(s_n-\epsilon)_+ n^{-1/p},\ldots,(s_n-\epsilon)_+ n^{-1/p}).
$$
These satisfy the kernel inequalities, $\|A_n\|_p=1$, $\|A_n-G_n\|_p\le\epsilon$ and
$p(A_n)=q-(1-s_n^m)n^{1-m/p}<q$. Yet $p(G_n)$ tends to the threshold in (2). One may add the same sufficiently small positive multiple of the all-ones matrix to both, making all entries strictly positive while preserving the strict inequality for $A_n$ by continuity. The denominator norm of $A_n$ can only increase. Rescale both by the same constant if Perron normalization is wanted. This proves sharpness for these abstract hypotheses. Extra structure of the Wilson action could give a stronger estimate.

## 4. Verification and scope

The [script](scripts/wilson_purity_angle.py) computes 18 rows with rational arithmetic. For (2), round $S$ down on the $10^{-10}$ grid to $S_0$, checking $(1-S_0^p)^m\ge q^p$. Replace $T$ by $1-S_0^p$. This increases the numerator in the fraction and decreases the complementary term. Check the strict upper ceiling by raising to the integer power $p$. For (1) use rational unit vectors $((1-u^2)/(1+u^2),2u/(1+u^2))$, rounding the target cosine and the error sine upward. All checks use integer powers. The [Lean module](UnifiedTheory/Audit/WilsonPurityAngle.lean) proves the Hilbert-space angle comparison, the last scalar ratio comparison, and the three pairs of rounded thresholds at $\epsilon=1/200$. The Lipschitz estimate (3), Schatten and kernel arguments, and large-volume amplification are analytic. These are certificates of sufficient **thresholds**. They contain no measured Wilson purity.

Run `python3 -B scripts/wilson_purity_angle.py` to replay the arithmetic. Run `lake build UnifiedTheory.Audit.WilsonPurityAngle` and `lake env lean scripts/CheckWilsonPurityAngle.lean` for the proof and axiom check.

## 5. A finite criterion for the stationary observations

Equation (2) also applies when domination of the numerator is known by eigenvalue comparison. For the [stationary wall pair](WILSON_PRESSURE_WALL.md#1-recovering-traces-from-one-pair-of-records) on the cube of side $4s$, put
$$
 A=P^s,\qquad G=P^{s/2}U^*UP^{s/2},\qquad z(v)=\operatorname{Tr}P^v .
$$
The nonzero spectrum of $G$ equals that of the record operator $UP^sU^*$. By the wall estimate $P^h\le U^*U+\epsilon_w I$ and conditional expectation contraction,
$$
 0\preceq A-G\preceq P^s(I-P^h+\epsilon_w I).
$$
Min-max gives the numerator comparison and a relative Hilbert–Schmidt bound
$$
 \frac{\|A-G\|_2}{\|A\|_2}\le
 \epsilon_w+\frac{2h}{e s}\sqrt{\frac{z(s)}{z(2s)}} .
$$
Indeed $e^{-sE}(1-e^{-hE})\le (2h/(es))e^{-sE/2}$ for each tick energy $E$. There is no claim of pointwise domination between these two kernels.

Suppose the last displayed upper bound is at most $1/200$. If $\chi^2$ of the joint record law relative to the product of its marginals is at most $313/10000$, then
$$
  p(G)=\frac{\operatorname{Tr}G^4}{(1+\chi^2)^2}
        \ge\left(\frac{10000}{10313}\right)^2>0.940218 .
$$
The constant eigenvector of eigenvalue one gives the numerator lower bound. This is a finite sufficient test for the same $1/(120s)$ conclusion at sufficiently large $s$. Earlier-clock bounds at fixed physical size would make the relative error vanish, giving the [limiting threshold](WILSON_PRESSURE_WALL.md) there. The required small wall dependence is still an assumption.
