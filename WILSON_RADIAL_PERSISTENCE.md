# What persistent orientation would require of a single Wilson bridge

31 December 2026 · Proof for review · [Two moving cuts, §§7–8](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time) · [Finite checks](scripts/check_wilson_radial_persistence.py) · [Record](data/wilson_radial_persistence.json)

## 1. Three bounds at physical separation

Use the actual ordinary periodic $SU(2)$ Wilson cube, all sectors, spatial and temporal period $L=PD$, bare half-trace coefficient $b>0$. The finite estimates hold without a pressure or gap input. Use $k=RD$ with $R$ a fixed positive integer. Let $F$ be a real gauge-invariant unit bounded reading odd under reflection in its time slab of width $wD$. This includes the difference of two translated events in [the moving-cut test (16)](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time). Retain the complete pair $Y_i$ at distance $i$ ticks on both sides, and write $f_i=\mathbb E[F\mid Y_i]$, $v_i=\mathbb E f_i^2$. Work before the cuts meet, keeping at least one tick in the exterior after each enlargement.

At any position $i$ write $(X,Y)=Y_i$ for the left and right cuts, $f=f_i$, $v=v_i$, and $(U,V)=Y_{i+r}$ with $r\ge1$. The central arc has length $a=wD+2i$ and the exterior beyond $(U,V)$ has length $c=L-a-2r$. Both are positive. The law of $(X,Y)$ is symmetric and $f(x,y)=-f(y,x)$. When $v=0$ the remaining variances vanish. Otherwise we prove the following.

* At $i=jk$ and $r=\lfloor k/2\rfloor$, a direct lower bound for (21) uses two relative entropies for changing **one endpoint at a time**. It holds for every coupling of the two tilted inner laws. This permits keeping common spectators matched. See (4) below.
* With $X$ fixed, at least half the squared signal remains. Every coupling of two draws of $Y$ given $X$ gives a contraction estimate via the corresponding two laws of $V$, even at $r=k$. See (6)–(8).
* For the same physical distance, put a velocity field on $Y$ alone, with divergence prescribed by the anchored signal. The noise cost is the Fisher information about this velocity that reaches $V$. A finite bound relative to the signal, of any size, gives strict contraction. There is a Wilson-specific upper estimate using only the derivatives on $Y$ and the six faces per link. See (10)–(14).

These are necessary costs of persistence and sufficient criteria for a gap. The needed uniform upper bound on at least one cost on the refining Wilson sequence remains open. To pass from a criterion to a physical gap use the same ordered limits, event families and reconstruction hypotheses as [the one-box argument](WILSON_RADIAL_OBSERVATION.md#8-a-qualitative-test-with-no-common-constants-in-one-fixed-box). No physical conclusion follows here from fixed-cutoff positivity alone.

## 2. One change of endpoint at a time

Let $K_t$ be the kernel of the ordinary positive self-adjoint Wilson transfer to power $t$, with spatial half weights and gauge projection. Use Haar reference and the same normalization throughout. The four-cut density is proportional to
$$
       K_a(x,y)K_r(y,v')K_c(v',u)K_r(u,x).
$$
Use $v'$ as an integration variable to distinguish it from the variance. The conditional output law $P_{xy}$ of $(U,V)$ given $(X,Y)=(x,y)$ and its right marginal $p_{x,y}$ have densities
$$
  P_{xy}(u,v')=
    \frac{K_r(x,u)K_c(u,v')K_r(v',y)}{K_{c+2r}(x,y)},\qquad
  p_{x,y}(v')=
    \frac{K_r(y,v')K_{c+r}(x,v')}{K_{c+2r}(x,y)} .                 \tag{1}
$$
The left marginal is $p_{y,x}$. Define
$$
   D_x(y\to z)=D_{\rm KL}(p_{x,y}\Vert p_{x,z}).
$$
Thus $D_{\rm KL}(P_{xy}\Vert P_{xz})=D_x(y\to z)$ exactly. The conditional law of $U$ given $V$ is the same in both experiments. All kernels are strictly positive and continuous at fixed cutoff. For instance the cost is
$$
 D_x(y\to z)=
 \log\frac{K_{c+2r}(x,z)}{K_{c+2r}(x,y)}
 +\int p_{x,y}(v')\log\frac{K_r(y,v')}{K_r(z,v')}\,dv'.
$$

For two input pairs $(x,y),(x',y')$ take the lesser of the following costs,
$$
 C_r=\min\left\{
 \begin{aligned}
   &D_x(y'\to y)+D_{y'}(x\to x'),\\
   &D_y(x'\to x)+D_{x'}(y\to y')
 \end{aligned}\right\}.                                           \tag{2}
$$
For probability laws $P,Q$ with positive densities write $H(P,Q)=\int\sqrt{dP\,dQ}$. Jensen under any common reference $M$ of positive density gives
$$
   \log H(P,Q)\ \ge\
       -\tfrac12[D_{\rm KL}(M\Vert P)+D_{\rm KL}(M\Vert Q)].
$$
Use $M=P_{xy'}$ and $M=P_{x'y}$ in turn. Hence $H(P_{xy},P_{x'y'})\ge e^{-C_r/2}$. This step avoids any triangle inequality for relative entropy.

Write $\nu$ for the inner pair law. Couple the two probability laws $2 f_+^2\,d\nu/v$ and $2 f_-^2\,d\nu/v$ by an arbitrary $\Pi$. They have equal normalizations by antisymmetry. Put
$$
            B_{j,r}=\sup_\Pi\int e^{-C_r/2}\,d\Pi,
                       \qquad i=jk,                                \tag{3}
$$
with $B_{j,r}=1$ if $v=0$. By pointwise Cauchy–Schwarz the affinity of the two outer laws is at least this number. For every $l\in I_j=\{jk,\ldots,(j+1)k-1\}$ with $l\ge jk+r$, the observation $O_{l,s}$ at any strength is obtained by a common channel from the outer pair. This holds for the tilted experiments since the tilts depend only on the inner pair. Affinity increases under a common channel. The moving-cut weight is $W_{j,l}=H(s_+)^2/H(s_-)^2$ with the affinities of the two observation laws, so $W_{j,l}\ge B_{j,r}^2$. In particular, for $1\le r<k$,
$$
 \boxed{\displaystyle
       \overline W(A;R,n)
        \ge (1-r/k)\frac1n\sum_{j<n} B_{j,r}^2.}                  \tag{4}
$$
No endpoint asymptotic enters (4).

For $r=\lfloor k/2\rfloor$, any positive fraction of blocks carrying a fixed positive coupling mass at $C_r\le M<\infty$ suffices on the sequences in (21). More precisely, replace $B_{j,r}^2$ in (4) by $e^{-M}(\sup_\Pi\Pr_\Pi(C_r\le M))^2$. Consequently along finite experiments with $\overline W\to0$, for every fixed $M$ the **average of the best attainable probabilities** tends to zero. For blocks with zero variance use probability one in this convention. Neither the bound nor this obstruction requires a lower bound on $v$.

## 3. One cut cannot carry more than half of the odd variance

For arbitrary $i,r$ as above let
$$
     g(X)=\mathbb E[f\mid X],\qquad h=f-g(X),\qquad
     w_i=\mathbb E h^2,\qquad d_{i,r}=\mathbb E\operatorname{Var}(f\mid X,V).
$$
The joint density of $(X,Y)$ is proportional to $K_a(x,y)K_{c+2r}(x,y)$. Both kernels are positive semidefinite and so is their pointwise product, by the tensor product of their Gram representations. Equivalently the quadratic form of any real bounded $g$ is proportional to the squared Hilbert–Schmidt norm of the transfer with multiplication by $g$ between powers $a/2$ and $(c+2r)/2$. Thus $\mathbb E[g(X)g(Y)]\ge0$. By antisymmetry,
$$
      2\mathbb E g^2=\mathbb E[f(g(X)-g(Y))]
          \le \sqrt{2v\,\mathbb E g^2}.
$$
It follows that
$$
 \boxed{\displaystyle
            w_i\ge v/2,\qquad v-v_{i+r}\ge d_{i,r}.}                \tag{5}
$$
For the second statement $Y$ and $U$ are conditionally independent given $(X,V)$ by (1). From $(X,V)$ one can simulate $(U,V)$ without knowing $Y$. Use the Markov property of the expanding cuts, so that $\mathbb E[f\mid U,V]=f_{i+r}$. The first inequality is sharp for independent $X,Y$ and $f=g(X)-g(Y)$ with centered $g$.

Now draw $X$ from its ordinary law and, given $X=x$, couple **any two copies** $Y,Y'$ of its ordinary conditional partner. Write $\mathbb E_\Lambda$ for this experiment. Set
$$
   D_f=f(X,Y)-f(X,Y'),\quad
   M_\Lambda=\mathbb E_\Lambda D_f^2,\quad
   G_x(y,y')=\int\frac{2p_{x,y}p_{x,y'}}{p_{x,y}+p_{x,y'}}.
$$
Then
$$
 \boxed{\displaystyle
       4d_{i,r}\ \ge\ \mathbb E_\Lambda [D_f^2 G_X(Y,Y')]
       \ \ge\ \mathbb E_\Lambda[D_f^2 H(p_{X,Y},p_{X,Y'})^2].}      \tag{6}
$$
Indeed take the optimal predictor $m(x,v')=\mathbb E[f\mid X=x,V=v']$. For fixed $x,y,y',v'$ the sum of the two weighted squared errors with weights $p_{x,y},p_{x,y'}$ is at least $D_f^2 p_{x,y}p_{x,y'}/(p_{x,y}+p_{x,y'})$ by minimizing over the common output. Integrating gives the first bound. Cauchy–Schwarz with the arithmetic mean density gives the second. For conditionally independent $Y,Y'$ one has $M_\Lambda=2w_i\ge v$. The constant four in (6) is sharp for a coupling that reverses a balanced sign and a channel with identical output laws.

For $M_\Lambda>0$ use the probability $d\widehat\Lambda=D_f^2\,d\Lambda/M_\Lambda$. With
$$
       J_X(Y,Y')=\min\{D_X(Y\to Y'),D_X(Y'\to Y)\},
$$
Jensen in either input law gives $H^2\ge e^{-J_X}$. Equations (5)–(6) imply
$$
        \frac{v-v_{i+r}}{v}\ge
           \frac{M_\Lambda}{4v}\,
                 \mathbb E_{\widehat\Lambda}e^{-J_X}.              \tag{7}
$$
In particular for $M_\Lambda\ge \alpha v$ and $v_{i+r}\ge (1-\epsilon)v$,
$$
 \boxed{\displaystyle
     \Pr_{\widehat\Lambda}(J_X\le M)\le 4 e^M\epsilon/\alpha,\qquad
     \mathbb E_{\widehat\Lambda} J_X
                 \ge \log\!\left(\frac{\alpha}{4\epsilon}\right).} \tag{8}
$$
Thus a persistent signal forces divergence for every coupling moving a fixed share of it. This estimates a cost across a physical annulus when $r=k$. For independent spectator factors absent from $f$, one may resample the active coordinates and keep the spectators identical, conditional on $X$. Their contribution to $J_X$ then cancels exactly. Such a factorization is not assumed for Wilson.

## 4. A differential cost at the same physical distance

Work on the product of quaternion spheres for $Y$ with the round metrics. For fixed $X=x$ let $\pi_x$ denote the density of $Y$ relative to Haar. Use the divergence $\operatorname{div}_{\pi_x} A=\pi_x^{-1}\operatorname{div}(\pi_x A)$ in the $Y$ variables. Choose a vector field $A=A(x,y)$ satisfying
$$
                     \operatorname{div}_{\pi_x} A=h(x,y).
$$
The fixed-cutoff condition is solvable. For the inward-padded readings $h$ is smooth in the cuts by integration against the free transfer at either end. In particular for $i\ge1$ this follows directly by differentiating the integral with a bounded insertion, at fixed lattice size. The spatial weights are smooth and all denominators strictly positive on compact spaces. Since $\pi_x h$ has integral zero, solve the ordinary Haar Poisson equation $\Delta u=\pi_x h$ on the product of spheres and take $A=\pi_x^{-1}\nabla u$. Equivalently expand in product spherical harmonics and divide all nonconstant modes by their nonzero eigenvalues. Smoothness gives convergence with all fixed derivatives. We need no bound uniform in volume on this solution.

Define the conditional Fisher information matrix
$$
        \mathcal I_{x,r}(y)=
          \operatorname{Cov}_{p_{x,y}}\!\left(\nabla_y\log K_r(y,V)\right).
$$
By (1) the conditional score is $\nabla_y\log p_{x,y}(V)=\nabla_y\log K_r(y,V)-\nabla_y\log K_{c+2r}(x,y)$. It has conditional mean zero given $(X,Y)$. With
$$
       S_A=h(X,Y)+
                 \langle A(X,Y),\nabla_y\log p_{X,Y}(V)\rangle,
$$
one has
$$
 \mathbb E[S_A\mid X,V]=0,\qquad
 \mathbb E[f S_A]=w_i,\qquad
 \mathbb E S_A^2=w_i+\mathbb E\langle A,\mathcal I_{X,r}(Y) A\rangle. \tag{9}
$$
The first identity integrates the divergence of $\pi_x p_{x,y}(v') A$ in $y$. The other two use conditional centering of the score. Subtract $m(X,V)$ from $f$ in the middle identity and apply Cauchy–Schwarz. For
$$
       B_{i,r}^{\rm F}
        =\inf_{\operatorname{div}_{\pi_x} A=h}
               \frac{\mathbb E\langle A,\mathcal I_{X,r}(Y)A\rangle}{w_i}
$$
this gives
$$
 \boxed{\displaystyle
       \frac{v-v_{i+r}}{v}\ge
            \frac{w_i/v}{1+B_{i,r}^{\rm F}}\ge
            \frac{1}{2(1+B_{i,r}^{\rm F})}.}                      \tag{10}
$$
The divergence and Fisher matrix in this test use derivatives only at the moving inner cut. The kernel in the Fisher matrix spans the full distance $r$. As $r$ increases before the anchor is reached, these matrices decrease in quadratic form order at fixed $x,y$, since the later cut is a common postprocessing given $X$ and its score is the conditional mean of the earlier score.

There is also a direct expression for this matrix in the original links. Transport the next spatial slice to the frame of $Y$ along the temporal links of that step, and denote by $Z$ its array projected onto the tangent spaces of the corresponding $Y$ links. For the right step,
$$
    \mathcal I_{x,r}(y)
       = b^2 \operatorname{Cov}\left(
             \mathbb E[Z\mid X=x,Y=y,V]\ \middle|\ X=x,Y=y\right). \tag{11}
$$
Indeed differentiate just the initial endpoint in the $r$-tick kernel. Its spatial half-weight contributes a deterministic gradient at $y$. The derivative of the only crossing containing $y$ gives $bZ$ in the common frame. The deterministic term cancels in covariance. In particular, (10) estimates the cost of retained directional force, allowing all other directions to be large.

## 5. Bounding the cost by derivatives on a single slice

There is an unconditional local upper estimate for the numerator in (10). Keep $A=A(X,Y)$, and let $\mathcal S$ be the divergence of this field in the $Y$ coordinates in the full Wilson density, all other links held fixed. Its projection on $(X,Y,V)$ is $S_A$. This follows by differentiating the marginal, or by integration by parts against tests of these cuts. Deleting all terms in the log weight independent of $Y$, write the remaining log weight as $\Phi$. The integrated divergence identity is
$$
 \mathbb E\mathcal S^2
   =\mathbb E\{\operatorname{tr}[(\nabla_Y A)^2]+
                      2|A|^2-\operatorname{Hess}_Y\Phi[A,A]\}.
$$
Indeed integrate one divergence against the other, commute the two covariant derivatives of $A$ and integrate the resulting derivative in the other index. The commutator gives the Ricci tensor, $2I$ on the product of unit three-spheres. The derivative of the weight in the second integration cancels the term from differentiating $A$ in $\langle\nabla\Phi,A\rangle$. The trace of the square is at most the squared Hilbert–Schmidt norm.

A face word is multilinear in its distinct quaternion inputs. Along the product geodesic with velocity $A$, every factor has first derivative of norm $|A_e|$ and second derivative of norm $|A_e|^2$ at zero, including inverted factors by conjugation. Thus each face contributes at most $b(\sum_{e\in f\cap Y}|A_e|)^2$ in absolute second derivative. Four spatial faces through each spatial link have at most four active factors each, and the two temporal faces have one active factor each. Therefore
$$
 \boxed{\displaystyle
    w_i+\mathbb E\langle A,\mathcal I_{X,r}(Y)A\rangle
      \le \mathcal E_i(A)
      :=\mathbb E\left[\|\nabla_Y A\|_{\rm HS}^2+(2+18b)|A|^2\right].} \tag{12}
$$
This bound is simultaneous in the number of links and in $r$. In fact, for any smooth $A$, without the divergence constraint, $\mathbb E\mathcal S^2\le\mathcal E_i(A)$. Integration by parts against $f$ and $\mathbb E[\mathcal S\mid X,V]=0$ yield
$$
   \frac{v_i-v_{i+1}}{v_i}\ge
   q_i:=\sup_{\mathcal E_i(A)>0}
        \frac{|\mathbb E\langle\nabla_Y f_i,A\rangle|^2}
             {v_i\,\mathcal E_i(A)}.                               \tag{13}
$$
Here $r=1$ is used for the smallest possible decrement. Unlike a polynomial projection, this test allows arbitrary smooth vector fields with a charge for the first derivative. In particular the choice $A=\nabla_Y f_i$ uses the full gradient and one Hessian. The estimate also allows dependence on the entire opposite cut $X$ without any derivative there.

For an interval of $k$ ticks put $q_i=1$ when $v_i=0$. Multiplying (13) gives a physical estimate
$$
 \boxed{\displaystyle
        v_{(j+1)k}\le v_{jk}\exp\left(-\sum_{i\in I_j}q_i\right).}   \tag{14}
$$
Thus a bound $\mathcal E_i(A)\le C D w_i$ for a divergence solution on a fixed fraction of positions would suffice, with any fixed $C<\infty$. Indeed integration by parts gives $|\mathbb E\langle\nabla_Y f_i,A\rangle|=w_i$, so $q_i\ge1/(2CD)$. This local sufficient condition can lose information compared with (10), which measures only the part reaching the distant cut.

## 6. Quantifiers and remaining obstruction

For each event family of [the qualitative test (21)](WILSON_RADIAL_OBSERVATION.md#8-a-qualitative-test-with-no-common-constants-in-one-fixed-box), one may use any one of these sufficient conditions, with $R$ and the lower bound allowed to depend on the family.

* Use (4) with $r=\lfloor k/2\rfloor$ and require the ordered $\limsup_n\liminf_P\liminf_D$ of the average of $B_{j,r}^2$ to be positive.
* At $i=jk,\ r=k$, use the same positivity for the average of the right side of (7), optimized over couplings, or of $1/[2(1+B_{i,k}^{\rm F})]$ from (10). Use a cost fraction of one at zero variance.
* Use the same positivity for $n^{-1}\sum_{i<nk}q_i$ from (14).

The first proves (21) directly. In the others each fixed family gets $v_{nk}\le e^{-\eta n}$ along the good lengths, in ordered upper limit with some $\eta>0$. The reflected spectral argument in §§5 and 8 of the moving-cut proof therefore gives the same qualitative conclusion under its hypotheses. The last two alternatives concern variance contraction. They do not assert the original sign affinity is large.

Conversely, on a family with positive spectral weight at arbitrarily low positive energies as constructed in §8 there, for every fixed $R$ all three nonnegative averages have to be small simultaneously in the ordered lower limits as $n$ grows. Indeed on the subsequence for a band of upper edge $M$, $v_{nk}\ge c_M e^{-2M nR}$ with $c_M>0$ independent of $n$. Compare (14), the product of the contractions from (7) or (10), and the product following (20) there using (4) and $\psi(t)\ge t/4$. First take the two cutoff limits along the favorable subsequence for that band, then take $n$ large and $M$ small. This comparison allows arbitrary smallness of $c_M$. In particular the annular obstruction (8) concerns the **squared displacement weighted** law even when unweighted displacement would be negligible.

The remaining question is whether the ordinary Wilson laws permit couplings of bounded one-endpoint cost on enough of the tilted mass in (4), or permit a bounded Fisher cost in (10), or force enough response in (14). Neither positivity nor the local Hessian count alone answers it. Section 7 shows why even a very small normalized trace at the period of the experiment does not answer this question for abstract transfers.

## 7. A comparison showing the strength of (21)

Here is a limitation of the dynamical strategy. On a family of **finite-state** positive self-adjoint transfers there are all of the following properties at once.

1. The normalized trace at the full period tends to one. All nonconstant modes have physical energy tending to infinity.
2. For a single time-even event and its one-unit difference, $v_i\to1/2$ uniformly out to every fixed physical distance in the ordered limits.
3. With the Gaussian observation of a coded intermediate state defined below, the omitted endpoint risks vanish, yet the analogue of $\overline W$ tends to zero for every fixed $n,R$.

These transfers have no Wilson spatial action. The example distinguishes the task of controlling two-cut prediction from establishing a spectral gap. It uses the ordinary positive transfer, reversal, an exact intermediate Markov state, very little entropy per cut site and the two endpoint risks. The Gaussian observation of that state is a noisy code. The Wilson identity giving **exact** Markov screening by the noisy output at $b$ is an additional structure absent here.

### The transfer

Let $P,D$ be positive integers tending to infinity in the prescribed order, $L=PD$, $s=D\sqrt P$, $N$ the smallest even integer at least $\exp(s\log s)$, $m=\lceil\log N\rceil$ and $d=m^4$. Work at sufficiently large $s$. On $N$ vertices choose $d$ independent uniform permutation matrices $P_j$. Set
$$
 M=\frac1{2d}\sum_{j=1}^d(P_j+P_j^\top),\qquad
 B=(1-N^{-1})M+N^{-1}\mathbf J,\qquad Q=B^2,
$$
where $\mathbf J$ has all entries $1/N$. Thus $Q$ is symmetric, entrywise strictly positive, stochastic and positive semidefinite. The two half-ticks have transition $B$.

We can choose the permutations so that
$$
       \|M|_{\mathbf1^\perp}\|\le m^{-1/2},
       \qquad
       \text{a fraction }1-o(1)\text{ of roots has a tree to depth }
               H=\lfloor s/100\rfloor .                            \tag{15}
$$
For the norm, take the trace of the $2m$-th power on the orthogonal complement. In the expansion with independent summands $(P_j+P_j^\top)/2$, a word containing a singleton index has expectation zero by independence and centering on this subspace. The remaining words use at most $m$ distinct indices. There are at most $m d^m(2m)^{2m}$ such words before normalization, and each product has norm at most one. Markov's inequality bounds the failure probability by $N m(4/m)^m=o(1)$.

For the tree property expose all labeled edges from a uniform root through vertices of depths below $H$. The labels are the permutations and their inverses. Skip the already known inverse of the arrival step. Until a collision, every other query exposes a new value or inverse value of a uniform permutation among at least $N-K$ unused possibilities, with $K=(2d)^{H+2}$ an upper bound on the number of queries and discovered vertices. The chance of hitting an old vertex at some query is at most $K^2/(N-K)=o(1)$ since $\log K/\log N\to4/100$. This bounds the expected fraction of bad roots. Markov's inequality and the norm estimate give a simultaneous deterministic choice. Edges with both ends on the last level need not be exposed. Every nonbacktracking path from a good root of length at most $H$ is a unique shortest path between its endpoints. The same is true for every subpath by replacement.

The eigenvalues of $Q$ off constants are at most $1/m$. Thus physical energies are at least $D\log m$ and
$$
    1\le z(t)=\operatorname{Tr}Q^t\le 1+N m^{-t},\qquad
    |N Q^t(u,v')-1|\le N m^{-t}.
$$
The second estimate follows by operator norm. Both errors go to zero for $t\ge 3s$.

### Reading the center from two distant endpoints

Use the ordinary time-$L$ ring of $Q$ with the intermediate $B$ states included. Fix $n,R$ and consider the whole arc comprising the three-unit central slab and $nk+1$ ticks on each side. Its tick length is $t_0=3D+2nk+2$. At sufficiently large fixed $P$ depending on $n,R$, for large $D$ one has $2t_0\le H$ and $L-t_0\ge3s$. Relative to the stationary open path the arc has density
$$
                   N Q^{L-t_0}(u,v')/z(L)=1+o(1)
$$
uniformly in its endpoints. On the open path the probability of any refresh from $\mathbf J$ is at most $2t_0/N$, and the probability of any immediately reversed label in the $M$ steps is at most $2t_0/(2d)$. Along with (15) this shows that with probability tending to one, **every subarc** in this experiment can be read from its endpoints by following the unique shortest path. In particular this recovery is simultaneous at all the positions tested.

Let $A$ be the event that the state at time $D$ belongs to the first $N/2$ vertices. It is invariant under reversal of the interval $[0,2D]$. Use $F=\mathbf1_A-\tau_D\mathbf1_A$ in tick notation, where $\tau_D$ is the one-physical-unit shift. The open-chain bound on the second eigenvalue shows $\mathbb E F^2=1/2+o(1)$, also on the ring. A bounded predictor reading the geodesic between the two cuts is correct on the common good event. Hence $v_i=1/2+o(1)$ uniformly by optimality of conditional expectation. The same conclusion holds for the pair of intermediate half-tick states just outside those cuts.

To test a Gaussian record, encode each of the two intermediate states by its binary digits in signs, repeating each digit $32$ times. Observe the concatenation $Z$ by $\sqrt{\sigma}Z+G$ with independent standard Gaussian coordinates. This needs $O(\log N)$ coordinates and may be padded by zeros to the original $24L^3$. Use $b=\log D$ and $\sigma_+\ge b/2$. The union bound for decoding by the sign of each repeated sum gives error at most $2\lceil\log_2 N\rceil e^{-16\sigma_+}=o(1)$ at fixed $P$. At $\sigma_-=0$ the observation is independent. More generally for $\sigma_-=o(b/L^{3/2})$ the conditional relative entropy to pure noise is $O(\sigma_-\log N)=o(1)$ uniformly in the field. The high endpoint also has the averaged risk property for arbitrary unit bounded central readings, by exact Markov screening at the intermediate discrete states, telescoping as in the moving-cut argument, and the decoding error.

For the test $F$ above, $v_{jk}-V_l(\sigma_+)=o(1)$ uniformly over the block. The variance estimate (20) in the moving-cut note forces the squared affinity at the high endpoint to tend to zero since $v_{jk}\to1/2$. At the low endpoint it tends to one, by the same uniform relative entropy bound under both tilts. This proves the third property. The physical obstruction is the possibility of reconstructing a trajectory from two endpoint records even though each record alone loses the central bit. Indeed the same $N m^{-t}$ estimate gives the latter conclusion at separations $\ge3s$ in ticks, and for the one-bit event here at any fixed positive physical separation the operator norm bound $m^{-t}$ suffices for its one-cut prediction variance on the open chain. The long exterior transfers the one-bit assertion to the ring.

## 8. Checks

Run from the project root

~~~sh
python3 -B -W error scripts/check_wilson_radial_persistence.py | diff -u data/wilson_radial_persistence.json -
~~~

The finite-state calculations use positive symmetric transfers and exact enumeration of the four cut variables up to floating-point roundoff. A separate circle calculation checks the score identities with a nonuniform density. A small permutation model checks the reconstruction rule on actual tree neighborhoods. The checks cover the algebra of the estimates and illustrative models. They do not prove the Wilson inequalities or the limiting input.
