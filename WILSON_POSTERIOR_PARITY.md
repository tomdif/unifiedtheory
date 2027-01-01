# A parity constraint visible at small Gaussian observation strength

31 December 2026 (New York) · Counterexample for review · [Gaussian response](WILSON_POSTERIOR_RESPONSE.md) · [Opposite-cut kernels](WILSON_INTERIOR_CONTINUATION.md)

## 1. Which implications fail

Use $4\mid N$, $b\asymp\log N$, $m=N/2$. In the example the spatial graph consists of $n\asymp N^3$ **disjoint squares**. The temporal weight is the ordinary $SU(2)$ Wilson crossing weight. The spatial law imposes a **nonlocal constraint** on the square holonomies. Section 8 permits a smooth positive spatial density at each mesh. The graph and spatial law both differ from those of the four-dimensional Wilson problem. In particular this example makes no claim about a local Wilson action on a cubic spatial lattice.

Use the gauge-projected transfer $Q$ in Perron units, $z(t)=\operatorname{Tr}Q^t$, and the ordinary time-$N$ ring of this model. Define the observer exactly as in the [Gaussian response experiment](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures). At one step transport the upper cut into the lower frame by the temporal links. Write $X,Y$ for the two resulting arrays of unit quaternions, $W_{t,e}$ for the temporal plaquette half-trace at step $t$ on edge $e$, and $Z=X+Y$. With $G$ standard real Gaussian in dimension $16n$, independent of the ring, set
$$
 O_s=\sqrt{s}\,Z+G,\qquad
 r(s)=\mathbb E_*\|\operatorname{Cov}_*(\Psi(X),Z\mid O_s)\|_{\rm HS}^2,
 \qquad I(s)=\int_0^s r(u)\,du .
$$
Here $*$ denotes the periodic law and $\Psi$ is its unit opposite-cut feature, specified in §4. We obtain
$$
 \begin{aligned}
 z(N/4)&\longrightarrow 2,\\
 \sup_{\sum_e d_e^2=1}
   \operatorname{Var}_*\left(N^{-1/2}\sum_{t=0}^{N-1}\sum_e d_e W_{t,e}\right)
    &\le C/b^2,\\
 r(0)&=0,\qquad |r^{(j)}(0+)|\le C_j e^{-cN}
                     \quad\text{for each fixed integer }j\ge1,\\
 \sup_{s\ge b^{-2}} |I(s)-1/2|&\longrightarrow 0 .
 \end{aligned}                                                       \tag{1}
$$
Thus even the susceptibility bound (10) there with $\gamma=2$, plus control of every fixed-order derivative at zero, permits essentially all of the variance of the feature to be recovered by $s=b^{-2}$. The constants are uniform in $N$ at a fixed choice of the large numerical parameter below. No uniformity in derivative order is asserted.

## 2. One square and the crossing integral

Orient the four edges cyclically. Write $P(x)=\operatorname{Re}(x_1x_2x_3x_4)$, using real quaternion coordinates. This is multilinear even for inputs off the unit sphere. Label two gauge orbits by $\xi=\pm1$. Their representatives have the first three links equal to $1$, the fourth equal to
$$
         H_+=1,\qquad H_-=\exp(\mathbf i L/\sqrt b).
$$
Here $L\ge1$ is fixed sufficiently large, and we work eventually with $L/\sqrt b\le1$. The label is a function of $P$. Use independent probability Haar rotations at all four vertices to sample a representative of each orbit.

For two labels $\xi,\eta$ let $x,y$ start at the displayed representatives and transform $y$ by four vertex rotations, $y^g_j=g_j y_j g_{j+1}^{-1}$ with cyclic indices. Define
$$
  A=\sum_{j=1}^4(1-x_j\cdot y^g_j),\qquad
  K_{\xi\eta}=\int e^{-bA}\prod_{j=1}^4 dg_j .
$$
The dot denotes real Euclidean inner product. This symmetric integral does not depend on the choice of either representative. Its normalized integrand is the conditional law of the temporal rotations given these two orbits. We will use
$$
  c_L b^{-9/2}\le K_{\xi\eta}\le C b^{-9/2},\qquad
  \mathbb E[(b A)^2\mid \xi,\eta]\le C_L .                           \tag{2}
$$
Indeed, $g_1$ and the three successive relative rotations $g_jg_{j+1}^{-1}$ for $j=1,2,3$ are independent Haar before the tilt. Dropping the fourth price and integrating the other three proves the upper bound, also at coefficient $b/2$. For a single price this uses $\int e^{-b(1-\operatorname{Re}h)/2}\,dh\le C b^{-3/2}$ from the angle density proportional to $\sin^2 u$. Restricting each relative rotation to angle at most $1/\sqrt b$ has probability at least $c b^{-9/2}$. The fourth chord is then at most $(2L+3)/\sqrt b$ by the triangle inequality, giving the lower bound. The moment follows from $t^2e^{-t}\le C e^{-t/2}$ and the two integral estimates. For $++$ the constants of the lower and moment bounds are independent of $L$.

Write
$$
 \log K_{\xi\eta}=c_0+h(\xi+\eta)+J_0\xi\eta,\qquad
 J_0=\tfrac14\log(K_{++}K_{--}/K_{+-}^2),\qquad \rho=\tanh J_0 .
$$
For a suitable fixed $L$ there is a $\delta>0$ independent of $N$ with
$$
                         \delta\le\rho\le1-\delta .                   \tag{3}
$$
To see the positive lower bound, for unlike labels the distance between the products of the four links is $|1-H_-|\ge L/(2\sqrt b)$. It is at most the sum of the four chords. By Cauchy–Schwarz $bA\ge L^2/32$. Keep half the exponent and use the upper bound above to get $K_{+-}\le C b^{-9/2}e^{-L^2/64}$. For $--$ make the same three small relative rotations as in (2) and restrict $g_1$ to angle $1/L$. The additional change of $H_-$ by conjugating with $g_1$ has chord at most $2|1-g_1||1-H_-|\le 2/\sqrt b$. Hence $K_{--}\ge c L^{-3}b^{-9/2}$. Together with the $++$ lower bound these give the first inequality in (3) for large fixed $L$. Equation (2) gives the second. We take $L$ large enough also for §6.

## 3. The spatial constraint and the exact transfer

Set
$$
       k=\left\lfloor\frac{\log N}{4\log b}\right\rfloor,\qquad
       M=\lfloor N^3/k\rfloor,\qquad n=Mk .
$$
Eventually $k\ge3$. Divide the $n$ labelled squares into $M$ blocks of size $k$. Let $\mathcal C$ be the subgroup of sign words $\xi$ for which the product of signs in **every block is the same**. Denote this common sign by $B(\xi)$. Under the uniform probability on $\mathcal C$, $B$ is fair. Given $B$, the blocks are independent uniform words with the specified parity. In particular any two distinct sites have independent fair labels, even given $B$.

Let $\mu$ sample this word and then the independent orbit measures. Take it as the reference measure on cuts. Use the crossing factors $e^{-bA}$, integrating the temporal rotations independently for each step and square. Include the spatial factor $\exp(-h\sum_i \xi_i)$ at **each end** of a step. After projection and a constant normalization the kernel with respect to $\mu$ is
$$
             Q(x,y)=\frac{\exp(J_0\sum_i\xi_i\eta_i)}{Z_1},
        \qquad
             Z_1=\mathbb E_{D\ {\rm uniform\ on}\ \mathcal C}
                                  \exp(J_0\textstyle\sum_i D_i).     \tag{4}
$$
Here $\xi,\eta$ are the labels of $x,y$. The extra half weights exactly cancel the two linear terms of $\log K$ from §2. This is a positive symmetric Markov kernel since multiplication by a fixed word permutes $\mathcal C$. It is positive semidefinite by expanding $\prod_i(1+\rho\xi_i\eta_i)$. It kills the orthogonal complement of the functions of the word.

The stationary chain has uniform initial word and independent increments $D=\xi\eta$ in the group. Each increment is a word of independent signs of mean $\rho$ conditioned to belong to $\mathcal C$. Write $\sigma=B(D)$. Given $\sigma$, the blocks of $D$ are independent, each with the biased product law conditioned on parity $\sigma$. Conditional on the word path the temporal prices are generated independently across steps and squares as in (2). Indeed, the cut rotations can be absorbed separately into the temporal rotations of each step. At one chosen step, conditional on the two words, the common-frame pair on each square has the two orbit measures multiplied by $e^{-b A}/K_{\xi_i\eta_i}$, with $A$ evaluated on the resulting pair. These conditional laws apply on the periodic ring as well. Only the distribution of the word path changes.

## 4. Spectrum and comparison with the stationary path

The group characters form a real orthonormal basis on the words. Each is a product of signs over a subset, restricted to $\mathcal C$, since linear functionals on a binary vector subspace extend to the ambient space. Its eigenvalue is its expectation on $D$. The eigenvalues for the constant and the common parity are $1$ and
$$
 \lambda=\mathbb E\sigma
     =\frac{(1+\rho^k)^M-(1-\rho^k)^M}
            {(1+\rho^k)^M+(1-\rho^k)^M}
     =\tanh(M\operatorname{arctanh}(\rho^k)).
$$
In particular $1-\lambda\le 2e^{-2M\rho^k}$ and $M\rho^k\ge N^{3-o(1)}$ by (3) and the choice of $k$.

In a block in which the subset contains $1\le l<k$ signs, its conditional expectation given $\sigma$ is
$$
                   \frac{\rho^l+\sigma\rho^{k-l}}{1+\sigma\rho^k}.
$$
Its modulus is bounded by some $a<1$ uniformly in $l$ for all sufficiently large $N$, since the numerator is bounded by $\rho+\rho^{k/2}$ and the denominator is at least $1-\rho^k$. A character using $r$ such partial blocks therefore has eigenvalue of modulus at most $a^r$. Whole blocks only insert a power of the common parity. Thus at most $2\binom Mr 2^{kr}$ distinct characters are represented with $r$ partial blocks. Denote the other eigenvalues besides $1,\lambda$ by $\lambda_\chi$. For integer $t\ge N/4$,
$$
 \begin{aligned}
  \sum_{\chi\ne1,B}|\lambda_\chi|^t
       &\le 2[(1+2^k a^t)^M-1]\le C e^{-cN},\\
  Q^t(x,y)&=1+\lambda^t B(\xi)B(\eta)+O(e^{-cN})                    \tag{5}
 \end{aligned}
$$
uniformly since the characters have modulus one. In particular $z(N/4)\to2$. The diagonal $Q^N(x,x)=z(N)$ is exactly constant. The ring cut marginal is $\mu$, so in the notation of the [opposite-cut calculation](WILSON_INTERIOR_CONTINUATION.md#2-a-bounded-quantity-controlling-the-unbounded-observable) we have $v=1$ and
$$
 \Psi(x)=Q^m(x,\cdot)/\sqrt{z(N)},\qquad
 \|\Psi(x)\|_2=1,\qquad \|\mathbb E_*\Psi\|_2^2=1/z(N).
$$
The projection of $\Psi(x)$ onto the unit function $B$ is $\lambda^m B(\xi)/\sqrt{z(N)}$ in that coordinate.

For a consecutive segment of $\ell\le 3N/4$ steps the periodic law relative to the stationary chain has density $Q^{N-\ell}(x_\ell,x_0)/z(N)$. Under the stationary law the probability of any parity change in that segment is at most $\ell(1-\lambda)/2$. Off this event the density differs from one by $O(e^{-cN})$ by (5), and everywhere it is bounded. The total variation distance is therefore $O(e^{-cN})$. The estimate persists for the temporal emissions and appended Gaussian observations by using the same conditional laws.

## 5. Uniform temporal susceptibility

First use the stationary law. All constants in the remainder may depend on the fixed $L$. For a single time step write $V_e=W_e-\mathbb E_{\rm stat}W_e$. Equation (2) bounds the second moment of each $V_e$ by $C/b^2$. To bound the covariance operator, condition on the increment $D$. The initial word is independent of $D$ and pairwise independent across squares. Thus temporal readings on distinct squares $i,j$ have zero conditional covariance, and their conditional means are functions only of $D_i,D_j$, respectively. These functions are affine in the corresponding sign with slopes of magnitude at most $C/b$ by (2).

For distinct sites in the same block, given $\sigma$, the one-site and two-site moments of $D$ are $(\rho+\sigma\rho^{k-1})/(1+\sigma\rho^k)$ and $(\rho^2+\sigma\rho^{k-2})/(1+\sigma\rho^k)$. Their conditional covariance is $O(\rho^{k-2})$. For different blocks it is zero. Removing the conditioning adds $O(1-\lambda)$ since the negative common parity has probability $(1-\lambda)/2$. The absolute covariance row sums for $V$ are consequently bounded by
$$
                     C b^{-2}[1+k\rho^{k-2}+n(1-\lambda)]
                             \le C' b^{-2}.                         \tag{6}
$$
The four edges on the same square use Cauchy–Schwarz directly. This proves the single-step bound for $\sum d_e V_e$ at $\sum d_e^2=1$.

Given the initial cut, the conditional mean $u(x)$ of that centered sum is a linear combination of the one-site characters $\xi_i$. Indeed each conditional expectation depends on the single initial label after integrating $D$ and the local rotations, and centering removes the constant. By symmetry the same function is the conditional mean given the terminal cut. Conditional Jensen and (6) give $\|u\|_2^2\le C/b^2$. For lag $j\ge1$ the stationary covariance is $\langle u,Q^{j-1}u\rangle$, bounded in modulus by $C a^{j-1}/b^2$ by §4. Each periodic covariance with $j\le N/2$ differs by at most $Cn e^{-cN}$ by the segment comparison, since the weighted sum has sup norm at most $4\sqrt n$. This comparison also covers the means when passing to covariances. Sum over lags using stationarity and symmetry of the scalar covariance around the ring. This proves the second assertion of (1).

## 6. A statistic recovering the parity from the noisy sum

For a single square take the unconstrained pair prior
$$
              \Pr(\xi,\eta)=e^{J_0\xi\eta}/(4\cosh J_0)
$$
and the conditional frame law of §3. For $s>0$ let $T=P(O_s/(2\sqrt s))$ on this square and $h_s=T-\mathbb E T$, centering in that unconstrained law. Conditional on the pair of actual cuts, independence of the noise on distinct links and multilinearity give $\mathbb E[T\mid X,Y]=P((X+Y)/2)$. Also
$$
          \mathbb E[h_s^2\mid \xi,\eta]\le C(1+s^{-1})^4             \tag{7}
$$
by bounding the absolute word by the product of link lengths and using independent noise conditional on the cuts.

For labels $++$, the expected midpoint price $1-P((X+Y)/2)$ is at most $C/b$ with $C$ independent of $L$. Indeed the midpoint word averages sixteen unit words formed by selecting either link on each edge. Each selected product differs from the pure $X$ product, here $1$, by at most the sum of the four pair chords. Its price is half its squared chord to $1$ and is at most $4A$. Apply (2). For labels $--$ the two pure words alone give a lower bound $2(1-\cos(L/\sqrt b))/16$ on the midpoint price since the other fourteen prices are nonnegative. Taking $L$ sufficiently large once and for all gives
$$
 a_s=\mathbb E(\xi h_s)=\mathbb E(\eta h_s)
    =\frac{1+\rho}{4}\big(\mathbb E[T\mid ++]-\mathbb E[T\mid --]\big)
       \ge c_L/b .                                                  \tag{8}
$$
The two mixed-label terms cancel by exchange symmetry. Put $d_s=\mathbb E(\xi\eta h_s)$.

On the stationary pair the label law is exactly the product of the unconstrained pair priors conditioned on both words belonging to $\mathcal C$. Given $B(\xi)=B(\eta)=\beta$, all blocks are independent. In one block multiply the $k$ centered readings $h_s$ and call this product $T_{\rm block}$. In the unconstrained product law impose both parity conditions with the factors $(1+\beta\prod_i \xi_i)(1+\beta\prod_i\eta_i)$. Independence gives
$$
    \mathbb E[T_{\rm block}\mid B(\xi)=B(\eta)=\beta]
                   =\frac{2\beta a_s^k+d_s^k}{1+\rho^k} .
$$
The conditional second moment is at most $[C(1+s^{-1})^4]^k$ by (7) and independence given all labels. Estimate the sign by thresholding the block average at $d_s^k/(1+\rho^k)$. By Chebyshev and (8) the error probability conditional on either equal parity is at most
$$
          \frac{[C b^2(1+s^{-1})^4]^k}{M}
                    \le N^{-1/2+o(1)}\qquad (s\ge b^{-2}).         \tag{9}
$$
Indeed the bracket costs at most $C'b^{10}$ and $M=N^{3-o(1)}$. The excluded unequal parities have probability $(1-\lambda)/2$. The segment comparison transfers the error estimate to the actual periodic pair. All constants here are uniform over the displayed strengths.

The sign predictor has mean square error at most four times its error probability. The posterior mean therefore satisfies $\mathbb E_*|\mathbb E_*[B\mid O_s]|^2=1-o(1)$ uniformly in (9). By the [fixed-prior identity (3)](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) and orthogonal projection onto the parity coordinate,
$$
 \frac{\lambda^N}{z(N)}\mathbb E_*|\mathbb E_*[B\mid O_s]|^2
       \le I(s)=\mathbb E_*\|\mathbb E_*[\Psi(X)\mid O_s]\|^2
                             -\|\mathbb E_*\Psi\|^2
       \le 1-\frac1{z(N)} .
$$
Both outer terms tend to $1/2$, proving the last assertion of (1).

## 7. All fixed initial derivatives

The initial parity is exactly independent of readings on fewer than $k$ squares of the pair. To verify this on the ring, in each block pick one square outside the read set. Flip its label at **every** time. This multiplies each word by a fixed word of common parity $-1$ and preserves the full projected path law by (4). It changes the initial parity and leaves the conditional distributions of all observed squares unchanged by §3. In particular $\mathbb E_*[B Z^\alpha]=0$ for total degree $|\alpha|<k$.

For a character $\chi$ define, with $t=\sqrt{s}$ and standard Gaussian measure $\gamma$,
$$
 f_\chi(t,h)=\mathbb E_*\left[
      \chi(X)\exp(t h\cdot Z-t^2\|Z\|^2/2)\right],\qquad
 A_\chi(t)=\int f_\chi(t,h)^2/f_1(t,h)\,d\gamma(h).
$$
The integrals are smooth at $t=0$ at each mesh by the likelihood bounds in the [fixed-prior proof](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity). They are even by changing $h$ to $-h$. Orthogonality gives
$$
           I(t^2)=\frac1{z(N)}
                   \sum_{\chi\ne 1}\lambda_\chi^N A_\chi(t),
               \qquad \lambda_B=\lambda .
$$
Each derivative of order $q$ in $t$ of the likelihood at zero is a polynomial of degree $q$ in $Z$. Thus $f_B$ vanishes to order at least $k$ at zero, and $A_B$ to order at least $2k$.

For every fixed $q$, $|A_\chi^{(q)}(0)|\le C_q(1+n)^q$ uniformly in $\chi$. Indeed $\|Z\|\le4\sqrt n$ and $f_1(0,h)=1$. Differentiating the quotient at zero gives a bound $C_q(1+\sqrt n\|h\|+n)^q$ before integration, and the Gaussian dimension is $16n$. For $j+1<k$ the $s$ derivative of order $j+1$ of $I$ at zero therefore has only the exponentially small remainder of (5), multiplied by a polynomial for fixed $j$. The conversion uses the order $2j+2$ Taylor coefficient in $t$ of an even smooth function. This proves the derivative bound on $r$ by $I'=r$. Finally $r(0)=0$ exactly by simultaneous gauge invariance, which kills the first cross moment of $\Psi$ with each link coordinate.

## 8. Positive smooth spatial densities at each mesh

The singular orbit support is dispensable if arbitrary nonlocal spatial weights are allowed. Here are details to separate this issue from spatial locality.

At fixed $N$ convolve $\mu$ independently on each link with a smooth positive central approximate identity on $SU(2)$, for example a density proportional to $e^{\operatorname{Re}u/\epsilon}$. The result $\mu_\epsilon$ is smooth, strictly positive and gauge invariant, and converges weakly to $\mu$. In the spatial half weights extend each sign to the smooth function
$$
      \xi(x)=\frac{2P(x)-1-\cos(L/\sqrt b)}{1-\cos(L/\sqrt b)} .
$$
Keep the same temporal crossing integrals and the same spatial half weights with this extension. Formula (4) describes their restriction to the original support only. On the full space take the continuous projected crossing kernel with these half weights and the original scalar normalization. Use $\mu_\epsilon$ as reference measure, equivalently inserting the square root of its density at both ends relative to Haar. Normalize again by the new Perron root. The kernel remains positive semidefinite by the exponential series for $e^{bX\cdot Y}$, gauge averaging and congruence by the spatial factors.

For fixed $N$ the new Perron root tends to one. Its lower limit is at least one by the Rayleigh quotient of the constant function in $L^2(\mu_\epsilon)$. Its upper limit is at most $(\operatorname{Tr}Q^{2p})^{1/(2p)}$ for every fixed integer $p\ge1$, by convergence of the finite cyclic integrals before the new normalization. Let $p$ tend to infinity. The powers of each fixed positive integer order of the normalized kernel converge uniformly in the two displayed endpoints to the powers using $\mu$, with the kernel extended as above. This follows by weak convergence of the product measures and compactness of the continuous family of integrands parametrized by those endpoints.

The physical cut density with respect to $\mu_\epsilon$ is now the normalized power diagonal, which has a positive lower bound for sufficiently small $\epsilon$ at this **fixed** $N$. Consequently the Gram kernel $J$ of the unit feature also converges uniformly. Temporal covariances and all the traces in (1) converge by finite integrals. For the observation statistics, the squared posterior norm can be written using the Gram kernel in a double integral of the two likelihoods divided by their mean likelihood. Thus $I(b^{-2})$ and each fixed initial derivative converge by Gaussian domination as in §7. The upper bound $I(s)\le1-\|\mathbb E_*\Psi\|^2$ also converges on its right-hand side.

For each $N$ choose $\epsilon$ sufficiently small to change the displayed trace, the susceptibility operator norm, $I(b^{-2})$, the last upper bound and the derivatives through order $N$ by at most $e^{-N}$. The fixed-mesh convergence justifies this finite choice. Monotonicity of $I$ gives (1) throughout the same strength interval. No uniform bound on the spatial potential or its range results from this smoothing. A positive-strength estimate for the actual Wilson model must use additional properties beyond the trace bound, susceptibility and initial derivatives.
