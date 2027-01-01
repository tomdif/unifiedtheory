# The leading adjoint energy floor from independent isotropic observations

27 December 2026 · Proof for review · [Parallel sections](WILSON_PARALLEL_SUBSPACE.md) · [Large boxes](WILSON_COVARIANT_ENERGY_DENSITY.md)

## 1. A bound uniform in all predictors

On an open $d$-dimensional cube of $l^d$ vertices, $d\ge2$, take independent unit quaternion links with one-link densities against probability Haar
$$
                 \frac{\exp(\kappa_e Q_e\cdot U_e)}
                      {\int\exp(\kappa_e Q_e\cdot u)\,du},\qquad
                 0\le\kappa_e\le B,\quad |Q_e|=1 .
$$
Use all internal nearest-neighbor edges with free ends. Let $\lambda$ be the least eigenvalue of the adjoint difference form, with $\operatorname{Ad}_U v=U v U^{-1}$ on imaginary quaternions. For every $\epsilon>0$,
$$
  \boxed{\displaystyle
      \lim_{l\to\infty}\limsup_{B\to\infty}
           \sup_{\kappa,Q} \Pr\{B\lambda\le 8(d-1)-\epsilon\}=0 .}    \tag{1}
$$
The constant is optimal in this ordered limit, attained in probability at $\kappa_e=B$, $Q_e=1$. In four dimensions it gives 24, or $2/b$ to leading order as a lower bound for the last precision $B=12 b$. This is the energy of an adjoint vector on the sampled background.

For any **fixed** internal edge list, write $p_a$ for this law centered at identity with parameter $a$. It has a useful approximate convolution representation,
$$
   \sup_{0\le a\le B}
       \|p_a-p_B*p_{aB/(B-a)}\|_{\rm TV}\longrightarrow0,             \tag{2}
$$
where $p_\infty$ is a point mass at identity. This will allow a fresh fluctuation at full precision on every link.

## 2. Proof of the convolution approximation

For $a\to\infty$, the law of $\sqrt a\log U$ at $p_a$ converges in TV to the standard Gaussian on $\mathbb R^3$. Its unnormalized density in that coordinate is
$$
         \mathbf1_{|x|<\pi\sqrt a}
             e^{-a(1-\cos t)}(\sin t/t)^2,\qquad t=|x|/\sqrt a .
$$
Use $1-\cos t\ge2t^2/\pi^2$ on $[0,\pi]$ and dominated convergence. In particular $\mathbb E_{p_B}|\log U|\le C/\sqrt B$.

For a sequence $B\to\infty$ extract $a/B\to\rho\in[0,1]$, put $c=aB/(B-a)$ and first take $\rho>0$. Draw $X,Y$ independently from $p_B,p_c$. The variable $\sqrt B\log Y$ converges weakly to $N(0,(\rho^{-1}-1)I_3)$, including variance zero. For bounded $w$ the conditional law of $\sqrt B\log(X\exp(w/\sqrt B))$ tends in TV to $N(w,I_3)$ uniformly on each compact set of $w$. Indeed at $z$ its density is the same normalized expression for $p_B$ with the chord exponent replaced by
$$
       -B\big(1-\operatorname{Re}(\exp(z/\sqrt B)\exp(-w/\sqrt B))\big)
                         \longrightarrow -|z-w|^2/2 .
$$
The Jacobian in $z$ is unchanged. For any convergent sequence of $w$ this gives pointwise convergence to the normalized translated Gaussian, hence $L^1$ convergence by integration of the minimum with the limit. Compactness gives the uniform assertion. Tightness removes the truncation of $\sqrt B\log Y$. The Gaussian mixture converges in TV since its densities converge pointwise by weak convergence of the shifts and have integral one. The resulting covariance is $\rho^{-1}I_3$, also the TV limit for $\sqrt B\log U$ at $p_a$.

For $\rho=0$ one has $\|p_c-p_a\|_{\rm TV}\to0$. For bounded $a$ this follows by continuity and $c-a\to0$, and along subsequences with $a\to\infty$ it follows from the same Gaussian limit and $c/a\to1$. A translation by an element of angle $\theta$ changes $p_c$ in $L^1$ by at most $C\sqrt{1+c}\,\theta$, by integrating the derivative along the translation. The $L^1$ norm of that derivative in a unit direction is at most $c\mathbb E_{p_c}|\sin(|\log U|)|\le C\sqrt{1+c}$ by the scaled density bound for $c\ge1$ and the elementary bound otherwise. Hence convolution by $p_B$ costs at most $C\sqrt{(1+c)/B}=o(1)$. These subsequence arguments prove (2) uniformly. At any fixed number of links the joint replacement costs at most the sum of these one-link errors.

## 3. Counting the surviving directions

Condition on all the second factors and centers in (2). We may thus prove the required uniform upper probability for fields $X_e W_{B,e}$ with arbitrary deterministic $W_B$ and independent central $X_e$ at parameter $B$. For each fixed $l$ choose a sequence approaching the limsup and take subsequences so $W_B\to W$ and the [parallel-section argument (1)](WILSON_PARALLEL_SUBSPACE.md#1-a-finite-graph-limit-allowing-moving-backgrounds) applies. Its $\xi$ are independent standard normal three-vectors. If $h=\dim\ker D_W$ is zero, the limiting probability is zero.

Otherwise take a unit parallel section $f$, and write $v_x=\sqrt n f_x$ with $n=l^d$. In edge space let $J_f$ consist of lists perpendicular to $v_x$ on each $xy$. The map $D_W$ takes vertex lists parallel to $v$ to lists parallel on the corresponding edges, and perpendicular lists to perpendicular ones. Thus
$$
  \dim(J_f\cap\ker D_W^*)\ge2m-2n,\qquad
       \dim(J_f\cap T)\ge 2(m-n)-3,
$$
where $m=d(l-1)l^{d-1}$ and $T$ is the limiting projection space in that argument. In fact only the $2n$ perpendicular input coordinates impose constraints within $J_f$. The covariance of $(\xi_e\times v_x)_e$ is the projection onto $J_f$. After projection onto $T$ it has at least $2(m-n)-3$ eigenvalues one and all eigenvalues between zero and one. Consequently
$$
     \mathbb E\,4\|\operatorname{proj}_T(\xi_e\times f_x)_e\|^2
          \ge \frac4n(2(m-n)-3),\qquad
     \operatorname{Var}\left(4\|\operatorname{proj}_T
                                  (\xi_e\times f_x)_e\|^2\right)
                            \le C_d/n .
$$
In an orthonormal basis of $\ker D_W$ test the at most three coordinate units and at most three normalized pair sums. Polarization and Chebyshev bound the norm of the centered symmetric form by $\epsilon/3$ except with probability $C_d/(n\epsilon^2)$. Its mean has the stated lower bound **in all directions**. As $m/n=d(1-1/l)$, the right side of (1) of the parallel-section argument, at threshold $8(d-1)-\epsilon$, tends to zero. This proves (1).

For constant identity centers and full precision use [the equality limit (2)](WILSON_PARALLEL_SUBSPACE.md#2-a-flat-background-and-a-gaussian-comparison). There are $m-n+1$ independent unit-variance cycle coordinates per color. The same polarization calculation controls both sides of the squared norm about $8(m-n+1)/n$. This proves optimality. The supremum on the left of (1) permits an arbitrary mixture of predictors by conditioning, as long as at fixed predictors the links are independent. The proof does not use a small-curvature assumption on the predictors.
