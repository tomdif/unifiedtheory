# What equality forces at the sphere

28 December 2026 · Analytic proof for review · [Ball experiment](WILSON_BALL_RESPONSE_CRITERION.md) · [Pair estimate](WILSON_BALL_PAIR_RIGIDITY.md) · [Bounded shell experiment](WILSON_SHELL_RESAMPLING.md)

## 1. A signed limit

Use the four-dimensional tori of the ball experiment, with $R\to\infty$ ticks per radius. Allow zeroing any fixed subset of the single-link residual projections $Q_i$ on each torus. Let $x_i$ denote the link midpoint in ticks. For a real profile $v$ write $v_{zi}$ for the average of its values at the endpoints in coordinates $(x-z)/R$. Use all lattice centers $z$. Write
$$
 \begin{gathered}
 p=(1-|x|^2)_+,\quad U=\{|x|<1\},\quad I=\int p=\pi^2/6,\quad
 B=R^2\sum_i Q_i,\qquad A_z(v)=R^2\sum_i v_{zi}Q_i,\quad A_z=A_z(p),\\
 Z_z=2A_z(1+A_z)^{-1},\qquad D=\tfrac12\sum_z\langle h,Z_z h\rangle,\qquad
 W=\sum_z\langle h,A_z h\rangle=S\langle h,Bh\rangle,\qquad S=\sum_xp(x/R).
 \end{gathered}
$$
Suppose for a sequence of real readings $h$ that
$$
                  W>0,\qquad q=\|Bh\|^2/\langle h,Bh\rangle\to0,
                  \qquad 2D/W\le 1+o(1).                           \tag{1}
$$
Here all norms and pairings of readings use the actual equilibrium measure. Then for every fixed compactly supported smooth $w$,
$$
 \boxed{\displaystyle
 \frac{R^2}{W}\sum_{z,i} w_{zi}\langle Q_i h,Q_i Z_z h\rangle
     \longrightarrow
 \frac1I\left(\int_U w\,dx-\frac14\int_{\partial U}w\,d\sigma\right).}       \tag{2}
$$
For a general $w$ this statement uses the **average of the left side over signed permutations of the profile**. No averaging is needed for a radial test. Periods are large enough for the supports and their correlations to fit without competing periodic images. Radial continuous piecewise smooth Lipschitz tests with finitely many spherical breaks work as well.

The bulk term has total weight $+3$ and the surface term has total weight $-3$. Equation (2) asserts convergence on the indicated tests. No uniform bound on the total variation of the discrete measures is assumed. The surface term can in fact occur on [growing bare boxes](WILSON_BARE_BALL_PAIRS.md), with the indicated order of limits and truncation. It does not by itself contradict gauge invariance.

## 2. Recovering the mixed form

For fixed profiles as above, invariant under signed permutations, put
$$
 X_v=\sum_z\|A_z(v)h\|^2,\qquad
 L(v,w)=\tfrac18\int\nabla v\cdot\nabla w,\qquad M(v)=\int v^2 .
$$
The [matched overlap bound](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms) gives
$$
 X_v\le R^4\big((L(v,v)+o(1))\langle h,Bh\rangle+
                                      (M(v)+o(1))\|Bh\|^2\big).       \tag{3}
$$
Its proof for signed profiles uses half the squared difference of translates. Each spherical break has a crossing layer of $O(R^3(|u|+1))$ points for shifts $1\le|u|=o(R)$, with difference $O(|u|/R)$ there. Away from the layers use the first derivative and uniform continuity on each closed piece. A nonzero compactly supported profile loses strictly in autocorrelation at nonzero macroscopic shifts. The identically zero case is immediate.

There is an exact remainder at the critical rate,
$$
 X_p-3W+4D=\sum_z\|(A_z-Z_z)h\|^2+
                    \sum_z\langle h-Z_z h,A_z(h-Z_z h)\rangle .     \tag{4}
$$
On the spectral variable $x$ the two terms are $x^2(x-1)^2/(1+x)^2$ and $x(x-1)^2/(1+x)^2$. Since $L(p,p)=I$ and $S/R^4\to I$, (1), (3) and (4) give $X_p/W\to1$, $D/W\to1/2$ and both remainders are $o(W)$. Apply (3) to $p\pm t w$ for fixed $t>0$. Drop the nonnegative $t^2 X_w$ on the left. The limiting upper and lower bounds on $\sum_z\langle A_z h,A_z(w)h\rangle/W$ differ from $L(p,w)/I$ by at most $t L(w,w)/(2I)$. Send $t$ to zero. Replacing $A_z h$ by $Z_z h$ costs $o(1)$ by (3)–(4). The resulting pairing is exactly the left side of (2) by idempotence. Finally $-\Delta p=8\,1_U-2\,\sigma_{\partial U}$ distributionally. This proves (2), applying the argument to the symmetrized test if needed.

## 3. Localization of the singularity

For every fixed $0<t<1$ one has
$$
 \begin{aligned}
 \frac{R^2}W\sum_{|x_i-z|\le(1-t)R}\|Q_i(Z_z h-h)\|^2&\to0,\\
 \frac{R^2}W\sum_{|x_i-z|\ge(1+t)R}\|Q_i Z_z h\|^2&\to0,\\
 \frac{R^2}W\sum_{(1-t)R<|x_i-z|<(1+t)R}\|Q_i Z_z h\|^2&\to+\infty .
 \end{aligned}                                                       \tag{5}
$$
The first line follows directly from (4) since the profile is bounded below there. The second follows from the [separated mixed difference bound](WILSON_BALL_MIXED_DIFFERENCES.md#2-exterior-localization). For the last line use $w=(1-||x|-1|/u)_+$ with fixed $0<u<t$. It is supported on the stated links in endpoint convention for large $R$. The left side of (2) tends to $-3+O(u)$, whereas
$$
   \frac{R^2}W\sum_{z,i} w_{zi}^2\|Q_i h\|^2
      \le\frac{\sum_x w(x/R)^2}S
          \longrightarrow M(w)/I=8u+O(u^3).
$$
Use Cauchy–Schwarz and let $u$ decrease after refinement. This gives the last line even without using the first two. The divergence concerns the *unweighted* update rates. The rate profile $p$ vanishes at the sphere.

For truncations to the outer cube in [the bare example](WILSON_BARE_BALL_PAIRS.md#2-the-boundary-energy-is-small), one may also restrict (2) to centers whose enlarged test cubes are contained. The omitted $Z_z h$ have total squared norm $o(W)$ by $\|Z_z h\|^2\le\langle h,A_z h\rangle$ and the boundary strip estimate, while $X_w=O(W)$. The argument for divergence then applies to the contained centers alone.

## 4. A check in the Maxwell model

Use the [Gaussian construction](WILSON_MAXWELL_BALL_RESPONSE.md#3-sharp-response-and-possible-saturation) on a cube strictly containing the test supports. Take a one-particle input with codifferential a constant one-form $e\ne0$. Its response is $d(p e)/6$ in the one-particle space since this is its projection onto the active ball and has rate one. For radial $w$,
$$
 \frac{\langle d(w e)/6,d(p e)/6\rangle}{I|e|^2/6}
   =\frac1{8I}\int\nabla p\cdot\nabla w .
$$
Indeed the angular mean of $|e|^2-(e\cdot n)^2$ is $3|e|^2/4$. In the bulk $\delta d(p e)/6=e$. At the sphere the derivative also contains $-(e-(e\cdot n)n)\,\sigma_{\partial U}/3$, giving exactly the missing weight. Thus the sign in (2) agrees with an explicit massless model. The remaining question is how much of this response the interacting physical Wilson measure permits.
