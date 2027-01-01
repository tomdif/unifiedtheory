# Upper bounds on distinct Wilson pairs from the neutral trace

28 December 2026 (New York) · Analytic proof for review · [Pair identity](WILSON_TWIST_PAIR_DEFICIT.md) · [One cube](WILSON_TWIST_CUBE_PROPAGATION.md) · [Checks](scripts/wilson_twist_cube_checks.py)

## 1. A bound at two integer clocks

Use the positive Wilson transfer on a fixed spatial rectangle, in Perron units, with eigenvalues $\lambda_{\sigma,i}$ in center character $\sigma\in(\mathbb Z/2)^3$. Write $z_\sigma(t)=\sum_i\lambda_{\sigma,i}^t$, $z(t)=\sum_\sigma z_\sigma(t)$, and $u(t)=z_0(t)-1$. In particular $\lambda_{0,1}=1$. All time powers below are integers unless specifically taking a physical limit. The [excess to be bounded](WILSON_TWIST_PAIR_DEFICIT.md#1-a-test-without-a-twisted-double-length-partition) is
$$
 R(s)=\frac{\sum_a Z_a(s)^2}{8Z(2s)}-1
     =\frac{\sum_\sigma D_\sigma(s)}{z(2s)},\qquad
 D_\sigma(s)=\sum_{i\ne j}(\lambda_{\sigma,i}\lambda_{\sigma,j})^s .
$$
Here $Z_a$ is the Wilson integral with temporal center twist $a$, and $Z$ is ordinary. In particular $D_0(t)=z_0(t)^2-z_0(2t)$.

Let $0<b<1/4$, $s$ a positive integer and $1\le t\le (1-4b)s/2$ an integer. The parameter $b$ in this note is a spectral cutoff independent of the Wilson coefficient $\beta$. Then
$$
 \begin{split}
   D_\sigma(s)&\le \frac{D_0(t)}{1-e^{-bs}}
                       +e^{-b(s-t)}z_0(t)^2,\\
   R(s)&\le D_0(s)+7\left(\frac{D_0(t)}{1-e^{-bs}}
                       +e^{-b(s-t)}z_0(t)^2\right).                 \tag{1}
 \end{split}
$$
The high-energy term is independent of the dimension of the cut space. Under the common compact trace extraction at positive physical clocks, at a fixed physical length $S$ this gives
$$
             \boxed{R(S)z(2S)\le D_0(S)+7D_0(S/2).}               \tag{2}
$$
The left side may be taken as a limsup of the products if only the neutral traces are extracted. Neither bound requires estimating a charged ground energy. No claim that the neutral right side is small at physical sizes is implicit.

## 2. Pairing the ordered low energies

Set $d_i=1-\lambda_{\sigma,i}$ and $\epsilon_i=1-\lambda_{0,i}$, each list increasing. For every finite prefix of length $m$,
$$
                     \sum_{i=1}^m \epsilon_i\le2\sum_{i=1}^m d_i . \tag{3}
$$
This is [the invariant partial sum bound](WILSON_INVARIANT_MULTIPLICITY.md#3-restricted-spectral-count-and-trace) using only the center group and its full index-one abelian subgroup. For clarity, for an orthonormal real list $f=(f_1,\ldots,f_m)$ in one character the components of $B=ff^\top/|f|$ (zero at zero) are neutral. Their summed squared norm in stationary probability is $m$. The total squared projection against any unit function $h$ is at most one by Bessel against the functions $hf_j/|f|$ with the same zero convention. Also $|B(v)-B(w)|_{\rm HS}^2\le2|v-w|^2$. For nonzero inputs the difference of the right and left sides is $(|v|-|w|)^2+2|v||w|(1-\cos\theta)^2$. The stationary step therefore costs at most twice the energy of the list. Filling the lowest invariant levels first proves (3), with the Perron conjugation preserving symmetries. Zero eigenvalues can be included at energy one.

For a finite list of length $m$ define
$$
     \Phi(x)=\sum_{i\ne j}\varphi(x_i+x_j),\qquad
           \varphi(v)=(e^{-sv/2}-e^{-2bs})_+ .
$$
This function is convex, permutation invariant and decreasing coordinatewise. Thus $\Phi(2d)\le\Phi(\epsilon)$ on each prefix by (3). One direct proof interpolates from $\epsilon$ to $2d$, keeping the coordinates increasing. For a smooth decreasing convex approximation to $\varphi$, the weights $-\partial_i\Phi$ are nonnegative and decreasing in the index. Indeed the shared pair cancels when comparing two rows of derivatives, and all other terms are ordered by convexity. Summation by parts against the nonnegative prefix sums of $2d-\epsilon$ makes the derivative of $\Phi$ along the interpolation nonpositive. Uniform approximation on the finite range proves the claim. Increase $m$ to exhaust the lists.

If $d_i+d_j\le b$, then
$$
 \varphi(2d_i+2d_j)\ge (1-e^{-bs})e^{-s(d_i+d_j)}
                      \ge (1-e^{-bs})(\lambda_{\sigma,i}\lambda_{\sigma,j})^s .
$$
On the neutral side only terms with $\epsilon_i+\epsilon_j<4b$ occur. There $-\log(1-\epsilon_i)\le\epsilon_i/(1-4b)$, so $\varphi(\epsilon_i+\epsilon_j)\le(\lambda_{0,i}\lambda_{0,j})^t$. For $d_i+d_j>b$ the contribution to $D_\sigma(s)$ is at most $e^{-b(s-t)}z_\sigma(t)^2$. Since the twisted Wilson integrals are positive, Fourier inversion gives $z_\sigma(t)\le z_0(t)$. This proves the first bound of (1). Keep the neutral term as it is and use $z(2s)\ge1$ for the second. Applying the first bound before dividing, with $b=s^{-1/2}$ and $t=\lfloor(1-4b)s/2\rfloor$, proves (2) under convergence of the neutral traces at nearby rounded lengths. This cutoff avoids summing $e^{-s(1-\lambda)}$ down an infinite list accumulating at zero.

The half-time in (2) for an individual character cannot be uniformly increased for general symmetric Markov transfers. On a circle of circumference $2\pi$ take heat transfer with Fourier energies $k^2$ and translation by $\pi$ as the sign symmetry. The odd pair contributes $2e^{-2S}$ from $k=\pm1$. For even modes $D_0(cS)$ has order $e^{-4cS}$. This example concerns the abstract sector comparison.

## 3. A dimension-free bound at a longer clock

For integers $s\ge k t$ with $k\ge2$ and $t\ge1$ there is a separate bound
$$
           R(s)\le16\left(\frac{z_0(t)}{2}\right)^{2k}.
                                                                    \tag{4}
$$
Indeed for nonnegative weights $p_i$ of sum $S$,
$$
                \sum_{i\ne j} (p_i p_j)^k\le 2(S/2)^{2k}.
$$
For a finite list of three or more positive entries, merge the smallest two $x,y$ into $x+y$. Half the change is
$$
        ((x+y)^k-x^k-y^k)\sum_{\rm others}p_i^k-(xy)^k\ge0
$$
because, for $x\le y$, the first factor is at least $kx y^{k-1}$ and the sum is at least $y^k$. For two entries apply the arithmetic-geometric mean inequality. Take increasing finite lists for the general case. Apply this to $p_i=\lambda_{\sigma,i}^t$ and use $z_\sigma(t)\le z_0(t)$. This gives (4) even if the charged spectrum has multiplicities and no gap within a sector is known.

Two sufficient numerical cases for $R(s)<1/12$ are $s\ge4t$, $z_0(t)\le 103/100$, or $s\ge5t$, $z_0(t)\le7/6$. Only the first is needed in [the spatial propagation](WILSON_TWIST_CUBE_PROPAGATION.md). In the other direction, if $R(s)$ is known at one time, the neutral *excited* sum $u=u(s)$ obeys
$$
            2u\le R(s)(8+u^2)\quad\text{when } R(s)<2 .             \tag{5}
$$
In fact let $Y$ be the sum at time $2s$ beyond the first entry in each **nontrivial** sector. In the numerator of the pair formula keep the neutral vacuum paired with its entire tail and the charged leaders paired with their respective tails in both orders. This yields at least $2u+2Y$. The denominator is at most $8+u^2+Y$, proving (5). To remove the large root of this quadratic one can first use the stronger denominator estimate $8+u+Y$ by the unit bound on each eigenvalue. In particular
$$
       R(s)\le1/12 \quad\Longrightarrow\quad
       u\le8/23,\qquad u<17/50 ,                                   \tag{6}
$$
since $24u-u^2$ increases on $[0,1]$ and exceeds eight at $17/50$. The distinction between the first excited weight and the sum over **all** neutral excitations is essential for raising the clock on the same cube.

## 4. An explicit range on Wilson lattices

For the periodic Wilson action with $0\le\beta\le0.842$ use the [existing transfer bound](WILSON_EXTERIOR_TRANSFER.md#4-angular-trace-and-volume-propagation), including its analytic inputs. At time $1800$ on side $3600$ it gives ordinary excited sum at most $e^{-93.06742357}$. The terminal trace induction used there gives $z(t;2t,2t,2t)-1\le e^{-0.05t}$ for integer $t\ge1800$. By the [spatial comparison](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling), for $M_i\ge2t$,
$$
             \log z_0(t;\mathbf M)
              \le \log z(t;\mathbf M)
              \le (M_1M_2M_3/t^3)e^{-0.05t}.
$$
Consequently for $t=\lfloor s/4\rfloor\ge1800$, $M_i\ge2t$ and $M_1M_2M_3\le t^3 e^{0.05t}/40$, (4) proves the requested upper bound. This includes the large rectangles of the physical test at fixed shapes if one holds $\beta$ inside this bounded interval. It does **not** cover the required weak-coupling trajectory $\beta\to\infty$.

