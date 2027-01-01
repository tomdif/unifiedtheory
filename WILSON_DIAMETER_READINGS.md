# A sign nearly preserved by a quarter turn

28 December 2026 · Probability lemma for review · [Mixed information](WILSON_NARROW_CUT_SWAPS.md) · [Swaps](WILSON_CUT_UPDATE_SWAPS.md) · [Application](WILSON_TURNING_DIAMETERS.md)

## 1. A stationary chain of pairs

For a periodic law with symmetric transfer use $s=2m=4h$, $0<u<h$, the four times $0,u,m,m+u$ giving $A,B,C,D$, and
$$
      Z_r=(X_r,X_{m+r}),\qquad \nu=\mathcal L(Z_0),\qquad
      H=\mathcal L(Z_0,Z_u).
$$
Here $Z_r$ is an **ordered** diameter. Reflection in $t\mapsto u-t$ makes $H$ symmetric in its two arguments. Its two pair marginals are both $\nu$. Use the exact conditional kernel of its second pair given its first as a transition. This defines a new stationary Markov chain $Y_0,Y_1,\ldots$. No joint law of three consecutive diameters in this chain is identified with the three-diameter law on the ring.

Start with $Y_0=(B,D)$ and retain $R=C$ from the same initial four cuts. Suppose that for some $\zeta\ge0,\mathcal B<\infty$ there is another joint starting law $(R',Y'_0)$ with
$$
       \mathcal L(Y'_0)=\nu,\qquad I(R';Y'_0)\le\mathcal B,\qquad
       \|\mathcal L(R',Y'_0)-\mathcal L(R,Y_0)\|_{\rm TV}\le\zeta .    \tag{1}
$$
We use TV equal to the supremum over events. Use the same stationary transitions after either start. Write $\eta$ for the maximum mixed conditional information in [the four cuts](WILSON_NARROW_CUT_SWAPS.md#1-one-bound-on-the-rough-trace). Let $a$ be the affinity of the law of $(C,A)$ with the product of its marginals. For integer $T\ge2$ put
$$
              e=\zeta+8 T^2\sqrt{2\eta},\qquad
              q=a+2\sqrt{2e}.
$$
Then for every integer $k\ge1$,
$$
 \boxed{\displaystyle
    \sup_{\sigma=\pm1}
       \operatorname{Cov}(\sigma(Z_0),\sigma(Z_{2ku}))
        \ \ge\ 1-q-2k\sqrt{3\mathcal B/T}.}                       \tag{2}
$$
The supremum is over real measurable sign functions of the ordered pair. The covariance on the left is in the **original periodic law**. If the right side is greater than $3/4$, the supremum may be restricted to events of probability in $[1/4,3/4]$ using $\sigma=2\mathbf1_E-1$. The test can change with every parameter.

## 2. Preserving a correlation with the first component

For the unperturbed start realize the transition by replacing $A,C$ given $B,D$, then $B,D$ given $A,C$, and so on, recording the replaced pair each time. The two replacements at each step can be done separately by conditional independence. This gives the stated kernel since the lag-pair law is symmetric. After any odd $t<T$ the first component of $Y_t$ is the current $A$. Sort the word of $2t$ single-coordinate updates so all updates of $A,B$ precede those of $C,D$, preserving order within each part. By [the swap estimate (1)](WILSON_CUT_UPDATE_SWAPS.md#1-a-swap-estimate-in-the-stationary-law) each adjacent interchange costs at most $\sqrt{2\eta}$ in TV even with the old $R$ retained. There are at most $4T^2$ interchanges. In the reordered process the end value of $A$ and the initial $C$ have the simultaneous law, by stationarity at the end of all the left updates. Thus the law of $(R',Y'_{t,1})$ is within $e$ in TV of the true simultaneous pair. The first component of the diameter has exactly its stationary law, and the marginal of $R'$ differs from that of $C$ by at most $\zeta$.

By the $L^2$ triangle inequality on square roots, the affinity between the joint law of $(R',Y'_{t,1})$ and its product of marginals is at most $q$. Here squared root distance is at most twice TV. Projecting onto the first component increases affinity, so the bound also holds with all of $Y'_t$ retained.

## 3. The pair that barely changes

Let $\rho$ be the law of $R'$ and $F_t(y)$ the nonnegative square root of its conditional density given $Y'_t=y$ relative to $\rho$. This is a measurable unit vector in the real $L^2(\rho)$, by (1) and data processing. With $I_t=I(R';Y'_t)$, the chain rule gives
$$
 \begin{aligned}
 I_t-I_{t+1}
   &= I(R';Y'_t\mid Y'_{t+1})\\
   &\ge \int\|F_t(y)-F_{t+1}(z)\|^2\,dH(y,z).
 \end{aligned}
$$
Indeed the conditional law given both states is the one given the earlier state, and relative entropy dominates squared root distance. Sum just over odd $t<T$, of which there are at least $T/3$. Choose one such $t$ with the last integral at most $3\mathcal B/T$. As in [the square-root argument](WILSON_INFORMATION_BY_VARIANCE.md#2-extending-to-square-roots-of-densities), $0\le\mathbb E_\nu F_t\le1$ pointwise $\rho$-almost everywhere, so
$$
             \|\mathbb E_\nu F_t\|^2
                 \le\int\mathbb E_\nu F_t\,d\rho\le q .
$$
Now return to a **single sample of the original ring**. Use $F_t$ at even positions and $F_{t+1}$ at odd positions of $Z_0,Z_u,\ldots,Z_{2ku}$. By stationarity and the symmetry of $H$, the squared $L^2$ cost for any two successive positions is at most $3\mathcal B/T$. The triangle inequality gives
$$
       \big(\mathbb E\|F_t(Z_0)-F_t(Z_{2ku})\|^2\big)^{1/2}
                               \le 2k\sqrt{3\mathcal B/T}.         \tag{3}
$$
This use of a sequence of actual diameters requires only adjacent two-diameter marginals.

## 4. A single shared decision

For nonnegative unit vectors $v,w$, a random Gaussian hyperplane gives signs with mean product $(2/\pi)\arcsin\langle v,w\rangle\le\langle v,w\rangle$ by convexity on $[0,1]$. Its disagreement probability is $\arccos\langle v,w\rangle/\pi\le\|v-w\|/2$ by concavity of sine on $[0,\pi/2]$. Both formulas follow by the uniform direction of the two-dimensional projection. Use the same hyperplane on the two vectors in (3), and use the product bound on **independent** diameter samples. Thus the average squared mean of the sign is at most $q$, and twice the average disagreement on the actual ring is at most the right side of (3). This proves (2), since the covariance is one minus these two losses. For separable Hilbert space one may take finite orthogonal projections before the signs and use bounded convergence of the two formulas, taking either sign for zero projections. Standard Borel records suffice. A covariance above $3/4$ forces the squared mean below $1/4$ by Cauchy–Schwarz.

The argument distinguishes two features of the joint law. The relation retained from an earlier sample can have small affinity with independence even when no single bounded function of one cut has appreciable correlation. The sign in (2) uses **two** cuts at a time.
