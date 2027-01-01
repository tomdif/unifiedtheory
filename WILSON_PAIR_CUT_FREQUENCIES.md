# The time-frequency law of a projected local Wilson reading

29 December 2026 · Proof for review under the stated inputs · [Antipodal pair estimate](WILSON_PAIR_TRANSLATION.md) · [Resolvent comparison](WILSON_PAIR_RESPONSE_LIMIT.md) · [One lifetime](WILSON_ONE_LIFETIME_CRITERION.md)

## 1. The two sets of spectral weights

Fix a physical box of bounded extent strictly inside positive time. On an original isotropic periodic Wilson cube of side $P$, with $D$ lattice ticks per physical unit and $m=PD$ divisible by four, let $F$ be a reading of the fine links in this box, $|F|\le1$. The box and its reflection have fixed positive time separation. The reading may change with the cutoff and period. Use the **one-reference and grid inputs** of [the translation argument](WILSON_PAIR_TRANSLATION.md#1-result), with mesh limits before period limits and the coefficient of each original cube. We do not need the improved rectangular rate or small thermal traces. We use the original site reflection $\Theta$, with conjugation for complex readings.

At integer ticks let $X_j$ be the complete spatial cut, $Z_j=(X_j,X_{j+m/2})$, and
$$
        v=\mathbb E[F\mid Z_0],\qquad v_j=\tau_{j/D}v.
$$
Thus $v$ is a function of the two cuts, viewed also as a scalar function on the whole field. Write
$$
 v_k^\wedge=\frac1m\sum_{j=0}^{m-1}e^{2\pi i k j/m}v_j,\quad
 \omega_k=\frac{2\pi k}{P},\quad
 \sigma=\sum_{-m/2<k\le m/2}\|v_k^\wedge\|^2\delta_{\omega_k}.
$$
These are **physical angular frequencies**, without folding at any fixed physical sampling rate. The sum of the masses is $\|v\|^2=\mathbb E[(\Theta F) F]$ by reflection of the conditional independent halves.

Suppose along an ordered extraction the reflected moments at each fixed integer $l\ge0$ converge,
$$
        \mathbb E[(\Theta F)\tau_l F]\ \longrightarrow\
                              \int_{[0,\infty)} e^{-l E}\,d\nu(E).
$$
The convergence of every moment alone suffices to obtain a positive finite $\nu$, as shown below. Then $\sigma$ converges weakly, including convergence of its total mass, to
$$
 \boxed{\displaystyle
      \sigma_\nu=\nu(\{0\})\delta_0+
          \int_{(0,\infty)}
              \frac{E\,d\omega}{\pi(E^2+\omega^2)}\,d\nu(E).}        \tag{1}
$$
The meaning for nested subsequences is described in §4. The limiting formula distinguishes the static atom from arbitrarily small positive energies.

## 2. Recover all real lags using only integer reflected moments

Choose $\delta>0$ small enough that the reading lies at times greater than $2\delta$ and below some fixed $w$. For integer $j$ in $-\delta D\le j\le PD/4$, the reflected pairing
$$
                     C_j=\mathbb E[(\Theta F)\tau_{j/D}F]
$$
is a sum of nonnegative weights times real powers. Indeed integrate the insertion between two fixed cuts strictly surrounding its support. Its reflected insertion is the adjoint. In a transfer basis the trace numerator has the factors $|M_{uv}|^2 r_u^{p+j}r_v^{q-j}$, with $p,q$ the two free gaps at zero and $p+j,q-j$ positive in the indicated range for large $P$. Use the actual transfer in any common units. The cuts may be rounded with slack. Free gaps project out any zero eigenvalues. Thus
$$
           C_j=\int_{\mathbb R} e^{-(j/D)E}\,d\eta(E),
                 \qquad E=D\log(r_v/r_u)
$$
with positive finite $\eta$ and $\|\eta\|=C_0\le1$. Each displayed moment is bounded by one. In particular the negative lag gives uniform exponential tails for positive $E$ and the large positive lag drives the mass on $E<-\epsilon$ to zero for every $\epsilon>0$. The same bounds with slack give uniform integrability at each fixed nonnegative time, even for rounded lags approaching it.

Every weak limit of $\eta$ is supported in $[0,\infty)$, and its pushforward by $e^{-E}$ has specified moments of every order on $[0,1]$. Polynomial density on the latter interval proves uniqueness. This also proves that for any $j/D\to t\ge0$ bounded,
$$
                        C_j\longrightarrow\int e^{-tE}\,d\nu(E).    \tag{2}
$$
The result is uniform in $t$ on compact intervals along a converging extraction, by the same subsequence argument. It does not require real-time continuation of the interacting lattice measure.

## 3. Actual cut translations

For $0\le j\le TD$ at a fixed physical $T$, the proof of [the pair estimate](WILSON_PAIR_TRANSLATION.md#3-how-much-conditioning-can-the-other-cut-add) gives
$$
     \limsup_D\ \sup_{F,j}
       \left\|\mathbb E[v_j\mid Z_0]
               -\mathbb E[\tau_{j/D}F\mid Z_0]\right\|_2^2
                                                \le C_{w,T} P^{-1/2}. \tag{3}
$$
We give the dependence on the shift because sampling only integer translates would alias high frequencies. In the copy estimate of §2 there the conditioning plane is shifted to $j$, with the translated reading at the original relative offset from that plane. All grid spacings and constants are unchanged by integer tick translation. Given $Z_j$, the extra cut at 0 is in the opposite half from the translated readings and from the extra cut at $m/2$ for $j>0$. For the conditional information estimate (6) there, use outer lengths $u=j$, $v=wD$ with $w$ an integer upper bound containing all the readings with slack, separation $r=m/2-j-wD$, and early time $\lfloor m/4\rfloor$. The denominator $r-\lfloor m/4\rfloor$ is at least $m/8$ eventually. Thus the cost is bounded by $8T/P$ times the earlier log trace, which is $O(P^3)$ in mesh upper limit by the cited one-reference hypothesis. Conditional Jensen and the spatial grid estimate with order $P^3$ translates give (3). At $j=0$ the difference is exactly zero. These estimates use bounded positive-time local readings, without universal agreement of two dynamics on arbitrary functions of a cut.

Pair (3) with $v$ and use independent reflected halves given $Z_0$. This shows that $\langle v,v_j\rangle-C_j$ tends to zero uniformly for the stated lags in ordered limits. With the Fourier convention in §1,
$$
      \int e^{-i(j/D)\omega}\,d\sigma(\omega)=\langle v,v_j\rangle .
$$
Negative lags follow by conjugation.

## 4. No mass lost at the moving edge of the frequency range

For a fixed small $a>0$ use lags $j=0,\ldots,N-1$ where $N=\lfloor aD\rfloor$. On $|\omega|\le\pi D$ the modulus of the average of their characters is bounded by
$$
        \min\{1,\ \pi D/(N|\omega|)\}
$$
by summing the geometric progression and using the linear bound on the sine in the first quadrant. Thus at $|\omega|\ge4\pi/a$ this modulus is at most $1/2$ eventually. The mass in that tail is bounded by twice the mean difference between $C_0$ and the real parts of the $N$ pair correlations. By (2)–(3) its upper limit is at most
$$
                       2\int (1-e^{-aE})\,d\nu(E),
$$
which vanishes as $a\downarrow0$. This proves tightness. It also permits replacement of $j/D$ by any limiting real $t$ in the characteristic functions. The limit is the integral of $e^{-|t|E}$ against $\nu$. Fourier transformation of the Cauchy density gives (1), including the atomic convention at $E=0$.

All uses of ordered limits here can be read by contradiction. Choose increasing physical periods realizing an alleged violation, then arbitrarily fine meshes at each of them so that (3) has its stated error with a vanishing slack for each fixed shift range in a growing list. Take a further subsequence for the bounded integer reflected moments at all lags by diagonal extraction. The positive measures of §2 then identify their common limit, and the preceding argument identifies the frequency limit on that same subsequence. Equivalently one may first extract at each fixed $P$ and then as $P$ grows. The proof imposes no single mesh threshold uniform over unbounded physical periods.

In particular continuous bounded tests of frequency, or interval tests with endpoints different from zero, pass to the limit. The weight of the exact zero frequency has upper limit at most $\nu(\{0\})$. Equality there need not follow from weak convergence.
