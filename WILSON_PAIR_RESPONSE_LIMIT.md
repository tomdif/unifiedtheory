# How fast a two-cut prediction can change

29 December 2026 · Analytic proof for review under [the pair inputs](WILSON_PAIR_CUT_FREQUENCIES.md) · [Physical criterion](WILSON_ONE_LIFETIME_CRITERION.md) · [A nonzero frequency interval](WILSON_BAND_MASS_CRITERION.md)

## 1. An upper bound in physical units

Use the original Wilson cubes, bounded positive-time local reading $F$ and projected prediction $v=\mathbb E[F\mid X_0,X_{m/2}]$ as in [the frequency law](WILSON_PAIR_CUT_FREQUENCIES.md#1-the-two-sets-of-spectral-weights). Let $\nu$ be an ordered limiting energy measure of the reflected moments there. Take one of the original full-field generators
$$
     L=\sum_i L_i,\quad
       \begin{array}{lll}
        L_i=I-P_i &\text{unit-rate conditional link replacement}, & b_*=1,\\
        L_i=d_i^*d_i &\text{unit round link gradients}, & b_*=b>0.
       \end{array}
$$
Here $b$ is the Wilson coefficient multiplying the half trace. At a fixed physical angular frequency $q>0$ use
$$
             s=\frac{3b_*q^2}{2D^2},\qquad R_s=L(L+s)^{-1}.
$$
Then on this same extraction
$$
      \boxed{\displaystyle
        \limsup\langle v,R_s v\rangle
                \le\int_{[0,\infty)}\frac{E}{\sqrt{E^2+q^2}}\,d\nu(E).} \tag{1}
$$
The left side is half the mean squared change of the prediction after an independent exponential time of rate $s$, starting in equilibrium. The static part on the right contributes exactly zero. There is no scalar spectral gap hypothesis. The direction of (1) is important. A positive transfer gap requires an additional **lower** bound for the response, or another exclusion of slow predictions.

## 2. The two shifts compete for the same norm

Set $m=PD$ and choose even integers $h$ with $q_P=2\pi h/P\to q$. Put
$$
      \theta=2\pi h/m,\quad
      s'=(1-\cos\theta)b_*(1+\sqrt{1+3\sec^4(\theta/4)}) .
$$
Thus $s'/s\to1$. Uniformly over nonnegative scalar eigenvalues the difference of the two resolvent multipliers is bounded by $|s-s'|/\min(s,s')$ and goes to zero. Work first with $s'$.

Use $F_k=v_k^\wedge$ from the pair calculation, $S_k=\|F_k\|^2$, $u=(L+s')^{-1}F_k$, and $A_k=\langle F_k,R_{s'}F_k\rangle$. Apply [the modulated partial generator bound (3)](WILSON_STATIC_GRADIENT_RATES.md#2-use-four-times-a-grid-frequency) with $U_\pm=\sum_i e^{\pm i\theta a_i}L_i u$ at link midpoint times $a_i$. Since $h$ is even, spatial links on the two cuts of $v_j$ have exactly the same modulation. The pairing with any other partial generator vanishes by conditional integration or the weighted gradient identity. Therefore
$$
        \langle F_{k\pm h},U_\pm\rangle=A_k,\qquad
                    \tfrac12(\|U_+\|^2+\|U_-\|^2)\le A_k .
$$
These statements can be proved first for smooth functions of the pair and then the following bounded-form inequality passed in $L^2$. For **any** real $c_+,c_-$ with $c_++c_-=2$, Cauchy–Schwarz gives
$$
       \boxed{\displaystyle
               A_k\le (c_+^2 S_{k+h}+c_-^2 S_{k-h})/2 .}            \tag{2}
$$
At $A_k=0$ this is immediate. Each $k$ can use its own coefficients. The optimal right side is the harmonic mean, with value zero when either norm vanishes. The $A_k$ are nonnegative and sum to $\langle v,R_{s'}v\rangle$ because $L$ commutes with time translations.

## 3. Test before taking the limit

Use bounded continuous $c_\pm(\omega)$ with sum two. Multiply (2) by bounded continuous $W(\omega_k)\ge0$, evaluate $c_\pm$ at $\omega_k=2\pi k/P$ and sum. The limiting upper bound for the weighted response is
$$
  \frac12\int_{\mathbb R}
        \left[W(\xi-q)c_+(\xi-q)^2+
              W(\xi+q)c_-(\xi+q)^2\right]\,d\sigma_\nu(\xi).       \tag{3}
$$
Indeed use the [weak frequency limit](WILSON_PAIR_CUT_FREQUENCIES.md#4-no-mass-lost-at-the-moving-edge-of-the-frequency-range) after relabeling. The wrap at $\pi D$ has vanishing weight by tightness. Bounded interval indicators are also allowed if their endpoints and their shifts avoid the atom wherever needed. The upper bound passes without any such issue for $W=1$.

For a measure $\nu$ concentrated at one positive energy $E$ with unit mass, write $g_E(\omega)=E/[\pi(E^2+\omega^2)]$. At $\omega$ the two competing densities are $g_E(\omega\pm q)$. The minimizing coefficients are
$$
                c_\pm(\omega)=
            \frac{E^2+(\omega\pm q)^2}{E^2+\omega^2+q^2}.
$$
They are between zero and two. This gives the sharp harmonic mean
$$
              \frac{E}{\pi(E^2+\omega^2+q^2)}.                    \tag{4}
$$
Its integral over the line is $E/\sqrt{E^2+q^2}$. For a pure zero atom choose $c_+(-q)=c_-(q)=0$, giving zero in (3).

## 4. Separate energies without conditioning the probability law on an energy

For a mixture, minimizing the two **scalar** coefficients after summation need not give the integral of (4). In fact the harmonic mean is concave. We instead use different pair readings in the two slots of Cauchy–Schwarz.

Let $v^{(l)}=\mathbb E[\tau_l F\mid Z_0]$ for integers $l\ge0$, so $v^{(0)}=v$. Keep only finitely many at a time. Each is the prediction of a bounded local reading in a fixed positive-time box enlarged to contain those translates. Translation invariance and reflection give the cross reflected moments
$$
       \mathbb E[(\Theta\tau_i F)\tau_{j+l}F]= C_{(i+j+l)D}.
$$
By polarization of the frequency law, the joint measures of
$\langle (v^{(i)})^\wedge_k,(v^{(l)})^\wedge_k\rangle$ converge to (1) of that law with weight $e^{-(i+l)E}\,d\nu(E)$. All lists are fixed independently of $P,D$ when applying that proof.

Choose a real polynomial $B(x,\omega)=\sum_{l=0}^N b_l(\omega)x^l$ in $x$ with continuous bounded coefficients. For each $k$ form two functions of the original pair,
$$
                 G_\pm=v\pm\sum_l b_l(\omega_k)v^{(l)} .
$$
Since $G_++G_-=2v$ **exactly**, the sum of the pairings of $(G_\pm)^\wedge_{k\pm h}$ with $U_\pm$ is $2A_k$. Indeed each pairing equals that of $(G_\pm)^\wedge_k$ with $Lu$, by the very same two-cut support. Here the coefficients are frozen at $\omega_k$ when translating the pair. It follows that
$$
            A_k\le\big(\|(G_+)^\wedge_{k+h}\|^2
                       +\|(G_-)^\wedge_{k-h}\|^2\big)/2 .           \tag{5}
$$
In the summed limit this gives the right side of (3) integrated separately over $E$ against $\nu$, with $d\sigma_{\delta_E}(\xi)$ in the inner integral and $c_\pm(E,\omega)=1\pm B(e^{-E},\omega)$. To see this expand the squared norms and apply the preceding joint convergence term by term. This is a finite sum at each fixed polynomial degree.

Now approximate the function
$$
          B_*(e^{-E},\omega)=\frac{2\omega q}{E^2+\omega^2+q^2}
$$
uniformly by such polynomials. It extends continuously to $x=0$ and to either end of the compactified frequency axis with value zero there. Indeed the absolute value is bounded by $q/\sqrt{E^2+q^2}$ and also by $2q/|\omega|$ away from zero. Bernstein polynomials in $x$ work uniformly by uniform continuity, with coefficients depending continuously on $\omega$. Their values stay between minus one and one. Take the polynomial limit **after** the two physical limits. The coefficients $1\pm B_*$ minimize at every positive $E$ simultaneously and kill the shifted contributions of the zero atom as well.

Thus in fact for bounded continuous $W\ge0$,
$$
 \boxed{\displaystyle
   \limsup\sum_k W(\omega_k)\langle F_k,R_s F_k\rangle
        \le\int_{E>0}\int_{\mathbb R}
               W(\omega)\frac{E\,d\omega}{\pi(E^2+\omega^2+q^2)}
                                                            \,d\nu(E).} \tag{6}
$$
Taking $W=1$ proves (1). For a bounded interval use continuous majorants decreasing to its closed indicator and the absolutely continuous right side. Open or punctured subintervals satisfy the same upper bound. In particular no assumption on convergence at the exact zero frequency is needed for this upper estimate.

The argument takes place on the original Wilson ensemble, including every spatial momentum and electric sector. Only local predictions are asserted to obey (1) and (6). The sector supplying a possible lower bound in [the interval test](WILSON_BAND_MASS_CRITERION.md) is separated from temporal frequency zero.
