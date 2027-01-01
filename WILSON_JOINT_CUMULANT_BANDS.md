# Positive energy bands from one nonzero temporal Fourier mode

27 December 2026 · Proof for review · [Appell matrices](WILSON_APPELL_FACE_MATRICES.md) · [Spectral convention](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference)

## 1. A slab on a periodic Wilson lattice

Take the positive ordinary Wilson transfer on a finite spatial torus with $T\ge4$ time ticks. Let $g$ be a centered complex gauge-invariant reading supported between the slices $0,w$ inclusive, with $0\le2w<T$. It may use all spatial links and intermediate temporal links. Write $R$ for time reversal within this slab, **without** conjugating the value. Define
$$
     g_+=(g+Rg)/2,\quad g_-=(g-Rg)/2,\qquad
     S_F(\omega)=\frac1T\mathbb E\left|\sum_{t=0}^{T-1}
                         e^{i\omega t}\tau^t F\right|^2 ,
$$
with $\tau$ temporal translation by one tick. Use the positive reflected measure $\nu_g$ in signed tick energies, so
$$
       \mathbb E[\overline{R g}\,\tau^{w+j}g]
                   =\int e^{-jE}\,d\nu_g(E),\qquad 0\le j\le T-2w.
$$
These conventions use an unweighted probability law for the $L^2$ norms. We give the statements for bounded readings, which include all polynomials at fixed finite cutoff.

For $\omega=2\pi/T$ and any fixed $0<u<A$, there is a numerical $C_{u,A}$ such that
$$
  \boxed{\displaystyle
         \nu_g\{u\le T|E|\le A\}
      \le\frac{C_{u,A}}{T}
                        \left[S_{g_+}(\omega)+w\,\mathbb E|g|^2\right].} \tag{1}
$$
The positive side can also use $0\le TE\le A$, including zero, if the frequency is replaced by zero. The odd part alone needs no control on a Fourier mode. This includes no assumption on the size of the partition function. The signed spectrum and the exact temporal periodicity are essential.

## 2. Reflection and the contact region

Write $F=g_+$ or $g_-$ and $\varepsilon=+1$ or $-1$ accordingly. The insertion operator $J$ across the slab obeys $J^{\mathsf T}=\varepsilon J$ in a real basis, since the reversal interchanges its boundary cuts. This follows by reversing the integral over the internal links with the ordinary symmetric endpoint weights. In a real orthonormal transfer eigenbasis, with positive eigenvalues $\lambda_i$ and $Z=\sum_i\lambda_i^T$, the measure places weights
$$
          |J_{ij}|^2\,\lambda_j^{T-2w}/Z
                         \quad\text{at }E=-\log(\lambda_i/\lambda_j).
$$
The formula follows by contracting the two insertions separated by $j'$ and $T-2w-j'$ free ticks. One uses the physical gauge-invariant space. The dot-product Wilson kernel is injective there for $b>0$ as in [the slice spectral argument](WILSON_SLICE_GRADIENT_SPECTRUM.md). We take $b>0$ throughout this note. When $w=0$ use the multiplication operator and the same formula. Total mass is at most $\|F\|_2^2$ by Cauchy at touching slabs. For each $E>0$ the corresponding weight at $-E$ is multiplied by $e^{-(T-2w)E}$ by the row-column interchange. This is an equality of reflected measures even for degeneracies.

Let $\mu_F$ be the restriction to $E>0$ with half the zero atom added. With $z=e^{-E}$ and $w\le d\le T-w$, one has
$$
       \mathbb E[\overline F\,\tau^d F]
         =\varepsilon\int_{[0,\infty)}
                       (z^{d-w}+z^{T-d-w})\,d\mu_F(E) .               \tag{2}
$$
For $w=0$ use $0\le d<T$ once. The number of excluded contact lags is at most $2w$. Each has correlation bounded in absolute value by $\|F\|_2^2$. Within the covered lags replacing $z^{d-w}+z^{T-d-w}$ by $z^d+z^{T-d}$ costs at most $2w$ in the sum of absolute differences for every $0\le z\le1$. Indeed the two differences are nonnegative and each telescopes to at most $w$. Extending the latter expression to the contact lags costs at most another $4w$. Therefore for any Fourier mode of the ring,
$$
       \left|S_F(\omega)-\varepsilon\int K_\omega(E)\,d\mu_F(E)\right|
                                       \le 8w\|F\|_2^2,\qquad
 K_\omega(E)=\sum_{d=0}^{T-1}\cos(\omega d)(z^d+z^{T-d}) .             \tag{3}
$$
Here using cosine is legitimate by (2) and the reversal parity at all lags, or by taking the real part in the translation sum.

For $0<z<1$ sum the geometric series to obtain
$$
               K_\omega(E)=(1-z^T)
                    \frac{1-z^2}{(1-z)^2+2z(1-\cos\omega)}\ge0.       \tag{4}
$$
The value at zero energy is $2T$ at frequency zero and zero at a nonzero ring frequency. At $\omega=2\pi/T$ and $u\le TE\le A$, (4) is at least $c_{u,A} T$ by $1-z^T\ge1-e^{-u}$, $1-z^2\ge2e^{-2A}u/T$ and denominator at most $(A^2+4\pi^2)/T^2$. At frequency zero and $0\le TE\le A$, the sum itself is at least $2T e^{-A}$.

For odd $F$, the nonnegativity of $S_F$ in (3) already bounds the integral by $8w\|F\|_2^2$. For even $F$, add $S_F$ to that bound. On the indicated bands the full paired mass is at most twice the $\mu_F$ mass. Finally $\nu_g\le2(\nu_{g_+}+\nu_{g_-})$ by the squared matrix elements, and the squared ordinary norms add. This proves (1).

## 3. All orders on one mode

Take the entire periodic face list as in [the Appell calculation](WILSON_APPELL_FACE_MATRICES.md#1-an-unconditional-bound-from-below), $g$ a slab polynomial of scalar degree at most $m$. The time period and spatial periods are at least four. Denote by $B_j(\omega)$ the span in the $j$-th tensor power of the arrays
$$
            \sum_{t=0}^{T-1}e^{i\omega t}\tau^t c
$$
for coefficient tensors $c$ supported on ordered faces in the slab. Translate all $j$ slots at once. Define
$$
   U_m^{(w)}(\omega)=\max\left(1,\
     \max_{1\le j\le m}\|\Pi_{B_j(\omega)}G_{jj}\Pi_{B_j(\omega)}\|\right).
$$
The action on coefficient lists is chosen so that translation of the variables in a reading corresponds to translating its array. The signed convention for the mode is immaterial by reality of the moment matrices. Then
$$
 \boxed{\displaystyle
   \nu_g\{u\le T|E|\le A\}\le
   C_{u,A}[C(1+m)]^{Cm}\,\frac{w+1}{T}
                           U_m^{(w)}(2\pi/T)\,\mathbb E|g|^2 .}         \tag{5}
$$
For the zero-inclusive version use the zero mode.

To prove this take coefficients $c_j$ for $g_+$ in (2) of the Appell proof, extended by zero off the slab. For a given ordered list and $j\ge1$, at most $w+1$ translates can contribute a nonzero entry, by the time coordinate of the first face. Hence
$$
 \frac1T\left\|\sum_{t=0}^{T-1}e^{i\omega t}\tau^t c_j\right\|_2^2
                             \le(w+1)\|c_j\|_2^2 .
$$
Cauchy across orders and the definition of $U_m^{(w)}$ now bound $S_{g_+}$ by $m(w+1)U_m^{(w)}\sum_j\|c_j\|_2^2$. The sum is bounded by $[C(1+m)]^{Cm}\|g\|_2^2$ by [the lower matrix estimate (3)](WILSON_APPELL_FACE_MATRICES.md#1-an-unconditional-bound-from-below). This proves (5).

In a prescribed cube of fixed physical length $P$, $T=PD$ with $D$ ticks per unit, any fixed positive physical band $[a,b']$ corresponds to $u=Pa,A=Pb'$. For fixed $m$ and $w=o(T)$ a bound $U_m^{(w)}(2\pi/T)=o(T/(w+1))$ suffices for the **fraction** in this band to tend to zero uniformly on the indicated centered polynomials. At degree two, under [the linear covariance inputs](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs), it suffices to control the upper quadratic form of the fourth cumulant on the one indicated subspace to this order, by [the exact split](WILSON_APPELL_FACE_MATRICES.md#3-the-first-nonlinear-case). That estimate remains open for general quadratic coefficient arrays. The argument does not identify arbitrary physical field states with these ordinary variance-normalized slab polynomials.
