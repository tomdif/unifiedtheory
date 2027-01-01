# A holomorphic test localized at a prescribed range of momenta

29 December 2026 · Proof for review · [Lattice application](WILSON_SPEED_BAND.md) · [Continuum limits](WILSON_SOFT_CONTINUUM_CONE.md)

## 1. An interpolation in the logarithm

Fix $0<A<B$ and $0<\lambda<1$. The goal is a sign inequality for a real argument $x$ and an imaginary argument $iy$, using a strict comparison only for $A<|y|<B$. We give the details of the holomorphic function since separately bounding its two arguments would lose the desired sign.

Choose a nonnegative smooth bump $\rho$ of integral one supported strictly inside $(\log A,\log B)$. Put
$$
       K(s)=-s\coth(2s),\qquad
        L(z)=\int_{\mathbb R} K(z-u)\rho(u)\,du,\qquad
                         |\Im z|<\pi/2 .                          \tag{1}
$$
The point zero in $K$ is removable. The function $L$ is holomorphic in this strip, real on the real line, and extends continuously to both edges. It has the identities
$$
 \begin{aligned}
        |L'(s)|&\le1\quad(s\in\mathbb R),\\
        \Re L(s+i\pi/2)&=L(s)+\frac{\pi^2}{4}\rho(s),\\
        \Im L(s+i\pi/2)&=-\frac\pi2\operatorname{pv}
                            \int \coth(2(s-u))\rho(u)\,du.         \tag{2}
 \end{aligned}
$$
The opposite edge is given by conjugation. In particular the imaginary part in (2) is bounded everywhere and has absolute value at least $\pi/2$ outside $[\log A,\log B]$.

For the derivative, on $s>0$ one has $-K'(s)=(\sinh(2s)\cosh(2s)-2s)/\sinh^2(2s)$ in $[0,1]$. The two inequalities follow respectively from $\sinh(4s)\ge4s$ and $1-e^{-4s}\le4s$. Use evenness at other $s$. To check the edge identities, away from the pole we have
$$
            K(s+i\pi/2)=K(s)-i(\pi/2)\coth(2s).
$$
The pole part when approaching from below is $-i\pi/(4(s-i h))$, $h\downarrow0$. Its real part is $(\pi/4)h/(s^2+h^2)$, of integral $\pi^2/4$, and the imaginary part tends to $-(\pi/4)\operatorname{pv}(1/s)$. To justify continuity after convolution, subtract the pole with a smooth even cutoff supported near zero. In the odd kernel subtract the value of the bump at the evaluation point, leaving a uniformly bounded integrand on the support of the cutoff by its first derivative bound. The real part uses the ordinary approximate identity. The remainder extends smoothly locally. This proves (2), and the far real tails below give global boundedness of the imaginary edge data.

With $m=\int u\rho(u)\,du$, uniformly through the closed strip,
$$
        L(z)=
       \begin{cases}
             z-m+o(1)&\Re z\to-\infty,\\
            -z+m+o(1)&\Re z\to+\infty .
       \end{cases}                                                  \tag{3}
$$
These follow directly from exponential convergence of the hyperbolic cotangent at the two ends.

## 2. A strictly stable sign on the boundary

Use principal logarithms on the right half-plane. Define
$$
              G(v)=v^2\exp(\eta L(\log v)),\qquad G(0)=0,
$$
with $0<\eta<1/2$ so small that
$$
   \eta\sup_s|\Im L(s+i\pi/2)|\le\pi/2,\qquad
         \lambda^{2-\eta}\exp(\eta\pi^2\|\rho\|_\infty/4)<1.        \tag{4}
$$
This is analytic in the open right half-plane and continuous on the finite closed half-plane. By (3) its small and large argument equivalents there are
$$
           G(v)\sim e^{-\eta m}v^{2+\eta}\quad(v\to0),\qquad
           G(v)\sim e^{\eta m}v^{2-\eta}\quad(|v|\to\infty).         \tag{5}
$$
On the positive real line it is increasing and its logarithmic derivative in log scale is between $2-\eta$ and $2+\eta$.

There exists $\delta_0>0$ such that whenever $x\ge |y|$, with $|y|\le\lambda x$ required also if $A<|y|<B$, then
$$
                      G(x)+\Re G(iy)\ge\delta_0 G(x).               \tag{6}
$$
For $y$ in the prescribed interval use (2), giving
$$
              |G(iy)|/G(x)
                  \le \lambda^{2-\eta}\exp(\eta\pi^2\|\rho\|_\infty/4).
$$
Outside, for $|y|>0$, the modulus is exactly $G(|y|)$ and the real part is at least $-\cos(\eta\pi/2)G(|y|)$ by (2) and (4). The zero case follows directly. This proves a strict ratio margin even near zero for arbitrarily narrow fixed intervals. The increment in the exponent at zero in (5) can be very small, but it is positive.

## 3. Bounded tests that also work on the lattice

For $d\in(0,1/2]$ and $M>0$ set
$$
          T_M(v)=\frac{v}{(1+(v/M)^d)^{1/d}},\qquad
                             G_M=G\circ T_M.
$$
Choose $d$ small enough that, writing $c_d=\cos(\pi d/2)$,
$$
                         c_d^{-(2-\eta)/d}\cos(\pi\eta/2)<1 .       \tag{7}
$$
This is possible since $(\log c_d)/d\to0$. With the same branch convention $|\arg T_M|\le|\arg v|$, $T_M(v)\to M$ as $|v|\to\infty$ through the right half-plane, and $G_M$ is bounded and continuous including at infinity. Also
$$
          T_M(|v|)\le|T_M(v)|\le T_M(c_d^{-1/d}|v|)
                                 \le c_d^{-1/d} T_M(|v|).         \tag{8}
$$
Use the triangle inequality and the projection onto the ray of $(v/M)^d$ for the denominator.

For every sufficiently large **fixed** $M$, for all sufficiently small $\epsilon>0$, let
$$
       X=e^{-2E},\quad W=e^{2ip},\quad
       x=(1-X)/\epsilon,\quad v=(1-\bar W)/\epsilon,\quad y=|v|.
$$
Allow $E=+\infty$ by setting $X=0$. Assume the one-component cone $\sinh(E/2)\ge|\sin(p/2)|$ and impose $y\le\lambda x$ if $A<y<B$. Then
$$
                        G_M(x)+\Re G_M(v)\ge0 .                     \tag{9}
$$
In fact the left side is at least a positive fixed multiple of $G_M(x)$. The same assertion holds for the continuum inputs in (6), with $v=iy$.

Here is a sequential proof of uniformity. If necessary take $M_j\to\infty$, $\epsilon_j\to0$, $\epsilon_j M_j\to0$, and points with $x_j>0$ violating a small fixed ratio margin. Such sequences would exist on failure of the iterated assertion since the violating $\epsilon$ can be taken arbitrarily small at each exceptional $M$. Work on subsequences as needed. When $\epsilon x\to0$ the one-component cone gives
$$
       y\le(1+o(1))x ,
$$
because $|1-e^{2ip}|\le2(1-e^{-E})e^{E/2}$ and $1-X=(1-e^{-E})(1+e^{-E})$. For bounded $y$, $\Re v=\epsilon y^2/2$, so the imaginary-axis approximation holds, also in angle as $y\to0$ through positive values.

* For $x$ tending to a positive finite limit, the limiting pair obeys (6). The strict extra requirement is imposed on an open interval, and its endpoints are covered by the outside estimate. The cap tends to identity on compact sets.
* For $x\to0$, the first equivalent of (5) applies with $T_M(v)/v\to1$ at nonzero arguments. The limiting lower ratio is at least $1-\cos(\pi\eta/2)>0$ because $(2+\eta)\pi/2=\pi+\pi\eta/2$ and $\limsup y/x\le1$.
* For $x\to\infty$, $T_M(x)\to\infty$. Bounded $|T_M(v)|$ is harmless. Otherwise take it tending to infinity. If $\epsilon x\to0$, then by (8) the upper limit of $|T_M(v)|/T_M(x)$ is at most $c_d^{-1/d}$. If $\epsilon x$ is bounded below, $x/M\to\infty$ and $T_M(x)/M\to1$, whereas $|T_M(v)|\le M$. Use (5) at infinity and $|\arg T_M(v)|\le\pi/2$. The lower ratio is at least $1-c_d^{-(2-\eta)/d}\cos(\pi\eta/2)>0$.

Any positive margin smaller than all these lower bounds works in the iterated assertion. Zero $x$ has zero $y$ by the cone. The continuum proof is the same sequence argument with $|v|\le x$ exactly, ignoring $\epsilon$. This proves (9).

