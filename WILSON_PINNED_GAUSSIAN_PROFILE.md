# The sharp Gaussian calibration of the spatial test

29 December 2026 · Finite and limiting calculations for review · [Spatial test](WILSON_BRIDGE_STIFFNESS.md) · [Single crossing](WILSON_MIDPOINT_TRANSFER.md) · [Checks](scripts/wilson_midpoint_transfer_checks.py)

## 1. A single step

Allow Euclidean endpoints in the single-crossing proof, with integrable joint law and conditional independence after the Gaussian insertion. No compactness is needed in the projection proof for bounded functions. For a Gaussian pair with precision
$$
          \begin{pmatrix}a&-b\\ -b&c\end{pmatrix},
            \quad a,c>0,\quad b>0,\quad ac>b^2,
$$
the ordinary Poincaré constant of the arithmetic midpoint is
$$
          \kappa=\frac{4(ac-b^2)}{a+c+2b}.
$$
This follows from its variance and the ordinary Gaussian inequality, with equality in the linear direction. The largest correlation between centered functions of the two coordinates is $b/\sqrt{ac}$ by the Hermite basis. The one-step upper bound on this correlation is
$$
    (1+\kappa/(2b))^{-1}=\frac{b(a+c+2b)}{b(a+c)+2ac}.
$$
After putting the expressions over a common denominator, the difference of the two numerators divided by $b$ is
$$
     \sqrt{ac}(a+c+2b)-b(a+c)-2ac
                          =(\sqrt{ac}-b)(\sqrt a-\sqrt c)^2.
$$
In the symmetric case the upper bound is exact, including for correlation arbitrarily near one. This also follows by using a linear observation in both projections, and truncating if necessary.

## 2. The whole strip

Take a single Euclidean field $x_0,\ldots,x_{3n}$ with fixed ends and action
$$
   \frac b2\sum_{i=0}^{3n-1}(x_{i+1}-x_i)^2
      +b(\cosh\theta-1)\sum_{i=1}^{3n-1}x_i^2,\qquad
               \theta=z/n,\quad z=\ell m\ge0 .
$$
Here $m$ is a free oscillator energy in physical units and $n$ is the number of ticks in length $\ell$. The positive mass infinite-chain Green function is proportional to $e^{-\theta |i-j|}$ by the second-order recurrence. At zero mass use the pinned bridge itself. For $i\le j$ the conditional covariance is
$$
       C_{ij}=\frac{\sinh(i\theta)\sinh((3n-j)\theta)}
                       {b\sinh\theta\sinh(3n\theta)} ,
      \qquad C_{ij}\big|_{z=0}=\frac{i(3n-j)}{3nb}.                 \tag{1}
$$
The inverse tridiagonal identity follows by zero boundary values and applying $b(2\cosh\theta-S-S^*)$ to either coordinate, with $S$ a unit shift. The jump at $i=j$ gives one. In particular the correlation between the two inner coordinates is exactly
$$
           \frac{\sinh z}{\sinh(2z)}=\frac1{2\cosh z}.
$$
Let $s_j^2=(C_{jj}+2C_{j,j+1}+C_{j+1,j+1})/4$. This is the conditional midpoint variance. For $n\le j<2n$, uniformly at fixed $z$ with $t=j/n$,
$$
 \frac{n}{b s_j^2}=a_z(t)+O_z(1/n),\qquad
 a_z(t)=
 \begin{cases}
  z\big(\coth(zt)+\coth(z(3-t))\big),&z>0,\\
  1/t+1/(3-t),&z=0 .
 \end{cases}                                                       \tag{2}
$$
Indeed the two terms displaced by one tick in the midpoint variance change the scaled answer by $O_z(1/n)$ by (1), and the scaled variance stays bounded away from zero. Integrating gives
$$
      A_z=\int_1^2 a_z(t)\,dt=2\log(2\cosh z).
$$
Thus the [bridge test](WILSON_BRIDGE_STIFFNESS.md#1-one-time-sampled-inside-a-strip) returns exactly $m$ at positive mass. At zero mass it gives precisely the excluded equality $A_0=\log 4$. Even when the time steps become very small the accumulated test distinguishes a strict improvement on the correct scale.

## 3. Why the additive allowance does not change the threshold

The Gaussian bridge has exactly the integrated inequality of (1) there at $a=a_z$ up to $O_z(1/n)$ additive error. Indeed conditional variance is bounded by $s_j^2$ times the mean squared derivative, and for $|H|\le1$ the variance is at most one. This holds also with arbitrary random end values. The constant is optimal for the test on all bounded readings, even with a vanishing additive allowance. To see necessity take a smooth truncation $\phi_R$ of the identity, equal to the identity on $[-R,R]$, bounded by $2R$ and with derivative in $[0,1]$. Test with
$$
     H=\frac1{2R}\phi_R\left(
       \frac{M-\mathbb E[M\mid I,j]}{s_j}\right).
$$
After multiplication by $4R^2$ the expectation in the defect is
$$
  \frac1n\sum_{j=n}^{2n-1}
      \left[a(j/n)\operatorname{Var}\phi_R(W)
        -\frac{n}{b s_j^2}\mathbb E|\phi_R'(W)|^2\right],
                    \qquad W\sim N(0,1).
$$
Take $n\to\infty$ before $R\to\infty$. The resulting limit is $A-A_z$, so a positive excess forces a positive deficit already at some fixed $R$. One can localize this argument to subintervals of positions by zeroing the test elsewhere. These tests are for the scalar model. For a gauge model their analogues would have to respect the stated invariance. No Wilson estimate, positive or negative, follows from this check alone.
