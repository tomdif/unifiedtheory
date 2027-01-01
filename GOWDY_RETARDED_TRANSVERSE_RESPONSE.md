# Retarded response of the second Gowdy polarization

In the unpolarized Gowdy wave map, a classical wave running along a target geodesic changes the subsequent vacuum fluctuations normal to that geodesic. The response between separated area times is finite in the continuum. It changes the target Killing current that determines the backreaction on the first polarization. A single standing wave produces a second spatial harmonic in the normal variance. The result below is perturbative in the wave intensity and at one loop in the transverse field. The polarized background itself obeys the exact classical field equation. [Ringström, equations for the Gowdy wave map](https://people.kth.se/~hansr/disc.pdf) · [Equal-time interaction in the two-polarization model](GOWDY_TWO_POLARIZATION_VERTEX.md).

## A coordinate-independent insertion

Choose a target geodesic and its unit-speed translation Killing field \(K\). Fermi coordinates \(x,y\) about the geodesic give the target metric \(dy^2+\cosh^2 y\,dx^2\), with \(K=\partial_x\). The scalar \(||K||^2-1=\sinh^2 y\) measures departures from the geodesic relative to the chosen background. This observable is invariant when both the field and the reference geodesic with its translation are transformed by a target isometry. Spatial Fourier phases below are relative to the specified spatial phase of the background.

Write \(t>0\) for area time, use \(dz/(2\pi)\), and take unit wave-map action coefficient. To count powers of the target curvature one can use \(\cosh^2(\sqrt\lambda\,y)\) and set \(\lambda=1\) at the end. An on-shell polarized background \(y=0,\ x=x_0\) satisfies \(\partial_t(t x_t)-t x_{zz}=0\). With \(X=x_{0,t}^2-x_{0,z}^2\), the quadratic action of its normal fluctuation and its interaction Hamiltonian are

\[
 S_y^{(2)}=\frac12\int t[(\partial_ty)^2-(\partial_zy)^2+\lambda X y^2]
                  \,dt\,\frac{dz}{2\pi},\qquad
 H_{\rm int}(u)=-\frac{\lambda u}{2}\int X(u,z)y(u,z)^2\frac{dz}{2\pi}.
\]

Consequently the transverse Jacobi equation is
\(\ddot y+t^{-1}\dot y-y_{zz}-\lambda Xy=0\). The longitudinal fluctuation decouples in this quadratic action. At a specified preparation time \(t_0>0\) give the normal field the outgoing free Hankel Cauchy data
\(w_j(t)=\sqrt{\pi}\,H_0^{(2)}(|j|t)/2\) for \(j\ne0\). Keep a regular zero-mode state, for example \(w_0(t)=[1-i\log(t/t_0)]/\sqrt2\). All satisfy \(it(\bar w_j\dot w_j-\dot{\bar w}_j w_j)=1\). Holding these data fixed while varying \(X\) defines the retarded experiment.

## The finite retarded kernel

Let \(Y=:y^2:\), using the same reference subtraction in both runs. Put \(W_j(t,u)=w_j(t)\bar w_j(u)\) and write \(X_\ell,Y_\ell\) for Fourier coefficients. To first order in \(\lambda X\), at one loop,

\[
 \delta\langle Y_\ell(t)\rangle=\hbar\lambda\int_{t_0}^t K_\ell(t,u)X_\ell(u)\,du,
 \qquad
 K_\ell(t,u)=-2u\sum_{j\in\mathbb Z}\operatorname{Im}
       [W_j(t,u)W_{\ell-j}(t,u)] .
\]

The sign and factor follow from \(i\langle[H_{\rm int}(u),Y(t)]\rangle/\hbar\) and the two cross contractions of the normal squares. In position space the kernel is proportional to \(\operatorname{Im}W(t,z;u,z')^2\); the real-field commutator has causal support when its homogeneous mode is included. At each fixed Fourier label the summands are \(O_\ell((1+|j|)^{-2})\) uniformly on compact positive time intervals. This absolute convergence also justifies the fixed-label continuum limit of the first variation of the free Jacobi evolution.

For every fixed \(\ell\), with \(h=t-u\downarrow0\),

\[
 K_\ell(t,t-h)=\frac1t\sum_{j\ge1}\frac{\sin(2jh)}{j^2}+O_\ell(h)
     =\frac{2}{t}\,h\log(1/h)+O_\ell(h).
\]

To verify the coefficient, the leading large-\(|j|\) product is
\(\exp[-i(|j|+|\ell-j|)h]/(4tu|j||\ell-j|)\). Differentiating the Hankel remainders once gives a summable \(O_\ell(j^{-2})\) bound after removing this leading term. Their imaginary parts vanish at \(h=0\). Replacing the leading product's denominator by \(j^2\) costs \(O_\ell(h)\) after summation, using the \(O_\ell(|j|^{-3})\) difference and \(|\sin(kh)|\le |k|h\). Replacing its constant frequency offset \(\pm\ell\) also costs \(O_\ell(h)\). The remaining series has derivative \(-2\log(2\sin h)\) for \(0<h<\pi\), obtained by Abel summation. Every regular homogeneous Gaussian contributes only \(O_\ell(h)\). The universal logarithm implies strict positive response for all sufficiently small *separated* positive time delays, including under sufficiently narrow disjoint smooth time smearings. Local changes of renormalization supported at coincidence cannot cancel this separated kernel. [Hankel and differentiated asymptotics](https://dlmf.nist.gov/10.17) · [Hollands and Wald on local Wick ambiguities](https://arxiv.org/abs/gr-qc/0103074).

## On-shell backgrounds and current backreaction

For \(x_0=p\log(t/t_*)\), \(X=p^2/t^2\). Each nonzero transverse mode obeys the Bessel equation of order \(\sqrt{\lambda}|p|\) with the prescribed order-zero Hankel initial data. At \(\lambda=1\) the one-loop term of order \(p^2\) at \(t_0+h\) is

\[
 \delta\langle\overline{Y}(t_0+h)\rangle
     =\frac{\hbar p^2}{t_0^3} h^2\log(1/h)+O(\hbar p^2 h^2).
\]

The scale in the logarithm can be changed by shifting the \(O(h^2)\) term. Here the circle has circumference \(2\pi\). This experiment prepares the same normal covariance at \(t_0\) on the two backgrounds. Independently preparing the exact order-\(|p|\) outgoing state at each \(p\) defines a different comparison.

The target translation has classical current \((t\cosh^2y\,x_t,-t\cosh^2y\,x_z)\). In the semiclassical background equation its memory contribution is \((t x_{0,t},-t x_{0,z})\,\lambda\,\delta\langle Y\rangle\). At fixed homogeneous conserved charge the compensating variation of the axial velocity is \(\delta\dot x_{\rm mem}/\dot x_0=-\lambda\,\delta\langle\overline Y\rangle\), up to higher orders. This is order \(\hbar\lambda^2p^2\) in fractional velocity and order \(\hbar\lambda^2p^3\) in the axial current evaluated at the uncorrected velocity. Free tadpoles and local terms depend on the subtraction prescription. The term displayed here compares propagation of the same initially prepared covariance and is fixed at unequal times. Equivalently, the retarded susceptibility is the two-insertion term in the normal-field one-loop background functional, quadratic in the intensity \(X\).

For a genuine spatial wave take \(x_0=\varepsilon J_0(kt)\cos(kz)\) for integer \(k\ge1\). It obeys the polarized equation and has zero total spatial momentum. Its intensity has a cosine coefficient at \(2k\) of

\[
 X^{\cos}_{2k}(t)
    =\frac{\varepsilon^2 k^2}{2}
       [J_0(kt)^2+J_1(kt)^2]>0 .
\]

Positivity follows from uniqueness for the Bessel equation since a nonzero solution cannot vanish together with its derivative. The \(2k\) cosine coefficient of \(\delta\langle Y(t_0+h)\rangle\) is therefore \(\hbar\lambda X^{\cos}_{2k}(t_0)h^2\log(1/h)/t_0+O(\hbar\lambda\varepsilon^2h^2)\) to first order in the intensity. This gives a spatially resolved signature of interaction between the parallel classical mode and normal quantum fluctuations.

With \(t_0=1,\ t=1.27\), the homogeneous retarded integral divided by \(\hbar p^2\) gave \(0.126305760,\ 0.126332667,\ 0.126334067\) at cutoffs 64, 256, and 512. At each cutoff direct propagation of Bessel solutions of orders 0.02 and 0.04 with the same initial data reproduced the quoted coefficient. In the inhomogeneous test, \(k=2,\ t=1.22\), and a symmetric Fourier cutoff of 7 gave \(0.062927078\) for the \(2k\) cosine response divided by \(\hbar\varepsilon^2\). Direct integration of the coupled finite mode equations reproduced it. The continuum statement follows from the convergent series. These calculations concern the area-time wave map with a specified initial state; they do not construct a vacuum of the full interacting unpolarized theory or solve the gravitational clock constraints. [Independent Bessel and coupled-mode checks](scripts/tensor_gowdy_retarded_transverse.py).
