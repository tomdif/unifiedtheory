# A positive boundary port for the first variation of a Gowdy area graph

The half-space construction admits a local modification that gives the correct field covariance and complex field amplitude for every infinitesimal nonuniform slice change about uniform area. The same class of boundary profiles fails the second-variation test on measurable spacelike graphs. The input \(f(z)\) throughout is an externally chosen area reading. The dark-band limits of large depth, refined half-space mesh and strong penalty are assumed when using the exact extension formulas. [Uniform half-space matrix check](scripts/tensor_gowdy_harmonic_extension.py) · [Gowdy graph wave equation and marked coordinates](GOWDY_LOCAL_CLOCK_WAVE.md)

## The first variation distinguishes two local models

At \(T>0\) let \(u_n(T)=\sqrt{\pi T}\,H_0^{(2)}(|n|T)/2\) be the positive-frequency branch of the scaled field. Use the ordinary \(2\pi\)-periodic spatial coordinate \(Z=z\). The uniform field variance in mode \(n\ne0\) is
\[
 S_n(T)=|u_n(T)|^2=\mathbb E\frac{1}{2a_n},\qquad
 a_n=\sqrt{n^2+m^2},\qquad m=\frac{XY}{2T},\qquad X,Y\sim {\cal N}(0,1)
\]
with independent \(X,Y\). On a graph \(f(z)=T+\varepsilon h(z)\) the incoming field \(u_n(T)e^{inz}\) becomes \(u_n(f(z))e^{inz}\). Differentiating its real equal-time two-point function on the two external positions gives
\[
 (\delta S_{\rm wave})_{kl}=\widehat h_{k-l}\frac{S'_k+S'_l}{2}.
\]
The same formula follows from the complex two-point function because the equal-time imaginary Wronskian terms cancel. Defining a different canonical field momentum on the graph cannot change the field-field covariance at the same marked \(z\). The analysis uses nonzero modes. Periodic odd spatial harmonics form a consistent sector for a \(\pi\)-periodic graph profile and have no homogeneous-mode ambiguity. The quantum treatment of nonuniform free-field Cauchy slices is established in one spatial dimension. [Torre and Varadarajan](https://arxiv.org/abs/hep-th/9707221)

There are two local realizations of the same uniform function \(S_n(T)\). First keep the real standard Gaussian boundary vector \(g(X,Y)\), with \(|g|^2dX\,dY\) the Gaussian probability measure, and insert \(f(z)\) directly into the bulk squared mass. The resulting variance is the boundary average of \((-\partial_z^2+(XY)^2/(4f(z)^2))^{-1/2}/2\). The divided difference of \(x^{-1/2}\) is \(-1/[a_k a_l(a_k+a_l)]\) at \(x=a_k^2,y=a_l^2\). Thus the first derivative per unit \(\widehat h_{k-l}\) is \(\mathbb E[m^2/(T a_k a_l(a_k+a_l))]\). The wave derivative exceeds it by
\[
 \mathbb E\left[
 \frac{m^2(a_k-a_l)^2(a_k^2+3a_k a_l+a_l^2)}
 {4T a_k^3a_l^3(a_k+a_l)}\right].
\]
This is strictly positive when \(|k|\ne|l|\). Uniform slice tests only probe the equality case.

For a second realization, freeze the positive bulk operator at an arbitrary fixed reference \(T_*>0\):
\[
 A_*=\sqrt{-\partial_z^2+(XY)^2/(4T_*^2)},\qquad
 g_T(X,Y)=\sqrt{T/T_*}\,g((T/T_*)X,Y).
\]
The microscopic bulk constraint uses \(A_*^2\) and ordinary local differences. Its decaying solution uses the square root. The normalized boundary profile \(g_T\) moves the scaling into one Gaussian channel. Changing integration variable \(X\) shows that the variance is exactly the same \(S_n(T)\) for all uniform \(T\). The value of \(T_*\) only sets the channel coordinate convention.

Define the on-site boundary map \((J_f b)(z,X,Y)=g_{f(z)}(X,Y)b(z)\), and set the dark extension \(K_fb(y)=e^{-yA_*}J_fb\). Its Gram operator is
\[
 S_f=K_f^\dagger K_f=J_f^\dagger(2A_*)^{-1}J_f.
\]
Positivity holds for all profiles. Its first derivative at uniform \(T\) is the sum of the variations of its two boundary legs. The profile is real, so each uniform leg gives \(S'_n/2\). The full off-diagonal derivative is therefore precisely \(\widehat h_{k-l}(S'_k+S'_l)/2\). Physically, a change of boundary profile alters how much of each fixed massive channel enters the measured field. Nonuniform changes of the original bulk masses instead perturb the propagation inside each channel.

## The actual dark-state phase gives the complex field tangent

Along a path of readings write the dark state as \(K_f b\). Use the same depth-integrated field readout as on the uniform slice with the local profile on its output leg. It gives \(\Phi=J_f^\dagger\int_0^\infty K_f b\,dy/2=S_f b\). For the externally marked lapse \(h=\dot f\), the actual local boundary energy \(h|\psi(0)|^2/2\) compresses on raw boundary amplitudes to multiplication by \(h/2\), since every \(g_f\) has unit norm. Taking \(h\ge0\) gives a positive boundary energy. Signed variations can be extracted from differences of positive profiles.

In the ideal projected Schrödinger evolution, \(iS_f\dot b=(h/2-iK_f^\dagger\dot K_f)b\). Differentiating the field readout eliminates one of the two transport terms:
\[
 \dot\Phi=(\dot K_f^\dagger K_f-ih/2)b .
\]
At a uniform initial slice \(\dot K_f^\dagger K_f=hS'_T/2\), with the lapse on the **left**. For an arbitrary incoming positive-frequency superposition the result is
\[
 \dot\Phi=h\,\frac{S'_T-i}{2S_T}\,\Phi .
\]
The Hankel Wronskian gives \(u'_n/u_n=(S'_n-i)/(2S_n)\). The microscopic derivative thus agrees with the complex field restricted to the moving graph, including the phase of each Fourier transfer from \(l\) to \(k\). This proves the tangent of the field mode functions. The conjugate-momentum covariance on general graphs requires further derivatives. No uniform lower bound on the full strong-penalty limit as the external spatial cutoff grows is assumed.

## A second measurement rules out an all-orders boundary-profile solution

Take the wider class of fixed elliptic channel operators \(A_n=\sqrt{n^2+B}\) with \(B\ge0\), real boundary vectors \(g_T\) twice differentiable in norm at fixed \(T\), and correct uniform \(S_n(T)\) in a neighborhood. The single incoming mode contribution to the real field covariance has a symmetric kernel in the two endpoint times. The true kernel is \({\rm Re}[u_n(T_1)\overline{u_n(T_2)}]\), and the profile kernel is \(\langle g_{T_1},A_n^{-1}g_{T_2}\rangle/2\). They agree along the diagonal. Their mixed second-derivative difference on that diagonal is
\[
 b_n=|u'_n(T)|^2-\tfrac12\langle g'_T,A_n^{-1}g'_T\rangle .
\]
The pure second derivative at either endpoint differs by \(-b_n\), by twice differentiating the diagonal equality. Thus the difference of their second variations on a graph has integral kernel
\[
 -[h(z)-h(z')]^2\sum_n b_n e^{in(z-z')},
\]
using normalized circle measure. For \(h(z)=\cos(qz)\) its \(k,k\) Fourier entry equals
\[
 \frac{b_{k+q}+b_{k-q}}{2}-b_k .
\]
Adding a constant to \(h\) leaves this discrepancy unchanged, so the result also applies to everywhere-forward deformations. These expressions can first be evaluated one Fourier matrix element at a time with a finite spatial cutoff containing the required modes.

At fixed \(T>0\) the asymptotic Hankel derivative gives \(|u'_n|^2=|n|/2+O(1/|n|)\), and the channel contribution is bounded by \(\|g'_T\|^2/(2|n|)\). For \(k=1\) and even \(q\to\infty\) the discrepancy divided by \(q\) tends to \(1/2\). All three measured modes are odd and nonzero. One takes the graph derivative first, at each fixed \(q\) with \(|\varepsilon q|<1\), keeps the required Fourier modes, and then increases \(q\). This test excludes exact second-order covariance for this whole stationary elliptic bulk and smooth, on-site, reading-dependent boundary-vector class. The result allows other mechanisms involving derivatives of the reading, spatial transport or additional dynamical fields.

## Reproduction

At \(T=T_*=1\), the \(k=1,l=3\) first derivative per unit lapse Fourier component was \(0.024472854701\) for the wave and \(0.011195615922\) for the substituted bulk. The boundary dilation gave \(0.024472854702\). On a positive lapse the independent complex mode derivative from 1 to 5 agreed within \(1.2\times10^{-11}\). For \(k=1,q=4\), direct summation of fields on the curved graphs at step \(0.00125\) gave second-variation difference \(1.612723129\), against the analytic \(1.612711781\). At \(q=512\) the difference divided by \(q\) was \(0.49933837\). [Executable covariance and phase checks](scripts/tensor_gowdy_halfspace_graph.py)
