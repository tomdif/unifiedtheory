# Logarithmic forest stiffness on the pinned Gowdy strip

At fixed inertia \(I>0\), the random-forest term in the Busemann effective action has a Hessian that grows logarithmically relative to the bare Dirichlet energy of a smooth translation. This already occurs at the flat configuration \(P=0\), for the native spacetime graph with its actual spatial pins and continuous-time limit. It rules out a configuration-uniform upper Hessian estimate as a way to prove finite bare-stiffness fluctuations. It does not determine the variance under the interacting ground-state measure. [Pinned-chain effective action and transfer](GOWDY_INTERACTING_VACUUM_MEASURE.md)

## Exact graph identity

Set \(D_{ii}=e^{P_i}\) for mobile sites and \(w_{ij}=c_{ij}e^{P_i+P_j}\). The pinned heights and test translations vanish on the boundary. Conjugating the Dirichlet matrix gives

\[
 D^{-1}L_w D^{-1}=L_c+\operatorname{diag}v,\qquad
 v_i=\sum_{j\sim i}c_{ij}(e^{P_j-P_i}-1).
\]

This follows by inspecting the off-diagonal and diagonal entries and includes edges to pins. The \(2\sum P_i\) from the determinant is affine. In the direction \(P=s f\), write \(G=L_c^{-1}\); the **full** log-determinant Hessian at zero is

\[
 {\cal F}(f)=
 \sum_i G_{ii}\sum_{j\sim i}c_{ij}(f_j-f_i)^2
 -\sum_{i,j} G_{ij}^2 (L_cf)_i(L_cf)_j .
\]

Indeed \(v_i'=-(L_cf)_i\) and \(v_i''=\sum c_{ij}(f_j-f_i)^2\), so the formula follows by differentiating the trace log twice. Both sums are nonnegative, the second by the Schur product theorem. Their difference is nonnegative by the matrix-tree formula: it equals the forest variance of \(\sum_{e=ij}(f_i+f_j)1_e\). Its contribution to the effective action Hessian is \({\cal F}/2\).

## The native ordered limit

Take a spatial interval of unit length with \(N\) bonds, \(a=1/N\), Euclidean time step \(\delta\), and conductances \(c_x=I\delta/a,\ c_t=Ia/\delta\). Use a smooth nonzero test \(f(x,t)\) of compact support in the spatial interior and in time. At each fixed \(N\), first take continuous time, then remove the time caps at fixed observation support. The flat comparison Green matrix becomes

\[
 G^a_{ij}(t)=\frac1{2I}\sum_{m=1}^{N-1}
    \frac{\varphi_m(i)\varphi_m(j)}{d_m}\,e^{-d_m|t|/a},
 \quad
 d_m=2\sin\frac{\pi m}{2N},\qquad
 \varphi_m(i)=\sqrt{2/N}\sin\frac{\pi mi}{N}.
\]

For example the infinite discrete time kernel of each sine mode is \(e^{-\gamma_m|\ell|}/(2c_t\sinh\gamma_m)\), \(\cosh\gamma_m=1+c_xd_m^2/(2c_t)\). At finite time endpoints the difference from the infinite-time kernel solves the homogeneous one-dimensional boundary problem; for each fixed \(N\) its exponential decay in the distance from the endpoints gives the same large-slab limit after taking continuous time. Every \(d_m>0\).

At any positive distance from the spatial boundary,

\[
 G^a_{ii}(0)=\frac{\log N}{2\pi I}+O(1).
\]

Replacing \(1/d_m\) by \(N/(\pi m)\) has uniformly bounded error per summand before the \(1/N\) normalization. The oscillatory part of \(\sum_m\sin^2(\pi mi/N)/m\) is bounded uniformly away from the boundary. The first graph sum therefore equals \(\log N/(\pi I)\) times the bare energy, up to \(O(1)\), because every interior edge is counted at both ends. Here the continuous-time bare energy of the discrete samples is

\[
 {\cal E}_a(f)=I\int\left(a\sum_i\dot f_i^2+
                        a^{-1}\sum_{i=0}^{N-1}(f_{i+1}-f_i)^2\right)dt .
\]

The second graph sum stays bounded. In the time limit \(L_cf/\delta\to Ia h\) with \(h_i=-\ddot f_i+a^{-2}(L_D f)_i\), uniformly bounded as \(a\downarrow0\). Orthogonality in the two vertex sums gives

\[
 I^2 a^2\int_{\mathbb R}\sum_{ij}G^a_{ij}(s)^2\,ds
 =\frac{a^3}{4}\sum_{m=1}^{N-1}d_m^{-3}
 \le\frac{\zeta(3)}{32}
\]

because \(d_m\ge2m/N\). Multiplying by the duration of the test and \(\|h\|_\infty^2\) bounds the double integral in the graph formula. Thus

\[
 \frac{{\cal F}_a(f)}{{\cal E}_a(f)}
     =\frac{\log N}{\pi I}+O_f(1).
\]

The same identity per unit Euclidean time holds for a static smooth interior spatial profile on the stationary strip. At fixed \(N\), its determinant per unit time can also be obtained by temporal Fourier integration. Up to terms affine in \(P\), it is \(a^{-1}\operatorname{Tr}\sqrt{L_D+\operatorname{diag}\sum_{j\sim_x i}(e^{P_j-P_i}-1)}\). The difference from its flat value follows by integrating \(\log[(\omega^2+k^2)/(\omega^2+k_0^2)]\) over \(d\omega/(2\pi)\).

An independent check at \(I=1.3\) gives full log-determinant Hessians \(8.5233050\) and \(10.3112294\) at 32 and 64 spatial bonds by each of the Green and square-root trace calculations. Between 1024 and 2048 bonds the slope of the forest-to-bare ratio per \(\log N\) was \(0.2448571\), with theoretical coefficient \(1/(\pi I)=0.2448538\). These are Hessians evaluated at one field configuration. Extending them to an averaged Fisher-information estimate would require bounds for the random weighted Green matrix or a different representation of the marginal. [Reproducible strip test](scripts/tensor_gowdy_forest_logarithm.py)

## Stability of the logarithm on smooth nonflat configurations

The coefficient also holds about every prescribed smooth bounded spacetime configuration \(P\) with its first two derivatives uniformly bounded and with the specified pins. One may take \(P\) compactly supported in time. On spatial counting measure times continuous \(dt\), the conjugated comparison operator is

\[
 H_P=H_0+V,\quad H_0=Ia[-\partial_t^2+a^{-2} L_D],\qquad
 V_i=Ia(P_{i,tt}+P_{i,t}^2)+(I/a)\sum_{j\sim_x i}(e^{P_j-P_i}-1).
\]

This is the continuous-time limit of the same diagonal term above. In particular \(e^{-P}[-\partial_t(e^{2P}\partial_t)]e^{-P}=-\partial_t^2+P_{tt}+P_t^2\). Neighbor cancellation gives \(\|V\|_\infty\le C Ia\). Also \(H_P\ge c Ia\) for some \(c>0\) independent of \(a\): before conjugation its spatial Dirichlet energy bounds the ordinary spatial Dirichlet energy of \(e^{-P}\psi\) up to a constant, and the latter has a uniform gap in inverse-length units. Write \(G_P=H_P^{-1}\). For \(v=(i,t)\) the free kernel column \(G_0\delta_v\) belongs to \(L^2\) and

\[
 \|G_0\delta_v\|_2^2=\frac{a}{4I^2}
       \sum_m\varphi_m(i)^2d_m^{-3}\le \frac{C}{a}.
\]

The resolvent identity gives
\(\|G_P\delta_v\|_2\le(1+\|G_P\|\|V\|_\infty)\|G_0\delta_v\|_2\).
Using it on the two sides of \(G_P-G_0=-G_0VG_P\) gives
\(|G_P(v,v)-G_0(v,v)|\le C Ia\|G_0\delta_v\|_2^2=O(1)\).
One can first smear the temporal point and pass to the limit using the continuous kernels at each fixed spatial mesh.

For \(P+s f\), \(\|V'\|_\infty=O(Ia)\) by the same neighbor cancellation and
\(V_i''=2Ia\dot f_i^2+(I/a)\sum e^{P_j-P_i}(f_j-f_i)^2\).
The second trace in the Hessian stays bounded: integrate the squared column estimate over the support of \(V'\) and multiply by \(\|V'\|_\infty^2\). In the first trace the spatial weights \(e^{P_j-P_i}=1+O(a)\); its time weights are unchanged. Replacing the diagonal by the free one costs only \(O(1)\). Hence the same \(\log N/(\pi I)\) coefficient holds for the full forest Hessian about these nonflat \(P\), uniformly for prescribed bounds on the field and its derivatives. Controlling the probability of such regularity under the quantum measure is a separate question.
