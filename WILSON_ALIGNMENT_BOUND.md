# Opposite-cut alignment on one axis and two Wilson bounds

The complete-cut test in [WILSON_WINDOW_FINE §8](WILSON_WINDOW_FINE.md#8-a-test-on-the-ordinary-cube-that-needs-no-detector-data) has two equivalent forms. One uses bounded predictions of single displacement bits. The other uses changes in conditional link means under Gaussian observation of a single cut. Both can be restricted to **one spatial axis and shifts smaller than any fixed inverse power of the physical side**. For the Gaussian form two parts of the observation range can be discarded by unconditional finite Wilson estimates. The central range remains open.

## 1. Statement and order

Take the ordinary isotropic periodic four-dimensional \(SU(2)\) Wilson cube, side \(L=PD\) even, \(L\ge 4\), with coefficient \(\beta>0\) multiplying the real half-trace in the log density. Use the actual coefficient at the given pair. Let \(f\) be the joint density of the opposite spatial cuts \(X,Y\), let \(\bar f\) average all fine spatial translations of the second argument and let \(I=\log(f/\bar f)\) under \(f\). Write \(T=P^{1-\delta}\), \(0<\delta\le1\). Call a random variable controlled if
\[
   \Pr\{U>B_P\}=o(1)\quad\text{for some } 1\le B_P\le T P^{o(1)}.       \tag{1}
\]
All asymptotic statements use the same witnesses, with arbitrarily late full meshes at arbitrarily large retained periods. The finite comparisons below also apply on the ordered tails. In particular \(\log P\) is always an affordable additional threshold. No bound on \(\log D\) in terms of \(P\) is used.

Fix any \(a>0\). For sufficiently late meshes put
\[
  M=2^m\le D P^{-a}<2^{m+1}.
\]
Draw a uniform unknown \(H\in\{0,\ldots,M-1\}\), and put \(Y'=U_{-H}Y\), with \(U\) denoting tick translations along the **first** axis. Observe \(X,Y'\). Then the following are equivalent.

1. \(I\) is controlled, the likelihood condition (15) of the fine window note.
2. The sum \(V\) of squared posterior bit biases in §3 is controlled.
3. The integral \(A_{\rm mid}\) of squared posterior link-mean differences in §§4–5 is controlled.

Each of these, together with the upper bound on \(\log(1+z_v(s))\) of that note at \(s\sim\alpha\log P\), gives \(m_{\rm selected}\ge 3\delta/\alpha\) **conditional** on the stated detector and reconstruction. The equivalences and the endpoint bounds below need no reconstruction.

## 2. Removing two axes and all larger displacements

For \(i=1,2,3\) write \(B_i\) for the uniform translation average along axis \(i\) and \(J=\log(f/B_1 f)\) under \(f\). For any \(t>0\),
\[
 \Pr(I>3u)\le \frac{3}{1-e^{-t}}\Pr(J>u-t),\qquad
 \Pr(J>u+t)\le\Pr(I>u)+e^{-t}.                                     \tag{2}
\]
For the first inequality telescope \(I\) by successively applying the three averages. In the term at step \(i\) the log ratio is \(\log(Af/AB_i f)\), where \(A\) averages the preceding axes. Its distribution under \(f\) is that under \(Af\) by invariance of this ratio. On the event that it exceeds \(u\), the mass of \(Af\) there coming from \(f\le e^{u-t}B_i f\) is at most \(e^{-t}\) times the event mass. Sum over steps and use isotropy for the three one-axis laws. For the reverse bound use \(\mathbb E_f[\bar f/(B_1f)]=1\), by averaging the invariant integrand's multiplier \(f\) over the first axis.

Put \(f_h(x,y')=f(x,U_h y')\), \(g=M^{-1}\sum_{h<M} f_h\) and \(J_M=\log(f_H/g)(X,Y')\). In this experiment \(J\) has the law of \(\log(f_H/B_1 f)(X,Y')\). Therefore
\[
 J\le J_M+\log(L/M),\qquad
 \Pr(J_M>u+t)\le\Pr(J>u)+e^{-t}.                                   \tag{3}
\]
Indeed \(g\le(L/M)B_1 f\) and \(\mathbb E_g[(B_1f)/g]=1\). The first inequality uses the indicated coupling. Now \(\log(L/M)\le(1+a)\log P+\log2\), proving the equivalence of control for \(I\) and \(J_M\). In fact the proof allows **any** power of two \(M\le L\) with \(\log(L/M)\le T P^{o(1)}\). For \(0<\delta<1\) one can use the largest power of two below \(D\exp(-T/100)\). It exists eventually in the ordered limits and tests displacements of at most \(\exp(-T/100)\) in physical units.

## 3. A bounded test and a necessary sum of twist defects

Given \(X,Y'\), reveal the actual binary digits of \(H\) in any fixed order, represented by signs \(S_j\). Define
\[
 b_j=\mathbb E[S_j\mid X,Y',S_1,\ldots,S_{j-1}],\qquad V=\sum_{j=1}^m b_j^2 .
\]
These are ordinary conditional probabilities. For instance, revealing the most significant bit first compares two adjacent intervals of shifts of equal length at each stage. The prediction uses the same observed cuts at every stage. Since the prior is uniform, \(J_M=\sum_j\log(1+S_j b_j)\). Conditional on the past and cuts,
\[
 \mathbb E(1+S_j b_j)=1+b_j^2\le e^{b_j^2},\quad
 \mathbb E(1+S_j b_j)^{-1/2}
 =\sqrt{(1+\sqrt{1-b_j^2})/2}\le e^{-b_j^2/8}.
\]
Multiplication of the conditional estimates gives
\[
 \Pr(J_M>V+t)\le e^{-t},\qquad \Pr(V>4J_M+8t)\le e^{-t}.              \tag{4}
\]
This proves the second characterization and permits clipping the sum on each realized path. It is equivalent to \(\mathbb E\min(1,V/B_P)=o(1)\) for some threshold in (1), by multiplying the threshold by \(\log P\) in the forward direction.

Let \(Q\) be the ordinary transfer for one tick in Perron units, \(Z=\mathrm{Tr}\,Q^L\), and \(\chi(h)=\mathrm{Tr}(U_h Q^L)/Z\). For the bit corresponding to \(2^i\) let \(g_+,g_-\) be the two conditional densities of the cuts at any fixed prefix before revealing this bit. They differ by translation through \(2^i\) ticks, up to sign. They are equal-weight mixtures over the common unread bits. Then
\[
 \mathbb E[b_j^2\mid\text{prefix}]
  =\frac12\int\frac{(g_+-g_-)^2}{g_++g_-}
  \le \int(\sqrt{g_+}-\sqrt{g_-})^2\le 2(1-\chi(2^i)).
\]
The last step uses joint convexity of squared Hellinger distance and \(\int\sqrt{f f_h}=\chi(h)\), since \(\sqrt f=Q^{L/2}/\sqrt Z\) pointwise. In particular
\[
           \mathbb E V\le 2\sum_{i=0}^{m-1}(1-\chi(2^i)).            \tag{5}
\]
No power of two need divide the period. The sum concerns dyadic **displacements**, all below \(P^{-a}\) in physical units. An upper bound \(T P^{o(1)}\) on this sum suffices by Markov. Unlike the clipped sum in (4), it need not be necessary.

In particular, in the gapless alternative (18) of the fine window note with \(0<\delta<1\), whenever the tested sector is small the sum in (5) must be at least \(c_\delta T\) on the ordered tails, for every fixed \(a>0\). Indeed (2) with \(t=\log 2\), (3) and (4) imply \(\Pr_f(I>T)\le6[\Pr(V>T/4)+e^{-T/24}]\) eventually. The same assertion holds for any ordering of bits and for the smaller window \(M\le D\exp(-T/100)\) chosen by rounding down to a power of two. Indeed then \(\log(L/M)\le\log(2P)+T/100<T/24\) eventually, within the displayed slack. A fixed local Lipschitz reading with one-tick modulus \(C/D\) has summed squared changes under these shifts at most \(C'P^{-2a}\). Transferring such regularity to the **whole half-ring kernel** is a separate problem.

## 4. A local alternative using a single noisy cut

Identify all \(N=3L^3\) links of \(Y'\) with unit quaternions. Observe
\[
 O_u=uY'+W_u,\quad
 d_u=\mathbb E[Y'\mid X,H,O_u]-\mathbb E[Y'\mid X,O_u],\qquad
 A=\int_0^\infty\|d_u\|^2du
\]
with an independent standard Brownian motion in \(\mathbb R^{4N}\). The integrand is the sum over links of squared differences of posterior means, bounded by four per link. For the same experiment as §2,
\[
 \Pr(J_M>A+t)\le e^{-t},\qquad \Pr(A>4J_M+8t)\le e^{-t}.             \tag{6}
\]
Here both posterior means use the same noisy data. In particular the shift-unknown mean uses the posterior distribution of the shift.

To verify (6), condition on \(X,H\) and write \(p_h\) and \(p\) for the conditional laws of \(Y'\) with and without \(H\) given. With prior \(q\) the observation density relative to Wiener measure up to \(u\) is
\(L_q(u)=\int e^{y\cdot O_u-uN/2}dq(y)\).
This follows directly from the Gaussian increments. Thus the terminal observation is sufficient at each time. Itô's formula gives \(d\log L_q=m_q\cdot dO_u-\|m_q\|^2du/2\), where \(m_q\) is its posterior mean. Under the true conditional observation law, subtracting \(\int m_{p_h}du\) from \(O\) gives a continuous martingale with identity quadratic variation by conditional expectation of the drift. Hence
\[
 \log(L_{p_h}/L_p)(u)=\mathcal N_u+A_u/2,\qquad
 A_u=\int_0^u\|d_v\|^2dv=\langle\mathcal N\rangle_u.
\]
Taking expectations gives \(\mathbb E A_u=2\operatorname{MI}(H;O_u\mid X)\le 2\log M\). At fixed lattice size \(O_u/u\to Y'\) almost surely. The posterior probabilities of the finitely many shifts therefore converge to those given \(X,Y'\) by martingale convergence and independence of the Brownian noise. The log ratio tends to \(J_M\), and \(\mathbb E A=2\operatorname{MI}(H;Y'\mid X)\) by bounded convergence of the posterior entropy. The exponential martingales with parameters \(1,-1/2\), followed by Fatou at infinity, give (6).

## 5. Two unconditional Wilson bounds and the remaining range

Uniformly in the shift prior, the following bounds hold with absolute constants:
\[
 \boxed{\displaystyle
 \mathbb E A_u\le C L^3 u^4\quad(0<u\le c),\qquad
 \mathbb E(A-A_u)\le 48\beta N/u\quad(u>0).}                          \tag{7}
\]
Only independent vertex gauge symmetry on the second slice is needed at the low end. The high end uses the Wilson plaquette action. There is no assumption on the cut-to-cut spectrum.

**Low signal.** At fixed \(u\) scale the observation by \(1/\sqrt u\). Let \(p_y\) denote one four-dimensional Gaussian density with covariance identity and mean \(\sqrt u\,y\), \(|y|=1\), and let \(p_*\) average it over probability Haar on the unit sphere. Set
\[
 K(y,y')=\int p_y p_{y'}/p_* .
\]
It averages to one in either argument over Haar. Since \(p_*\ge e^{-u/2}\varphi\) by Jensen for standard Gaussian density \(\varphi\), we have \(K(y,y)\le e^{3u/2}\). Cauchy–Schwarz on the centered densities gives \(|K(y,y')-1|\le e^{3u/2}-1\le C_1u\) at small \(u\).

At fixed \(X,H\), the second cut is invariant under independent vertex gauges. This follows by applying a gauge on this time slice only, then translating its vertices as required. Its law is a mixture of laws obtained by independently gauging each fixed array \(y\) with product vertex Haar. For one such orbit, the second moment of the observation density relative to \(p_*^{\otimes N}\) is
\[
     \mathbb E_{g,g'}\prod_e K((gy)_e,(g'y)_e)
\]
for two independent gauge arrays. Expand each factor as \(1+(K-1)\). If the selected edge set has a vertex of degree one, averaging the gauge there annihilates the term. Each connected component remaining has at least four edges since the spatial torus of side \(L\ge4\) has no shorter simple cycle. At a fixed root the number of connected sets of \(j\) edges is at most \(6^{2j}\), by tracing a closed tour of the doubled edges. Thus the sum of absolute bounds is at most
\[
 \exp\left(L^3\sum_{j\ge4}(36C_1u)^j\right)\le \exp(C_2 L^3u^4).
\]
The exponential overcounts unordered collections of distinct components. Convexity gives the same second-moment bound for the mixture. Relative entropy to the common reference is at most the log second moment by Jensen, and its expectation bounds the conditional mutual information. This proves the first part of (7).

**High signal.** By the chain rule,
\[
 \tfrac12\mathbb E(A-A_u)=\operatorname{MI}(H;Y'\mid X,O_u).
\]
Upper bound this information by the expected relative entropy of the true posterior given \(X,H,O_u\) to the posterior at the same observation with independent Haar prior. For a fixed conditional density \(p_h(y)\) relative to product Haar, that divergence averaged over the observation is
\[
 \mathbb E\left[\log p_h(Y')-
    \log\int p_h(z)\,d\pi^0_{O_u}(z)\right],
\]
where \(\pi^0\) is the Haar-prior posterior. Jensen bounds it by \(\mathbb E[\log p_h(Y')-\log p_h(\widehat Y)]\) with \(\widehat Y\) sampled from \(\pi^0_{O_u}\). After integrating the noise this last redraw, given the input, is a product of independent left rotations \(R_e\) of the input links. Indeed both Gaussian noise and the Haar prior are invariant under quaternion multiplication, so the relative rotation law is independent of the input, conjugation invariant and inversion symmetric. Its mean is a scalar \(b\in[0,1]\) with
\[
  1-b=1-\mathbb E\|\mathbb E[U\mid uU+W_u]\|^2\le 4/u .
\]
For this identity take one Haar input \(U\). The redraw and the input are iid conditionally on the observation. The inequality uses the estimator \((uU+W_u)/u\) in four real coordinates.

For fixed rotations the bound is the divergence of \(p_h\) from its rotated density \(p_h(R\,\cdot)\). Average over \(X,H\) and use data processing from the full Wilson density, rotating just the corresponding links of the second cut. The unaffected first cut has the same marginal. Haar volume is preserved. Averaging over the rotations multiplies the real trace of any plaquette with \(j\) affected links by \(b^j\), by independence even for the inversely oriented factors. The cost in the log density is at most \(\beta j(1-b)\) per face. There are exactly \(6N\) incidences with the rotated links. Thus the averaged divergence is at most \(24\beta N/u\), proving (7).

For example take \(u_-=(T/L^3)^{1/4}\), \(u_+=(1+\beta)N/T\), and
\[
             A_{\rm mid}=\int_{u_-}^{u_+}\|d_u\|^2du .
\]
These limits are in the stated ranges eventually. Equation (7) charges the discarded parts at most \(C T\) in expectation, hence at most \(T\log P\) with probability tending to one. Together with (6) this proves the third characterization. One can equivalently test \(\mathbb E\min(1,A_{\rm mid}/B_P)=o(1)\) for some threshold in (1). This version tolerates arbitrarily costly exceptional samples.

## 6. Scope of the ultraviolet problem

The regularity of bounded local tests does not give a bound on (5). The upstream file `YM/RG/History.lean` gives `History.partition_eq` for the ordinary cube at the selected coefficient. In `History.Selected`, the period-sharing field concerns the path data. The scalar \(v\) of the representation enters multiplied by the entire site count. The stated identity does not compare a spatially twisted closing to the ordinary one at the same coefficient, nor two distinct rectangles needed by the diagonal-clock argument. I have not derived those comparisons from that source.

In particular the new characterization leaves the prediction sum on the middle interval, or the path of displacement-bit biases, to be bounded. The interval still depends on the fine side. Its two endpoint bounds alone do not control it. No upper bound at the one terminal momentum or proof of a positive Wilson mass follows from this note alone.
