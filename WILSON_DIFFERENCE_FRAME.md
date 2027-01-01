# A summable family of differences on the original four-cube

27 December 2026 (New York) · Proof for review · [Field argument](WILSON_LOCAL_TO_SELECTED.md) · [Rotations](WILSON_ROTATION_DENSITY.md) · [Application to coarse dynamics](WILSON_SPARSE_DYNAMICS.md)

## 1. A finite estimate with no mixing hypothesis

Consider the ordinary $SU(2)$ Wilson torus of side $PD$ in ticks with $P,D$ positive integers. Write $\tau_j$ for a translation by $D$ ticks in coordinate $j$, so integer translations in physical units form $\Gamma=(\mathbb Z/P)^4$. Use every direction as a possible time direction. Set
$$
               B=\prod_{j=0}^3(1-\tau_j)^3 .
$$
If $F$ is a complex reading with $|F|\le1$ supported inside a fixed box of physical side $R$, the following estimate holds with a constant independent of the coefficient, $P,D$ and the number of links measured:
$$
     \boxed{\quad
      \sum_{x\in\Gamma}|\mathbb E[\overline{BF}\,\tau_x BF]|
                         \le C_R .\quad}                           \tag{1}
$$
We use bounded local gauge-invariant readings, including gauge averages using the site groups incident on their support. The expectation is in the **ordinary** periodic fine law. It is not an OS pairing.

Here are details. Take an integer $w\ge R+3$ allowing padding by free ticks. For $x$ let $d$ be the maximum absolute centered coordinate, and choose a direction attaining it. By conjugation if needed take the displacement in this direction to be $+d$. Perform the other three differences first. They give readings of norm at most $2^9$ still of width at most $w$ in the chosen direction. A transverse translation of one of these readings does not change the bound.

For $d>w+4$ write the correlation before the last two differences as a sum of terms $a_l X_l^k$ when the second placement is at $d+k$, $X_l>0$. At $k=\pm h$ with $h=d-w-1$,
$$
                          \sum_l |a_l| X_l^k\le 2^{18}.             \tag{2}
$$
In fact use the two transfer insertions padded to equal length $wD$, with free powers of lengths $(d+k-w)D$ and $(P-d-k-w)D$. Both are positive lengths, even at the indicated endpoints. In the eigenbasis the weights are powers of two eigenvalues, with ratio $X_l$ per physical step. Zero eigenvalues on either free arc contribute nothing. Apply Cauchy–Schwarz to the two matrix entries, using those positive weights on each side. The two sums of squares are reflected traces bounded by $2^{18}$ after division by the original partition function. This also follows by taking absolute values in the position integrals, since the modulus of either insertion kernel is at most $2^9$ times the unmarked positive kernel on its interval. The argument works for slabs with a fixed width in ticks after rounding, and for a transfer with a kernel by restricting the free powers to their positive spectrum.

The last differences give the multiplier $(1-X_l)^3(1-X_l^{-1})^3$. Divide its absolute value by $\max(X_l^h,X_l^{-h})$. With $u=\min(X_l,1/X_l)$ the quotient is
$$
             u^{h-3}(1-u)^6\le (6/(h+3))^6 .
$$
Use (2) separately on the two halves of the sum. This proves a bound $2^{19}(6/(d-w+2))^6$. For $d\le w+4$ use $2^{24}$. There are at most $(2d+1)^4-(2d-1)^4=64d^3+16d$ translations at radius $d>0$, so the sum is bounded as claimed. One can take $C_R=O((1+R)^4)$ using the trivial bound through $2w+8$.

## 2. Orthogonal exceptions

Let $J$ be any contraction from fine $L^2$ into another Hilbert space. An example is conditional averaging given the output of a stochastic blocking. For an orthogonal projection $Q$ of finite rank $k$,
$$
       \frac1{P^4}\sum_{x\in\Gamma}\|QJ\tau_x BF\|^2
                         \le C_R\frac{k}{P^4}.                     \tag{3}
$$
Indeed the Gram matrix on the fine space has absolute row sums at most $C_R$ by (1), and the synthesis map from $\ell^2(\Gamma)$ has squared norm at most $C_R$. Apply the adjoint of the composed map to an orthonormal basis of the range of $Q$ and sum. It is immaterial whether the blocking or the projection commutes with translations.

If $J$ intertwines the translations, one may instead let $Q$ project onto any subspace of the sum of $k$ **characters** of $\Gamma$, with arbitrary multiplicities. For the full character projection on the fine side,
$$
       \|\Pi_\chi BF\|^2
          = P^{-4}\sum_x\overline{\chi(x)}
                           \langle BF,\tau_x BF\rangle
          \le C_R/P^4 .
$$
Use the intertwining and contraction, and sum before projecting to the subspace. The same statements for $\Theta BF$, with $\Theta$ time reflection and complex conjugation, follow by reversing the time difference, which only gives a sign and a translation. The two error rules can be combined by taking a sum of full character spaces and a subspace of rank $k'$ in their orthogonal complement.


## 3. These differences still test the whole positive edge

Assume the unselected continuum word domain, rotation and smoothness hypotheses of [the rotation identity (3)](WILSON_ROTATION_DENSITY.md#2-the-infinitesimal-identity-on-the-word-domain), as well as the primary, copy, sampling and selected-field hypotheses of [the local argument](WILSON_LOCAL_TO_SELECTED.md#1-statement). Use the same ordered subsequences. The following test suffices for a selected gap of at least $m>0$. For each bounded local fine family $F$ in positive time with support staying in a fixed physical box, require
$$
  \limsup_P\limsup_D
          |\mathbb E[(\Theta BF)\,\tau_0^n BF]|
             \le C_F (1+n)^{q_F}e^{-mn}                             \tag{4}
$$
for all sufficiently large integer $n$. Constants are independent of the cutoffs and can depend on the family. Here $\tau_0$ denotes the positive **unit time** shift. The reflected reading includes its conjugation and there is no subtraction on the left. All the differences have mean zero. One may test gauge-invariant families since time-separated gauge averages can be made independently. Only the positive thresholds of the selected theory are in question.

To prove this, use the positive diagonal spectral measures at delay zero of the [unmodified fine transfer](WILSON_THERMAL_HOLE.md#1-which-entries-of-the-spectrum-to-test). As in [the difference argument](WILSON_LOCAL_TO_SELECTED.md#2-a-difference-test-that-tolerates-stationary-weight), each ordered limit of their moments for $BF$ is represented on $0\le X\le1$ with $X=\exp(-\Delta E)$. Positivity, boundedness of all fixed moments, and control of the next moment justify this even though $\Delta E$ is signed before the limits. By (4) the support is in $[0,e^{-m}]$, with no mass at one. Consequently for **two** families $F,G$ one has for fixed $n\ge1$
$$
 \limsup_{\rm ordered}
    |\mathbb E[(\Theta BF)\,\tau_0^n BG]|
 \le e^{-mn}
       \sqrt{\limsup_{\rm ordered}\mathbb E[(\Theta BF)BF]\,
             \limsup_{\rm ordered}\mathbb E[(\Theta BG)BG]}.         \tag{5}
$$
This follows by taking a common moment extraction and using Cauchy–Schwarz, also along any sequence approaching the left side. In particular the constants $C_F,q_F$ in (4) do not enter (5).

Let $A$ be any strict unselected primary word in positive time. Use [the two generically displaced lists in the M20 passage](WILSON_LOCAL_TO_SELECTED.md#3-recovering-the-unbounded-primaries) and make all the finitely many translates specified by $B$. At each sufficiently fine **fixed** intermediate grid the two lists can be rounded to avoid the fixed integer coordinate differences that would create any ties between translated copies tested across the two sides. In each coordinate one avoids a fixed finite set of grid values at each rounding step. Integer time translations in the reflected pair separate the sides further. Only one copy of each list occurs in each expanded term. Use the bounded sampled products on that grid. The norms at zero are bounded independently of grid refinement, by the original diagonal bounds and the finite sum of absolute coefficients, since all the positive-side times stay away from the plane. Generic convergence is needed on the cross terms of (5) only. Thus the same M20 argument proves
$$
       \langle B_{\rm OS} A,e^{-nH} B_{\rm OS} A\rangle\le K_A e^{-mn},
       \qquad
       B_{\rm OS}=(1-e^{-H})^3\prod_{j=1}^3(1-e^{iP_j})^3,
                                                                        \tag{6}
$$
with $K_A$ independent of $n$. Here $P_j$ is the momentum operator and $H$ is the unselected nonnegative energy. The integer-time conclusion suffices by positivity.

At $E>0$ the multiplier in (6) can vanish only on the countable union of the planes $p_j=2\pi l$. Each such plane is null for the positive-energy part of the joint spectral measure $\nu_A$. Indeed for **any** real $b$ put
$F(E,p)=\epsilon f((p_j-b)/\epsilon)$
in the rotation identity, for a smooth compactly supported $f$ with $f'(0)=1$. Its right side tends to zero by the sup norm. The left side tends to $\int_{p_j=b} E\,d\nu_A$ by the first moment and dominated convergence. This proves the null assertion without an assumption on how the edge is populated in momentum. Hence (6) excludes $0<E<m$ on each word itself. Apply [the unselected-to-selected passage](WILSON_SELECTED_HOLE.md) on every interior open subinterval. This proves the claim. There is no requirement of a unique stationary state before selection.

