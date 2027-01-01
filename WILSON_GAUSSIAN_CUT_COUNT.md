# Gaussian control for the growth of the alternating-cut count

27 December 2026 (New York) · Model calculation · [Cut criterion](WILSON_CUT_MULTIPLICITY.md) · [Invariant version](WILSON_INVARIANT_CUTS.md) · [Interval check](scripts/wilson_gaussian_cut_count.py) · [Record](data/wilson_gaussian_cut_count.json)

## 1. Two regimes in four dimensions

Take a real scalar on a periodic unit lattice of even length $P$ in each direction, with precision $m^2-\Delta$, where $-\Delta$ is the ordinary graph Laplacian. The parameter $m$ here belongs to the Gaussian action. Use $C$ between the lists of even and odd temporal cuts and $R=C^* C$ as in the first link. Set
$$
    N(s)=\#\{\sigma_j(C)>s\},\quad 0<s<1,\qquad B=\log(1/s).
$$
For the invariant count use translations by two slices in time, all spatial translations, time reflection, spatial cubic symmetries and global reversal of the scalar. Their group has order at most $96P^4$.

* At fixed $m>0$ put $u=1/(1+m^2/2)$ and $r=\max\{j\ge0:u^j>s\}$. Then $N(s)=\Theta_{s,m}(P^{4r})$. If $r_e$ is the largest even integer at most $r$, $N_{\mathcal I}(s)=\Theta_{s,m}(1+P^{4(r_e-1)})$.
* With infrared regulator $m=1/P$ both counts have the same leading logarithm:
$$
     \boxed{\quad
          \log N_{\mathcal I}(s)\sim\log N(s)
             \sim 3\big(A B^2/4\big)^{1/3}P^{4/3},
                       \qquad A=\zeta(3)/(4\pi^2) .\quad}           \tag{1}
$$
In particular polynomial growth at any fixed threshold fails also in the invariant space. The mass goes to zero in this example. These are tests of the sensitivity of the criterion and give no estimate on the nonlinear Wilson law.

## 2. Diagonalization

Fourier transform in the three spatial directions and in the $P/2$ positions on one parity. With centered integer labels $n=(n_0,\mathbf n)$ modulo $(P/2,P,P,P)$ the canonical correlations are
$$
         u_n=\frac{|\cos(2\pi n_0/P)|}
                    {1+m^2/2+\sum_{i=1}^3(1-\cos(2\pi n_i/P))}.    \tag{2}
$$
Indeed the two diagonal precision blocks are $2+m^2+2\sum_i(1-\cos(2\pi n_i/P))$, and the off-diagonal block has magnitude $|1+e^{4\pi i n_0/P}|$. Invert the two-by-two precision and divide the covariance by the marginal standard deviations. The mode at an endpoint with zero cosine has zero correlation.

After real orthogonal changes and marginal whitening we have independent standard normal pairs with correlations (2), counting the two real coordinates of a conjugate pair. Conditional expectation of the Hermite generating function $\exp(tX-t^2/2)$ is the same generating function with parameter $u_nt$ at $Y$. Completeness follows, for example, by differentiating the entire Gaussian Laplace transform of a function orthogonal to all polynomials, which must vanish identically. Thus the nonzero singular values are precisely
$$
        \exp(-E),\quad E=\sum_{n:u_n>0}a_n e_n,\quad
          e_n=-\log u_n,\quad a_n\in\mathbb Z_{\ge0}.
$$
The vacuum $a=0$ is included. Equivalently use the complex Fourier basis on each homogeneous Hermite degree, identified by the generating function with the symmetric tensor power of the standardized first degree. Translation characters add. Coordinate reflections and permutations permute the basis, and the sign symmetry acts by parity of total degree.

At fixed positive $m$ only total degree at most $r$ contributes. In each such degree all choices from a sufficiently small fixed neighborhood of the origin in scaled momentum contribute. This gives the first count. Invariance requires even degree and zero sum of labels. In each positive even degree $l\le r$, pick the first $l-1$ labels in a smaller neighborhood so their negative sum stays in the first one. Only a factor at most $l!$ is lost on symmetrizing and a bounded factor on taking orbit sums under the remaining finite point group. Conversely the sum condition determines the last label. This proves the second count.

## 3. The shrinking regulator

Set $m=P^{-1}$. Define $Z(t)=\sum e^{-tE}$ over all occupation vectors. For $t\to\infty$ and $t/P^2\to0$ we have
$$
                \log Z(t)=\sum_{l=1}^\infty\frac1l
                         \sum_n e^{-lt e_n}\sim A P^4/t^2 .          \tag{3}
$$
For centered labels $e_n\ge c(1+|n|^2)/P^2$ by the elementary sine bound and $\log(1+x)\ge x/(1+x)$ for $x\ge0$. Infinite costs are allowed. At bounded $z=n\sqrt t/P$ we have $t e_n=2\pi^2 |z|^2+o(1)$ uniformly. For fixed $l$ the inner sum times $t^2/P^4$ therefore tends to
$$
                 \int_{\mathbb R^4}e^{-2\pi^2 l|z|^2}\,dz
                           =1/(4\pi^2 l^2).
$$
The Gaussian lower bound on the costs dominates the scaled sums by $C/l^2$, using $\sum_{j\in\mathbb Z}e^{-v j^2}\le1+\sqrt{\pi/v}$ and the regulator factor $e^{-clt/P^2}$. This proves (3).

For integer $p\ge1$ we have $Z(2p)=\operatorname{Tr}R^p$. The corresponding invariant trace lies between $Z(2p)/(96P^4)$ and $Z(2p)$. Indeed the kernel is nonnegative and the identity closing occurs in the symmetry average. Equivalently use the Hilbert–Schmidt pairing of the half products and their group translates, factoring with $C$ in the middle if $p$ is odd. Thus for $t=\alpha P^{4/3}$ with fixed $\alpha>0$ the full and invariant logarithms divided by $P^{4/3}$ both tend to $A/\alpha^2$, also at nonintegral $t$ by monotonicity and rounding to even integers.

For the upper count use $N(s)\le e^{tB} Z(t)$ with $\alpha=(2A/B)^{1/3}$. For the lower count tilt the invariant energies by $e^{-tE}/Z_{\mathcal I}(t)$ with $\alpha=(2A/b)^{1/3}$ at $0<b<B$. Under this law the energy tends in probability to $b$. In fact for any $\delta>0$ and small $h>0$ the logarithm of the upper tail probability at $b+\delta$, divided by $P^{4/3}$, has upper limit at most
$$
                 -h(b+\delta)+A/(\alpha-h)^2-A/\alpha^2<0 .
$$
Use $h(b-\delta)+A/(\alpha+h)^2-A/\alpha^2<0$ for the lower tail. Both signs follow by differentiation at zero. With $b+\delta<B$ the number on this interval is at least $(1-o(1))e^{t(b-\delta)} Z_{\mathcal I}(t)$. Let $\delta$ tend to zero, then $b$ tend up to $B$. This proves (1) for the strict threshold. In particular a polynomial bound on the invariant trace at $p$ of order $\log P$ fails here as well, by (3).

## 4. Finite bounds

The [two-precision replay](scripts/wilson_gaussian_cut_count.py) works directly from (2) on $P=8,16,32,64,128,256$. It uses the exact multiplicities under sign and spatial permutations. For $Z(2p)$ the summand in its log is $-\log(1-x)$ at $x=u_n^{2p}$. Below $2^{-87}$ use an absolute bound $2\cdot 2^{-87}$. Columns with all $x<2^{-11}$ permit summing the first eight Taylor terms by temporal power sums with the same error or smaller. Integer upper and lower bounds on the log counts use the following inequalities at $B=\log 2$. With $0<r<p<t$ integers and $B_0=jB/20<B$,
$$
 \begin{split}
   N(1/2)&\le e^{2p B}Z(2p),\\
   N_{\mathcal I}(1/2)&\ge
      e^{2p B_0}\left[
      \frac{Z(2p)}{96 P^4}-e^{-2(p-r)B} Z(2r)
                    -\mathbf1_{\{j>0\}} e^{2(t-p)B_0} Z(2t)
                          \right].
 \end{split}
$$
The second line keeps only $B_0\le E<B$ in the invariant trace. The script uses floating point to nominate witnesses and ball arithmetic to check the inequalities. The [record](data/wilson_gaussian_cut_count.json) gives for example
$$
                   220\le \log N_{\mathcal I}(1/2)
                           \le\log N(1/2)\le752
                       \qquad (P=256,\ m=1/256).
$$
At $m=1$ the full count at $1/2$ is of order $P^4$, while only the vacuum qualifies with the imposed invariances since $(2/3)^2<1/2$.

The recorded clock $p=\log_2 P$ illustrates the traces rather than optimizing the massive test. At fixed positive $m$ one may use any $p\ge c\log P$ with $c>2/\log(1/u)$ to get $\log Z(2p)\to0$ directly by (2). An undersized constant in a logarithmic schedule can leave a large trace even in this massive example.

