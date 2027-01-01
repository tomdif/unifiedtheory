# Polynomially many damped staple steps still incur a logarithmic gauge cost

28 December 2026 · Analytic argument for review · [Local transport bound](WILSON_LOCAL_TRANSPORT_FLOOR.md) · [Checks](scripts/wilson_rotation_current_checks.py)

## 1. A specific iterated map

From a four-dimensional $SU(2)$ link field $U$ form the six-staple sums $\Sigma_k(U)$ and simultaneously replace every link by
$$
        \mathcal T(U)_k=\frac{6U_k+\Sigma_k(U)}{|6U_k+\Sigma_k(U)|}
$$
using $U_k$ when the numerator vanishes. Write $V=\mathcal T^j(U)$, $j\ge1$, and suppose
$$
         \sqrt\beta j=O(R),\qquad
         j^2\log^2(2+j)\log(2+\beta)/\sqrt\beta\longrightarrow0 .  \tag{1}
$$
Then (2) of the [local transport bound](WILSON_LOCAL_TRANSPORT_FLOOR.md#1-statement) holds with $L=j$, under its growth and boundedness assumptions on the selecting law. For example if $j=\lfloor\beta^p\rfloor$ with $0\le p<1/4$, then
$$
    \Pr_c\left\{(\log\beta)\,\mathcal C_i(V)<
                       \frac{2\pi^2}{1/2+p}-\epsilon\right\}\to0
$$
for every $\epsilon>0$. This concerns direct pointwise gauge cost on the final connection. There is no inference here that successive integrations by parts in the original Wilson law give the successive staple maps.

## 2. Linear estimate in maximum norm

In logarithms near the identity, one step is $\mathcal L x+N(x)$ with
$\mathcal L=I-d^*d/12$ for $d$ the plaquette curl. Indeed subtracting the six linearized staples from six copies of a link adds exactly the six incident oriented curls with the link positive. Normalizing removes only the real radial derivative. All nonlinear maps here are smooth near the identity with a fixed finite stencil, so
$$
   \|N(x)-N(y)\|_\infty
   \le C(\|x\|_\infty+\|y\|_\infty)\|x-y\|_\infty,\qquad N(0)=0.
$$
On the infinite lattice put $\Delta=d^*d+DD^*$ with $D$ the vertex difference. The mixed terms cancel leaving the scalar positive lattice Laplacian on every component, and $dD=0$. With $P=I-\Delta/12$,
$$
        \mathcal L^s=I-\tfrac1{12}\sum_{r=0}^{s-1}P^r d^*d,\qquad
        \|\mathcal L^s\|_{\infty\to\infty}\le C\log(2+s).           \tag{2}
$$
For the identity use $\mathcal L^r d^*d=P^r d^*d$ and telescope. For the bound, $P$ is a lazy walk with probability $1/12$ for each signed coordinate step and $1/3$ for staying. The first difference of its $r$-step kernel in any direction has sum norm $\le C/\sqrt{1+r}$. To see this, split each step as a mixture with probability $1/6$ of a fair choice of staying or moving one positive step in that direction. Conditional on the mixture indicators and all other steps the displacement in question is a translated fair binomial with $M$ trials. Its first difference has sum norm twice the largest atom by unimodality, bounded by $C/\sqrt{1+M}$ by the central binomial bound. Average using Cauchy–Schwarz and $\mathbb E(1+M)^{-1}\le6/(r+1)$ by integrating the probability generating function from zero to one. Split the convolution time into two nearly equal parts for second differences, giving $C/(1+r)$. Every entry of $d^*d$ is a fixed sum of such second differences. This proves (2).

## 3. Nonlinear control in a neighborhood of the output link

The input dependence after $j$ steps lies within maximum midpoint distance $j$. Extend one such neighborhood by identity links on the cover. Values outside play no role at the specified output. For input chords bounded by $A j\delta$ in this neighborhood, with $\delta=\log(2+\beta)/\sqrt\beta$, the initial log norm is at most $h=C_A j\delta$. Put $M=C\log(2+j)\ge1$ from (2). For $r\le j$ the exact recursion in the chart is
$$
       x_r=\mathcal L^r x_0+
                  \sum_{s=0}^{r-1}\mathcal L^{r-1-s}N(x_s).
$$
Inductively $\|x_r\|_\infty\le 2Mh$, since $Mh=o(1)$ and $C j M^2 h=o(1)$ by (1). Indeed the nonlinear term has norm at most $4C j M^3h^2$. The small input at each consecutive step ensures existence of the next log in the same fixed chart. For two inputs the difference recursion then gives
$$
     \max_{r\le j}\|x_r-y_r\|_\infty
        \le M\|x_0-y_0\|_\infty+
                     4C j M^2 h\max_{r\le j}\|x_r-y_r\|_\infty .
$$
Absorb and use bounded derivatives of log and exponential in this chart. Thus $K=C'\log(2+j)$ suffices in the [local theorem](WILSON_LOCAL_TRANSPORT_FLOOR.md#1-statement), and (1) implies its smallness requirement. Exact equivariance follows by induction including the exceptional convention. This finishes the proof.

For the undamped simultaneous map $U_k\mapsto m_k$ the linear multiplier is $I-d^*d/6$. At momentum $(\pi,\pi,\pi,\pi)$ the transverse eigenvalue is $1-16/6=-5/3$. The polynomial iteration argument above does not apply to this map. Any **fixed** number of its steps satisfies the local theorem directly by smoothness at identity.
