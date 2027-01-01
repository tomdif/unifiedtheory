# Quadratic bounds at every momentum and every depth for the 27-path map

22 December 2026 · [Gemini Route D, Wave 13, §2.2](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE13_MULTISCALE_INDUCTION_I1_I2.md) · [Path definition](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave12_parametrix_rg.py) · [Integer replay](scripts/wilson_sym27_stiffness.py) · [Record](data/wilson_sym27_stiffness.json) · [Nonlinear application](WILSON_SYM27_ACTION.md)

## 1. Statements and correction

At zero background in four dimensions take one color of the linearized gauge field. The other colors are copies. The Wilson Hessian on transverse modes is $Q_0(k)=4S(k)I$ where $S(k)=\sum_i\sin^2(k_i/2)$. At each doubling minimize the preceding quadratic action subject to the **linearization** of Gemini's sym27 link constraint. Equivalently push forward the free Gaussian covariance modulo gradients. Write $Q_j$ for the resulting quadratic kernel in coarse lattice units, and $A_j=4S Q_j^{-1}$ on the transverse space. Exclude $k=0$ throughout. Then for **all** coarse momenta, including between finite grids,
$$
 \begin{aligned}
 \max(1/16,1-S)I &\preceq A_1\preceq(1-2S/9)I,\\
 (1/65537)I &\preceq A_{j+1}\preceq A_j\preceq I
                      &&(j\ge0),\\
 0&\preceq A_j-A_\infty\preceq (4/3)4^{-j} S I .
 \end{aligned}                                                         \tag{1}
$$
Thus $Q_0\preceq Q_1\preceq16 Q_0$, as conjectured from the grid. The 16 is attained at $(0,\pi,\pi,\pi)$ on polarization one. At all depths $Q_0\preceq Q_j\preceq65537 Q_0$. The last constant is conservative. In the covariance norm weighted by $S$ the exact linear map has contraction factor $1/4$ on differences. Section 5 gives a finite sum-of-squares inequality on arbitrary face fields, used for actual nonlinear links in the companion note.

**The fourth-order recurrence needs a correction.** In the axis convention of Route D, $Q_j(q,0,0,0)_\perp=q^2+g_j q^4+O_j(q^6)$,
$$
        g_0=-1/12,\qquad g_{j+1}=g_j/4+1/8,\qquad
        g_j=1/6-4^{-j-1}.                                               \tag{2}
$$
The first step is indeed $5/48$. That value includes a quarter of the incoming Wilson coefficient $-1/12$. Using the first output as the affine increment would count this term again. The limiting coefficient in this normalization is $1/6$. These results are classical. In particular the leading action still vanishes quadratically at zero momentum.

## 2. The symbol and covariance recursion

The coarse link in direction $i$ starts at a site doubled in every coordinate. Choose offsets in the three other directions independently with probabilities $(1/4,1/2,1/4)$ on $(-1,0,1)$. Follow the nonzero steps in uniformly random order, take two positive $i$ steps and undo the transverse path in reverse order. Average these products and divide by the length of the average. The derivative at identity takes the weighted average of the signed sums of fine link fields.

Use phases based at edge midpoints and face centers. At fixed $k$ sum over the 16 aliases $p=k/2+\pi\epsilon$ where $\epsilon_i=0,1$. Put
$$
 x_i=\sin(p_i/2),\quad c_i=\cos(p_i/2),\quad
 t_i=x_i^2,\quad T=\sum_i t_i,\quad r_i=\sin(k_i/2),\quad
 S=|r|^2,\quad \sigma_i=(-1)^{\epsilon_i}.
$$
Thus $r_i=2\sigma_i c_i x_i$. Define
$$
 M_{ii}=\prod_{j\ne i}(1-t_j),\quad
 M_{ij}=x_i x_j\int_0^1\prod_{\ell\ne i,j}(1-s t_\ell)\,ds
   \quad(i\ne j),\qquad G=\operatorname{diag}(\sigma_i c_i) M.
$$
The fine plane wave of amplitude $a$ contributes $2G a$ before Fourier normalization. The two straight steps give the diagonal. For the initial transverse step in direction $j$, averaging its two signs and occurrence gives $i_{\rm im} x_j/2$ in the midpoint frame, with $i_{\rm im}^2=-1$. Assign independent uniform priorities and condition on its priority $s$. Each other transverse offset preceding it contributes the mean phase $1-s t_\ell$ after averaging order and offset. The return path supplies the factor $1-e^{2 i_{\rm im} p_i}$. Centering the coarse link gives precisely the stated off-diagonal. Also $Mx=x$ by differentiating $\prod_{j\ne i}(1-s t_j)$ in $s$. Thus $Gx=r/2$, so $G^*$ maps $r^\perp$ into $x^\perp$.

With unitary Fourier conventions the volume factor on amplitudes is $1/4$. The covariance recursion on transverse test vectors is therefore
$$
  A_{j+1}=\mathcal B A_j,\qquad
  (\mathcal B A)(k)=\left.\sum_\epsilon
             \frac{S}{4T}G A(p)G^*\right|_{r^\perp},\qquad A_0=I .         \tag{3}
$$
The restriction denotes compression. This map preserves positive semidefinite order. The use of alias representatives outside the principal interval only changes midpoint phase conventions. Working on the quotient gives the constrained minimum by the usual Schur complement, since a coarse gradient can always be added by lifting a vertex function from the coarse sites. Positivity below also proves surjectivity on the transverse space.

## 3. Exact reduction to integer polynomials

Details here specify the arithmetic independently of a momentum grid. At one alias put $z_i=\cos p_i$, $u_i=1-z_i$, $w_i=1+z_i$, $v_i=u_i w_i=r_i^2$, $l=\sum_i u_i=2T$. Let
$$
 \begin{aligned}
 H_i&=\prod_{j\ne i} w_j,\qquad
 B_{ij}=12-3(u_k+u_l)+u_k u_l \quad(\{k,l\}=\{1,2,3,4\}\setminus\{i,j\}),\\
 B_{ii}&=0,\qquad Z_{ij}=\sum_h u_h B_{hi}B_{hj},\\
 D_i&=9w_i H_i^2+v_i Z_{ii},\qquad
 W_{ij}=3(H_i+H_j) B_{ij}+Z_{ij}\quad(i\ne j).
 \end{aligned}
$$
Direct multiplication gives $1152\,GG^*$ with diagonal $D_i$ and off-diagonal $r_i r_j W_{ij}$. Write $y_i=z_i^2$ so $v_i=1-y_i$. Let $\mathcal E$ delete monomials with any odd exponent in $z$ and replace each $z_i^{2a}$ by $y_i^a$. Summing a polynomial over aliases is $16\mathcal E$. For the rational sum put $L=\prod_\epsilon l_\epsilon$, $L_-=L/l$ as a polynomial product omitting the representative factor. The positive common denominator is $D=2304\,\mathcal E L$. It vanishes only when all $y_i=1$.

**Scalar bounds after transverse compression.** For four distinct indices $i,j,k,l$ put
$$
        F_{i;jk}=D_i+v_i(W_{jk}-W_{ij}-W_{ik}) .
$$
Bounds common to all $16S\mathcal E(F_{i;jk}L_-)/D$ give the same bounds on the eigenvalues of $A_1$. Here is the algebra. First aggregate the diagonal and off-diagonal coefficients by the indicated common linear averaging. For a transverse real test $a$ put $h_i=r_i a_i$, so $\sum h_i=0$. Write $w=\sum_{i<j} W_{ij}$ and $2b_i=\sum_{j\ne i}W_{ij}-w/3$ for the aggregated coefficients. In the off-diagonal matrix subtract $b_i+b_j$ from each off-diagonal entry and deduct $2b_i v_i$ from the original diagonal. This preserves the form on $a$. The residual matrix acting on $h$ has zero diagonal and zero row sums, and opposite edges have equal entries. The three sign vectors with two pluses and two minuses diagonalize it on the zero-sum subspace. The eigenvalues are $W_{ij}+W_{kl}-w/3$ indexed by the three pairings. Adding each of these to $-2b_i$ gives the three differences $W_{kl}-W_{ik}-W_{il}$ for fixed $i$. The Rayleigh bound now gives the assertion. Complex tests follow by real and imaginary parts.

By permutation symmetry use $F=F_{1;23}$ and $N=16S\mathcal E(F L_-)$. The replay proves on $[0,1]^4$
$$
 16N-D\ge0,\qquad (9-2S)D-9N\ge0,\qquad N-(1-S)D\ge0 .
$$
These are the first line of (1). For input $A(p)=T I=S(p)I$ the denominator in (3) cancels. The same scalar argument uses $16\mathcal E F/4608\le1/4$, also checked by the replay. Hence
$$
                        \mathcal B(SI)\preceq SI/4.                     \tag{4}
$$
Together with $0\preceq I-A_1\preceq SI$ this gives $0\preceq A_j-A_{j+1}\preceq 4^{-j} S I$. Summing proves convergence and the last line of (1). The factor in (4) is attained in the limit at the origin by the unaliased branch.

**Certificate convention.** In each coordinate the degree-$d$ basis is $y^i(1-y)^{d-i}$ without the binomial factor. Expand $y^m$ by multiplying it by $(y+(1-y))^{d-m}$. The coefficient at $i\ge m$ is $\binom{d-m}{i-m}$. Nonnegative coefficients suffice, including at endpoints. The four scalar tests use degrees $10,11,11,2$ per coordinate, respectively.

## 4. A positive lower bound at arbitrary depth

For $v_i=\sin^2(k_i/2)$ define
$$
 f(v)=\frac{1+65536\prod_i (1-99v_i/100)(1-2v_i/5)}{65537}.
$$
Then $1/65537\le f\le1$. The matrix calculation in the replay proves
$$
                         \mathcal B(fI)\succeq fI .                     \tag{5}
$$
Induction with (3) gives the lower bound in (1).

Here are the exact certificate matrices. Multiply $\mathcal B(fI)-fI$ by the positive scalar $65537\cdot2000^4 D$. In the alias numerator use
$$
  W_f=(2000)^4+65536\prod_i(200-99u_i)(10-2u_i),
$$
since the input arguments are $u_i/2$. The resulting matrix before compression has diagonal $16S\mathcal E(D_i L_- W_f)-65537\cdot2000^4 D f(v)$ and off-diagonal $r_i r_j\,16S\mathcal E(W_{ij} L_-W_f)$. Multiply on both sides by $\operatorname{diag}(r)$ to get the polynomial matrix $H$. Then check
$$
                  (S I-v{\bf1}^T) H (S I-{\bf1}v^T)\succeq0 .
$$
When no $r_i$ vanishes this tests precisely the transverse subspace by the substitution $a_i=r_i(S z_i-v^T z)$. Continuity gives all other nonzero momenta. In degree 12 per variable there are 28,561 coefficient matrices in 1,820 permutation classes. Each has zero row sums. All seven nonempty principal minors of its leading three-by-three block are nonnegative. Subtracting the fourth component times the vector of ones from a test vector proves the full matrix assertion.

**Axis recurrence.** At $k=(q,0,0,0)$ the low alias on either transverse polarization has $G=\cos^2(q/4)$ there. Every nonzero alias has $G=O(q)$, since it vanishes at $q=0$ by the product formula. The latter aliases therefore add only $O(q^2)$ to the ordinary covariance, using (1). The ordinary covariance from the low alias is $\cos^4(q/4)/(4Q_j(q/2)_\perp)$. Inverting changes the precision by only $O(q^6)$ from the other aliases. Expanding gives (2). At finite depth smoothness away from zero follows by the finite sum and compression. For the limiting coefficient the error bound in (1) controls the quadratic covariance correction uniformly after division by $S$, so the limits commute.

## 5. A local inequality on arbitrary fine face fields

Let $P(p)$ be the unnormalized $4\times4$ link symbol in start-point coordinates, before subsampling. Its entries are finite Laurent polynomials by the path construction. Define a finite-stencil map $R$ on two-forms by the two-by-two minors $\wedge^2 P(p)$ followed by subsampling. Then
$$
                      d_c P a=R\,d_f a .                               \tag{6}
$$
Indeed $P(p)$ carries the fine gradient symbol to the coarse one. Taking its exterior product with $P(p)a$ proves (6) using the forward differences at the initial vertex. In midpoint and face-center frames the normalized alias map on faces is $\wedge^2 G$ because the Fourier factor $1/4$ cancels the square of two. Consequently $RR^*$ on a coarse fiber is $\sum_\epsilon \wedge^2(G G^*)$. For every coarse face array $g$ the following difference is a **finite sum of squared finite-range linear combinations**, with real coefficients in start-point coordinates,
$$
             \|g\|_2^2-\|R^*g\|_2^2-\frac1{20}\sum_i\|\nabla_i g\|_2^2.    \tag{7}
$$
Here $\nabla_i$ is the coarse forward difference, with total squared multiplier $4S$. No closure constraint on the fine or coarse faces is required.

To see this, multiply $RR^*$ by $m=1152^2$ and use row $ij$ by permutation symmetry. Its diagonal is
$X=16\mathcal E(D_iD_j-v_iv_j W_{ij}^2)$.
The off-diagonal with $ik$ is, up to orientation, $r_j r_k B$ where
$B=16\mathcal E(D_i W_{jk}-v_i W_{ij} W_{ik})$.
The disjoint entry $kl$ is $r_i r_j r_k r_l C$ where
$C=16\mathcal E(W_{ik}W_{jl}-W_{il}W_{jk})$.
Write $[B]$ for the polynomial obtained by taking absolute values of its coefficients in the basis of §3 at its own coordinate degrees, and likewise for $C$. Sum $(v_j+v_k)[B]$ over the four neighbors sharing an index and add $(v_i v_j+v_k v_l)[C]$ to get $Y$. The replay checks the 81 degree-two coefficients of
$$
                        10(m-X)-2mS-5Y\ \ge 0 .                        \tag{8}
$$
Each basis monomial is the squared modulus of a finite filter because $y_i=|(1+e^{ik_i})/2|^2$ and $v_i=|(1-e^{ik_i})/2|^2$. For a shared-index term the center phases turn $r_j r_k$ into a product of two half differences with opposite phases in start-point coordinates. Split each signed cross term by completing a square, charging $(v_j+v_k)/2$ times its absolute coefficient to each diagonal. This uses the average of the two assignments of the differences to the two factors, conjugating and reversing shifts as needed. For disjoint indices the same split uses the two products of half differences on the two index pairs. In either case the product of the two factors has the required phase since a reversed difference differs from a forward one only by sign and a unit shift. These squares and the residual diagonal terms of (8) give (7). All shifts have bounded lengths independent of volume.

Run `python3 -B scripts/wilson_sym27_stiffness.py` and compare with the record. The replay uses exact integers for the inequalities and fractions for the axis sequence. The reduction from the Wilson map and the subsequent nonlinear application are analytic arguments.

A separate [numerical cross-check](scripts/wilson_sym27_crosscheck.py) compares the formula with the Route D implementation at 115 momenta. It checks conventions and does not enter the exact inequalities.
