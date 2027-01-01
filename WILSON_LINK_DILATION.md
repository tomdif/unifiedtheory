# Spatial-link dilation in the two-slice Wilson integral

25 December 2026 (New York) · Proof for review · [Arb and integer verifier](scripts/wilson_link_dilation.py) · [Record](data/wilson_link_dilation.json) · [Scalar checks](UnifiedTheory/Audit/WilsonLinkDilation.lean)

## 1. A weight that depends on contacts

Fix $b=1.020$ for Wilson $SU(2)$ on the spatial $6^3$ torus with one open time step. [Wave 122](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE122_BLOCK_FEASIBILITY_AND_INFVOL_RP_SREF.md) asks how to control a product of many local conditional contractions. The method here integrates **every selected spatial link in both layers**. It pays for their interaction by a change of plaquette coefficients in the joint partition function. It does not factor that partition function.

Use the [two-slice law and basis](WILSON_ALTERNATING_LINKS.md), $A=H^2/Z_2$, $\lambda=\|A\|$, $u=I_2(b)/I_1(b)$ and $w=u^4$. Allow any subset $I$ of the spatial faces, including the empty set, with extra factors $1+wX_pY_p$ on $I$ as in [the normalization check](WILSON_DRESSED_UNITS.md). $X_p,Y_p$ are full fundamental traces. Denote this probability by $\pi_I$. Let $k_e$ be the nonnegative integer degree (twice the spin) on link $e$, $N=\sum k_e$, $F=\{e:k_e>0\}$. No face of $I$ may use a link of $F$. Define
$$
 c_j(t)=I_{j+1}(t)/I_1(t),\quad d_k=\prod_e c_{k_e}(b),\quad
 M_k=\sup_X\sum_a|\Psi_{k,a}(X)|^2,\qquad
 W_{k,I}=d_k\sum_a\mathbb E_{\pi_I}\Psi_{k,a}(X)\Psi_{k,a}(Y).
$$
The basis is real and Haar orthonormal. One may take an orthonormal subfamily in the specified degree. These contributions are nonnegative by expanding the extra factors and using the positive temporal kernel. To bound a sum with all compatible square products in **$\lambda$ units**, multiply the bound on $W_{k,I}$ by $1.080704/.967086$ once, by the subset identity. At $I=\varnothing$ the answer for $W_{k,I}$ is already in raw units.

Let $n_m$ count spatial faces containing exactly $m$ **distinct** links of $F$ in one spatial torus. Thus $\sum m n_m=4|F|$. For each row below,
$$
 W_{k,I}\le M_k \frac{d_k}{u^N}\,
              W^N f^{n_2} g^{n_3} h^{n_4}
              \prod_{e\in F} p(k_e),\qquad
 p(1)=1,\quad p(2)=1.145,\quad p(j)=1.164^{j-1}\quad(j\ge3).       \tag{1}
$$

| $1000(\ell-1)$ | $W$ | $f$ | $g$ | $h$ |
|---:|---:|---:|---:|---:|
|20|.141005|1.078589|1.326602|1.837074|
|25|.134573|1.099154|1.427435|2.157865|
|30|.129456|1.120248|1.537590|2.544523|
|35|.125264|1.142119|1.658063|3.012916|
|40|.121779|1.164761|1.789986|3.583072|
|45|.118874|1.188033|1.934680|4.280675|
|50|.116456|1.211861|2.093614|5.138828|
|60|.112565|1.263260|2.461270|7.522516|

Different rows may be chosen for different supports. In the [positive walk comparison](WILSON_OCCUPIED_TAIL.md#2-positive-walk-bound) one may thus replace $.19548^N\cdot .683^{N-|D|}$ by
$$
         W^N f^{n_2}g^{n_3}h^{n_4}\cdot .782^{N-|D|},
$$
where $D$ here is the set of visited vertices in the list. Keep the factors counting roots, orientations and words. Indeed in the [vertex proof](WILSON_ALTERNATING_LINKS.md#4-passing-from-the-two-slices-to-walks) the vertex of multiplicity two now pays at most $2(1.024)(1.145)/3<.782$. At multiplicity $m\ge3$ the edge factors are at most $1.05^m 1.164^{m-1}$ after splitting to both ends. For positive incident degrees $k_i\le m$ with $\sum k_i=2m$ there are at least two, hence $\sum(k_i-1)/2\le m-1$. Including $2^m/(m+1)!$ gives at most $.782^{m-1}$ by the initial value and ratio.

For a fundamental walk with $n_2=N$ and no triples or quadruples the row 50 costs less than $.14114$ per traversal before repeat discounts. The row 60 costs $.112565$ in the absence of spatial contacts. The costs can be larger on folded walks. **These are not uniform replacements by $.14114$ or $.112565$ in a sum over all walks.**

## 2. A first application

For a simple fundamental polygon $\gamma$, let $d(e)$ count the faces of type two incident to $e$. A sharper version of (1) is
$$
 u^{|\gamma|}\mathbb E_{\pi_I}[\chi_\gamma(X)\chi_\gamma(Y)]
   \le g^{n_3}h^{n_4}
       \left(\prod_{e\in\gamma} a_{d(e)}+
                      3\prod_{e\in\gamma} b_{d(e)}\right).          \tag{2}
$$
Each row of the record gives $(a_d,b_d)$ in billionths in *simple_e9*. The 864 six-link skew hexagons, called chairs in [Route A](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1F_B_LEFT_OMEGA_STAR.md), have $d(e)=2$ throughout and $n_3=n_4=0$. Each omits a pair of opposite vertices of a unit cube, leaving a hexagon with two edges on each cube face. There are $4\cdot216$ such choices. Row 60 yields
$$
 \frac{B_{\rm skew}}{\lambda}
 \le \frac{1.080704}{.967086}\,864\big(.141353^6+3\cdot.126180^6\big)
 <\boxed{.019392}.                                                \tag{3}
$$
This includes all compatible products with fundamental squares. As in the [magnetic hexagon test](WILSON_MAGNETIC_HEXAGONS.md) charge only one chosen product per new support, leaving further invariant directions in the complement. No estimate from MH1F for the third Schatten moment is needed.

In particular, from the first test there, take $B_{\rm final}(<200)$ and remove such selected skew-hexagon products in that complement. **A raw upper bound $.02562$ for what remains would suffice**. Indeed $(.02562/1.67219)+.019392<.05805/1.67219$. This enters the proof as a bound on the normalized remainder, including the auxiliary flux test, without assuming that $.019392$ bounds a raw trace. These extra columns are neutral. The remaining upper bound is open.


## 3. Decoupling all active links

Write $\tau(U)=\operatorname{Tr}(U)/2$ and identify $SU(2)$ with the unit quaternions. A face pays $\exp(b\tau)$. Keep all temporal links, fix them and the spatial links outside $F$ on both layers. The extra factors are now constant. On every face with only one active variable the exponent is linear in that variable. On a face with two, it is $b\,x\cdot O y$ for an orthogonal matrix $O$ determined by the exterior. This includes every active temporal face. Use an independent standard four-dimensional Gaussian to write
$$
        e^{b x\cdot O y}
          =\int e^{\sqrt b\,\xi\cdot(x+O y)-b}\,d\gamma(\xi).
$$
With three or four active variables split the cyclic product into consecutive pieces $P,Q$ of active lengths $a,2$ respectively, where $a=1,2$. Invert the second product so $P\cdot Q=\tau$. Fixed factors can be included in either product where they occur. First use
$$
 e^{b P\cdot Q}=\int e^{\sqrt b\,\xi\cdot(\sqrt s P+Q/\sqrt s)
                     -b(s+1/s)/2}\,d\gamma(\xi).
$$
For either piece of length two condition on this Gaussian. The coupling is now of two-variable type with coefficient $\sqrt{bs}\,|\xi|$ or $\sqrt{b/s}\,|\xi|$. Apply the two-variable formula with that coefficient, using fresh independent Gaussians. Zero fields use an arbitrary direction.

All active variables now have separate linear fields $H_i$, where $i$ runs over both copies of the support. With $r=|H_i|$, put $Z(r)=2I_1(r)/r$, $Z(0)=1$. Haar integration of a degree $j$ block gives
$$
 Z(r)c_j(r)D_j(\widehat H_i)=Z(\ell r)R_j(r)D_j(\widehat H_i),
 \qquad
 R_j(r)=\frac{\ell I_{j+1}(r)}{I_1(\ell r)} .
$$
This holds for the whole invariant basis by multilinearity in its degree matrices. At $r=0$ take $R_j(0)=0$ for $j>0$. The sum of products of the two resulting features in absolute value is at most $M_k$ by Cauchy–Schwarz. For a simple cycle retain the actual characters for §6.

Represent each new $Z(\ell r)$ by reintroducing a Haar link with exponential field $\ell H_i$. This multiplies **only the final linear fields** by $\ell$. It leaves the decoupling constants at their original values. To upper bound the resulting positive measure, a one-variable face goes to coefficient $B_1=b\ell$ with constant $C_1=0$. A two-variable face goes to $B_2=b\ell^2$ and adds $C_2=b(\ell^2-1)$ to the log weight.

On a face of type $m=3,4$ integrate the two-variable splits first, keeping the first Gaussian fixed. The remaining exponent is
$$
 -b(s+1/s)/2+\sqrt b\,\xi\cdot(\sqrt s\ell^aP+\ell^2 Q/\sqrt s)
      +t|\xi|,\qquad
 t=\sqrt b(\ell^2-1)\left({\bf1}_{a=2}\sqrt s+1/\sqrt s\right).
$$
Use $t|\xi|\le tR/2+t|\xi|^2/(2R)$, with $z=1-t/R>0$. Completing the square gives
$$
 B_m=b\ell^m/z,\qquad
 C_m=\frac b2\left(\frac{s\ell^{2a}+\ell^4/s}{z}-s-1/s\right)
                 +tR/2-2\log z .
$$
For $n=1000(\ell-1)$ take $(s,R)=(2.25+.0012n,2.735+.003n)$ for three and $(1,2.60+.0055n)$ for four, rounding the numerators in thousandths down as in the checker.

For clarity about signed observables, the use of the positive measure above is justified **after** taking absolute values for (1) or applying the square inequality at the start of §6 for (2). In both cases we may condition on the reintroduced links and on all auxiliary variables from three- and four-variable faces. The Gaussians from the original two-variable faces then have covariance identity, independent across faces, with the shifted means prescribed by the reintroduced links. At one active link their contribution to $H_i$ has covariance $(1+d(e))b\,I_4$. All other contributions and all means may be arbitrary for the next estimates. One may do this conditional averaging first and integrate the positive majorant over the other variables afterwards.

## 4. Partition cost

Let $q_1,q_2,q_3,q_4,q_T$ bound the log cost per face after including the constants $C_m$. The last entry refers to a temporal face of type two. The normalizing integral of the enlarged measure, divided by the original tilted one, is at most
$$
 \exp\left(q_T|F|+2\sum_{m=1}^4 n_m q_m\right)
 =\exp\left(\sum_{e\in F}\big[A_0+d(e)\Delta\big]
               +2n_3(q_3-3q_1)+2n_4(q_4-4q_1)\right),            \tag{4}
$$
where $A_0=q_T+8q_1$ and $\Delta=q_2-2q_1$. The coefficients in the record are bounded individually before taking differences. For the differences the program uses full intervals, not differences of upward-rounded endpoints.

To obtain these numbers simultaneously, use the derivative $\partial_{\beta_p}\log Z_{\rm joint}=\mathbb E\tau_p$. Increase the affected spatial couplings together from $b$ to $B_1$, then those of types two to four to $B_2$. Next increase the active temporal coefficients to $B_2$, then spatial types three and four to $B_3$, then type four to $B_4$. In each portion split into 32 equal intervals. Use the bound in §7 with the maxima of the spatial and temporal coefficients on that interval. Add the appropriate constant $C_m$ once. No monotonicity in any **other** coupling is required. The six entries before the last one in each *face_e9* row are $B_m,C_m$, the pressure and two moment bounds at the final subinterval, and the averaged pressure, all in billionths. The seventh entry bounds $q_m$.


## 5. Radial and repeat estimates

For each row take the verifier's envelope
$$
 H(r)=R_1(r)^2 \le P(r)=a+c e^{-d r^2}-k e^{-2d r^2}.
$$
Its parameters are the last four entries of *ENVELOPES* in millionths with $.000120$ added to $a$. Check on $[0,24]$ with step $1/512$. Indeed $R_1=Z'(r)/Z(\ell r)$, $|Z^{(i)}(r)|\le Z(r)\le Z(\ell r)$, so the absolute second derivative of $H$ is at most $4+8\ell+8\ell^2$. Add $2cd+4kd$ for $P$ and use the linear interpolation error $22/(8\cdot512^2)$. Beyond 24, $P\ge a$ and $H\le\exp(-2(\ell-1)r c_1(r))$ by convexity of $\log Z$.

For variance $v$ per coordinate, averaging $e^{-d r^2}$ at a Gaussian of arbitrary mean of squared length $y$ yields
$$
 E_d(y;v)=(1+2dv)^{-2} \exp[-dy/(1+2dv)] .
$$
Thus $H$ averages to at most $D(v)$, the maximum over real $y$ of $a+cE_d(y;v)-kE_{2d}(y;v)$. Writing that function as $a+B e^{-\alpha y}-C e^{-\beta y}$ and $r=\alpha/\beta<1$ gives $D(v)=a+B(1-r)(rB/C)^{r/(1-r)}$.

For $j\ge2$ take $D_j=\sup R_j^2$ without averaging. Here are the bounds used. The modified Bessel equation gives
$$
 R_j''+\left(\frac1r+2\ell\frac{I'_1(\ell r)}{I_1(\ell r)}\right)R_j'
 =\left(\frac{j(j+2)}{r^2}-(\ell^2-1)\right)R_j .
$$
Consequently $rI_1(\ell r)^2 R_j'$ starts at zero, increases up to $r_*=\sqrt{j(j+2)/(\ell^2-1)}$, then decreases strictly. Since $R_j$ is positive and tends to zero by $R_j\le Z(r)/Z(\ell r)$, the maximum occurs at the unique derivative zero, beyond $r_*$. For $j=2$ bracket it on $[1,40]$ by the sign of $I_4(r)/I_3(r)+2/r-\ell c_1(\ell r)$, then bisect 36 times and separate numerator and denominator at the endpoints.

For $j\ge3$ put $\sigma=\operatorname{arcosh}\ell$ and shift the angular integral of $I_{j+1}(r)$ by $i\sigma$ with the Fourier sign chosen to give the decaying factor. Periodicity cancels the two sides, and taking absolute values gives $I_{j+1}(r)\le e^{-(j+1)\sigma} I_0(\ell r)$. Since $I_1/I_0$ is increasing by the circle variance identity, at the maximum
$$
 D_j\le x\,t^j,\qquad
 t=e^{-2\sigma},\qquad
 x=\ell^2 t\left(\frac{I_0(z)}{I_1(z)}\right)^2,\qquad z=\ell\sqrt{15/(\ell^2-1)}.
$$

Condition as in §3. Each independent Gaussian from a two-variable face occurs in just two of the radial factors. Repeated Cauchy–Schwarz in the independent variables, using exponent two on each incident function, bounds the integral of the product by the product of their $L^2$ norms. In detail, integrate one variable and replace each of the two incident functions by its partial $L^2$ norm. The incidence in all other variables can only shrink. At the end each function has its full $L^2$ norm. The two layers thus pay $D((1+i)b)$ per matched fundamental link with $d(e)=i$, or $D_j$ at higher degree.

The verifier checks for $0\le i\le4$, with $D_{1,i}=D((1+i)b)$ and $D_{j,i}=D_j$ for $j>1$,
$$
 u^j e^{A_0+i\Delta}D_{j,i}\le W^j f^{i/2}p(j).
$$
For $j\ge3$ check the upper envelope at three and $ut<W\cdot1.164$. Multiplication, $\sum_e d(e)=2n_2$, and (4) give (1) with $g,h$ rounding up the corresponding exponentials.

## 6. Retaining the angular information for a simple polygon

Before taking absolute values use $2ab\le a^2+b^2$ on the two **real** characters each times all its own radial factors. It suffices by symmetry to bound one layer with $\prod H(|H_i|)$ times the squared character of the directed product of field directions. For each link average its own independent temporal Gaussian first. Its field on that layer has covariance $b I_4$ and a mean of arbitrary direction and length $s$. The other layer has disappeared from the observable. The identity $\chi_1^2=1+\chi_2$ leaves a scalar and a degree-two trace.

Conditionally on the radius, the direction has a spherical exponential law with parameter $rs/b$. Thus the averaged degree-two matrix is a nonnegative scalar times $D_2$ of the mean direction, with scalar obtained by inserting $c_2(rs/b)$. This continues to hold for reversed links with the adjoint matrix. It permits the pointwise envelope $P$ inside both averages. At mean zero use the zero matrix in degree two. For $j=0,2$ let
$$
 G_j(s)=\sum_{(p,v)=(a,0),(c,d),(-k,2d)}
           p E_v(s^2;b)\, L_j\left(\frac{s^2}{2b(1+2vb)}\right),
\quad L_0=1,\quad L_2(z)=1-\frac{2(z-1+e^{-z})}{z^2},\quad L_2(0)=0 .
$$
These are the scalar upper bounds. To see the second formula, weighting by $e^{-v r^2}$ changes the Gaussian mean by the factor $1/(1+2vb)$ and the variance by the same factor. For a four-dimensional unit-variance normal with mean of length $\sqrt{2z}$, let $\theta$ be the angle to this mean. The squared parallel coordinate is a Poisson mixture of central chi-squares of dimensions $1+2J$, $J$ Poisson of mean $z$, as seen by expanding the shifted Gaussian in even powers. The other three coordinates are independent. Thus $\mathbb E[\sin^2\theta\mid J]=3/(4+2J)$ by the beta integral. The normalized adjoint character is $1-\tfrac43\sin^2\theta$. Summing $1-2\mathbb E[1/(2+J)]$ gives $L_2$.

The mean vectors now depend on independent spatial two-variable Gaussians, each occurring in two means. At link $e$ their sum has covariance $d(e)bI_4$. The absolute value of the remaining degree-two trace costs at most three times the product of its scalar bounds. Apply the same repeated Cauchy–Schwarz separately in the two terms. Thus $a_i,b_i$ can be taken to be $u e^{A_0+i\Delta}$ times upper bounds on
$$
 \sup_{\mu\in\mathbb R^4}
 \left(\mathbb E_\xi G_j(|\mu+\sqrt{ib}\,\xi|)^2\right)^{1/2}
 \qquad (j=0,2\ \text{respectively}).
$$
This proves (2).

Here are details of the one-dimensional checks. For $G_2$ use the second envelope $a+.000120+p e^{-d' s^2}-q e^{-2d's^2}$ with $p,q,d'$ from *HARMONICS* in millionths. The first envelope is between zero and one. Convolving it times a normalized adjoint character with the Gaussian gives an absolute second directional derivative at most $2/b$, by integrating the absolute second derivative of the Gaussian density. The second envelope adds at most $2pd'+4qd'$. Use a grid of step $1/128$ on $[0,36]$ with interpolation error $3/(8\cdot128^2)$. Beyond 36 the positive exponential of $G_0$ is at most $.000120$, and the correction to $a+.000120$ in the second envelope is nonnegative. This suffices because $0\le G_2\le G_0$. For either component square its bounding sum, average each exponential by $E_v$ with variance $ib$, and maximize the resulting sum $\sum C_j e^{-h_j x}$ in the scaled squared length $x$ specified by *smooth_square*. Use second derivative bound $\sum|C_j|h_j^2$ and step $1/512$ through 16. Afterwards keep all positive terms at the endpoint.


## 7. Bounding the pressure on one changed face

Let $S,T$ here denote upper bounds on the spatial and temporal coefficients during the interpolation of §4, with all retained coefficients at least $b$. This local use of $T$ is independent of the trace notation in §1. We need an upper bound on $\mathbb E\tau_p$ for a face being raised. It has no extra factor. If temporal, neither of its spatial sides meets an extra factor. Increase its own coupling up to $B=S$ or $B=T$ as appropriate, holding the rest fixed. This gives an upper bound by the variance identity.

Delete that face temporarily. Its four sides are conditionally independent given the other links. Indeed a second Wilson face cannot contain two of them. For a spatial target, any extra factor involving two sides would have to be on the target itself. For a temporal target use the preceding exclusion. Write $R$ for a bound on the mean dot product of two different spatial staples of one spatial link and $r$ for any two different staples at a link. Use nonnegative bounds and take the estimates in §8. Put $\epsilon=.0144$, $L=.000053$, $s_*=\max(S,b+\epsilon)$ and
$$
 A=\left(\sqrt{S^2(3+6R)+T^2+6STr}+3\epsilon\right)^2,\quad
 Y=S^2(4+12R),\quad Z_*=T^2(5+20r).
$$
For the spatial target, $A$ bounds the mean squared field on a side after the replacements in §8. It has three spatial staples and one temporal. For the temporal target use $Y$ on its spatial sides and $Z_*$ on its two temporal sides. All field coefficients before the replacements are deterministic, so expanding the square and using nonnegative upper bounds term by term suffices. Use Minkowski for the field shifts.

For a link with field length $x\le8$, $c_1(x)^4\le .0119x^2$. The program checks by monotonicity and $c_1(x)\le x/4$ at small $x$. Also $c_j(x)/c_1(x)$ is increasing in $x$ for $j\ge1$ by multiplying consecutive Bessel ratios. For integer index $\nu\ge0$, $I_{\nu+1}/I_\nu$ is a mean coordinate on the sphere in $2\nu+2$ dimensions tilted along that coordinate, hence increases by the variance identity. Thus the expected normalized degree-$j$ trace on the deleted face is bounded in absolute value by
$$
 m_j^{\rm sp}=\left[(.0119A)^{1/4}\frac{c_j(3s_*+T)}{c_1(3s_*+T)}+3L\right]^4,\qquad
 m_j^{\rm tm}=.0119\sqrt{YZ_*}
  \left[\frac{c_j(4S)c_j(5T)}{c_1(4S)c_1(5T)}\right]^2.
$$
Indeed take operator norms of the conditional mean matrices and Hölder with four exponents four over the exterior. The term $3L$ allows the three single-link extra factors.

Put $d_j=(j+1)c_j(B)$ locally, $m_j$ equal to the appropriate bound. For $j\ge1$ the coefficient of $\chi_j$ in $(\tau-p)e^{B\tau}/Z(B)$ is $(d_{j-1}+d_{j+1})/2-pd_j$ by the character product rule. The constant is $c_1(B)-p$. Take
$$
 p=\frac{c_1(B)+\sum_{j=1}^{15}(j+1)m_j(d_{j-1}+d_{j+1})/2+
                  4\cdot17^2(B/2)^{15}/16!}
           {1+\sum_{j=1}^{15}(j+1)m_j d_j}.
$$
The checker tests positivity through 15. For $j\ge16$, $d_{j-1}/2\ge p d_j$ by $I_{j+1}(B)/I_j(B)\le B/(2j+2)$, $p\le1$ and $B<1.5$. Drop the negative part and use $m_j\le1$ in the sense of replacing the absolute normalized moment by the trivial bound one. The tail is dominated by the displayed allowance by $c_i(B)\le (B/2)^i/(i+1)!$ and a geometric ratio below $1/2$. Consequently the deleted expectation of $(\tau-p)e^{B\tau}$ is nonpositive. This proves the pressure estimate for the restored face.

## 8. Pair moments at unequal couplings

Here are the modifications to the [tilted pair recursion](WILSON_SQUARE_PRODUCTS.md#b-the-recursion). They allow deleting any interactions together with any corresponding extra factors and allowing a subset of the remaining extra factors at coefficient $b$. A factor $1+wX_pY_p$ changes a unit-bounded expectation by at most $\epsilon$ upon removal, since $4w/\sqrt{1-16w^2}<\epsilon$. In a single layer with its partner fixed the factor becomes $1+\alpha\tau$ with $|\alpha|\le4w\le\epsilon$. Replace it by $\exp(\alpha\tau)$. The log error lies in $[-\epsilon^2/(2(1-\epsilon)),0]$. For $m\le8$ replacements the expectation cost is at most $\sinh(m\epsilon^2/(4(1-\epsilon)))<mL$ by the relative standard deviation bound. This works also for a unit operator-valued function by duality.

For a consecutive pair on a retained face, transport the variables to $x,y$ with conditional density after replacement proportional to
$$
  \exp\big(bA\cdot x+bB\cdot y+\eta\,x\cdot y\big).
$$
Use $J=|\mathbb E x y^{-1}|$ and $s=|A|^2,t=|B|^2,z=A\cdot B$. For $1\le\eta\le1.16$ and $b|A|,b|B|\le6$ we use
$$
  J^2\le .0865+.144(\eta-b)+.006(s+t)+.0074z .                     \tag{5}
$$
To check this, repeat the [integer angular calculation](WILSON_WINDING_MOMENTS.md#2-local-inputs) at $\eta=1,1.04,1.08,1.12,1.16$. At each endpoint use fields measured in units of $\eta$, radius six, temporal cutoff ten and radial cutoff 31. Thus the quadratic coefficients in the test are scaled by $(\eta/b)^2$. The output has 92,950 strictly positive Bernstein coefficients per endpoint, with intercept $.08560+.144(\eta-b)$ before truncation costs. The [same error estimate](scripts/wilson_two_slice_square.py) with the lower bound on the denominator changed to $.25$ gives operator error below $4\cdot10^{-6}$ and square error below $.00001$. For $m=\mathbb E xy^{-1}$, $m''=\mathbb E[(xy^{-1}-m)(x\cdot y-\mathbb E x\cdot y)^2]$ in $\eta$. Hence $|m''|\le2$ and $(|m|^2)''\ge-4$. Linear interpolation costs at most $.0008$. This proves (5).

For a higher common spatial coefficient stop (5) at 1.16. As the coupling subsequently changes, the derivative of $m$ is a covariance vector of $xy^{-1}$ with its real coordinate. Its norm is bounded by any common upper bound on the variance of unit-direction coordinates of $xy^{-1}$. Conditioning on one member of the pair and bounding the **second moment** of such a coordinate gives
$$
 v(x)=(1+3c_2(x))/4,\qquad x=4s_*+T
$$
by the square of the fundamental character and rotation to the field direction. The field has length at most $x$, including the common interaction. Hence the additional cost on $J$ is at most $(s_*-1.16)_+v(x)$. The temporal coefficients used here stay below 1.16.

For reproducibility, let $R,r$ also bound $\mathbb E J^2$ for respectively spatial pairs and all consecutive pairs, taking the actual conditional means including the extra factors. Let $M,N$ bound the second and fourth moments of the conditional single spatial link mean length. Start all four at one. Set $v=S/b$, $t=T/b$, $x=3\epsilon/b$ for the following formulas, and put
$$
\begin{aligned}
 A_s&=v^2(3+6R)+t^2+6vtr,  & A_1&=v^2(4+12R), & A_2&=t^2(5+20r),\\
 H_s&=\max(v,t)^2(13\sqrt{RN}+3\sqrt{RM}+16\epsilon),\\
 H_t&=vt(16\sqrt{rN}+4\sqrt{rM}+40\epsilon).
\end{aligned}
$$
The incidence and independence statements are exactly those in the [signed staple proof](WILSON_WINDING_MOMENTS.md#3-iterating-the-pair-estimate), checked again by *geom(6)*. Two distinct staples are controlled by one consecutive pair on each using opposite ends, with at most one removal across time. For two spatial staples on one layer no removal is needed. For the signed product of two external fields in a spatial pair there are at most 16 terms. Use the complementary pair on the same face, together with two separate spatial singles except for at most three terms where one single suffices. Hölder gives $\sqrt{RN}$ with two singles, $\sqrt{RM}$ with one. Allow one removal per term. For a temporal pair the corresponding counts are 20, four exceptions, two removals per term. In an unequal product it is important to keep the deterministic coefficients **outside each expectation**. This explains the prefactors in $H_s,H_t$. The subsequent field shifts for extra factors are bounded in norm independently of the fields.

With $a(h)=.0865+.144(h-b)$, $y=\min(s_*,1.16)$ and $V(q)=.35+.0175(q-10.321)$, update
$$
\begin{aligned}
 R'&=\left[\sqrt{a(y)+.012(\sqrt{A_s}+x)^2+
              .0074(H_s+2x\sqrt{A_s}+x^2)}
              +(s_*-y)v(4s_*+T)+7L\right]^2,\\
 P'&=\left[\sqrt{a(T)+.006((\sqrt{A_1}+4\epsilon/b)^2+A_2)
               +.0074(H_t+(4\epsilon/b)\sqrt{A_2})}+4L\right]^2,\\
 r'&=\max(R',P')+\epsilon,\\
 D'&=\left[\sqrt{S^2(4+12R')+T^2+8STr'}+4\epsilon\right]^2,\\
 M'&=(\sqrt{V(D')}+4L)^2,\qquad
 N'=\big((.0119D')^{1/4}+4L\big)^4 .
\end{aligned}
$$
In the first line $v(4s_*+T)$ denotes the variance function above. The temporal pair has no common extra factor and has four spatial staples on its spatial link. The spatial pair has at most three single shifts on each side and one common replacement. The last two bounds follow from the single-link inequalities $c_1(x)^2\le V(x^2)$ and $c_1(x)^4\le .0119x^2$ checked through field length eight. Use 14 finite updates. No fixed point assertion is involved.

## 9. Replay and remaining task

~~~sh
python3 -B scripts/wilson_link_dilation.py
~~~

The integer, geometry and interval checks agree at 160 and 256 bits. The Lean file treats scalar identities and implications separately from the integral and numerical arguments. For a full lattice proof at this coefficient the tilted polygon bounds must still be summed, including the multiplicities of the unestimated invariant directions and clusters of several polygons. Even that lattice statement would require further work on the refining family for a continuum mass gap.

