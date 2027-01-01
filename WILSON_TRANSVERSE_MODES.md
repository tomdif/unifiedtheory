# Transverse modes, gauge selection and the finite mirror response

25 December 2026 AST · [Route F Wave 52, §§4–5](mass_gap_swarm_20261221/route_f_formal_comp/WAVE52_MECHANISM_CASCADE_AND_M3P5_LAB.md) · [Mirror identity](WILSON_MIRROR_LOOPS.md) · [Independent measurements](scripts/wilson_transverse_modes.py) · [C readings](scripts/wilson_transverse_modes.c) · [Record](data/wilson_transverse_modes.json) · [Orientation-sector update](WILSON_ORIENTATION_MOVE.md)

## 1. Which plaquette sees a photon?

In a periodic three-dimensional spatial cut write $d_j(k)=e^{i k_j}-1$. Linearizing a rotation-valued plaquette with charge $q$ about the trivial connection gives
$$
       \widehat{\sin(q\theta_{ij})}(k)
                =q(d_i(k)\widehat A_j(k)-d_j(k)\widehat A_i(k))
                                      +O(A^3).
$$
For $k=(2\pi/L,0,0)$ the $yz$ expression proposed in Wave 52 §4.4 is **zero at first order**. The two readings are $xy$ and $xz$. In the free field the Gaussian coefficient of the $yz$ single mode vanishes exactly. Also the $yz$ sine at this momentum is odd under both coordinate reflections $y\mapsto-y$ and $z\mapsto-z$ (the plaquette base shift in either of those axes has phase one). The two transverse vector components have the two different reflection parities $(-,+)$ and $(+,-)$. This selection rule is independent of the Gaussian approximation for states carrying those quantum numbers.

For the free nearest-neighbor Gaussian action the nonzero mode has $E=2\operatorname{arsinh}(\sin(\pi/L))$ from $2(\cosh E-1)=4\sin^2(\pi/L)$. The normalized periodic lag-one response is $(e^{-E}+e^{-(T-1)E})/(1+e^{-TE})$. This is a reference calculation, with no claim that it equals the dispersion of an interacting compact model. At $L=4,6$ on $T=12$ this gives about $0.268,0.382$.

An even, zero-momentum sum of cosines has no linear term and no matrix element from the invariant vacuum to a state odd under angle reversal. In a free Gaussian expansion it can include opposite momenta. An exact identification of the lowest energy in an interacting even channel needs more than that selection rule.

## 2. Four different gauge conventions

* For $U(1)$ both the ordinary action and the two-harmonic action have gauge-invariant plaquette sines. Use both $q=1,2$. A winding of charge two transforms by $e^{2i\varphi}$ under multiplication on a cross-section by the phase $e^{i\varphi}$. Its real part is a combination of the two nonzero electric charges. It does not test just the neutral sector.
* For $O(2)$ write $\rho_q$ for the two-dimensional representation with rotations by $q\theta$ and a fixed reflection on the generator of the other component. The antisymmetric component $s_q(P)=((\rho_q(P))_{21}-(\rho_q(P))_{12})/2$ vanishes on reflections. Conjugation by a gauge transformation at the base multiplies it by that transformation's determinant. Thus the single-site sine cannot be used as a physical scalar. Even its two-time product at different bases, without transport, has expectation zero by a gauge change at one base. The actual adjoint representation is $\det$. The [Wave 52 implementation](mass_gap_swarm_20261221/route_f_formal_comp/_wave52_cascade_mirror_kernel.c) uses $\Re(P^2)$ in the non-$SU(2)$ cases. On $O(2)$ it is $\cos(2\theta)$ on rotations and $+1$ on reflections. This equals the normalized charge-two character **plus** the indicator of a reflection. The center of $O(2)$ is $\{\pm I\}$.
* For $SU(2)$ complex conjugation of fundamental matrices is inner, by the fixed unit antisymmetric matrix. All traced group words are real. A gauge-invariant single sine with the Abelian interpretation is unavailable. The three imaginary quaternion components transform by the adjoint rotation at the base.

For a common even control, fix a spatial root and a tree on each time slice. Let $H_x$ be the path from the root to site $x$ in the product convention, so that $H_x P_x H_x^{-1}$ is based at the root. For $SU(2)$ use $v_x=\Im(H_x P_x^q H_x^{-1})$ as a real three-vector. For $O(2)$ use $v_x=\det(H_x)s_q(P_x)$. For the Abelian models use the scalar sine. With $V=L^3$ use the real scalar
$$
             B_{ij,a}^{(q)}
                  =V^{-1}\left|\sum_x e^{2\pi i x_a/L}v_x\right|^2 .
$$
The common transformation at the root preserves the norm. Its two-time connected covariance is a physical even measurement. In $SU(2)$ and $O(2)$ the answer can depend on the tree. The tree convention here goes in $x,y,z$ order starting at zero. The transverse average uses the six pairs with $a\in\{i,j\}$, while the longitudinal control uses the three with $a\notin\{i,j\}$. The tree and squared readings are defined on one time cut. They are not claims of a one-particle projection or a pure lattice-spin assignment.

## 3. The actual ratio on the twelve-tick box

The Wave 52 kernel implements the two orientations of [the mirror reading](WILSON_MIRROR_LOOPS.md#1-the-two-measurements) with one internal tick on either side. For both $n=1,2$ it uses the same twelve-tick box, leaving ten ticks outside the two fixed words. The nonnegative pair factor in the spectral sum, apart from the common factor $1/2$, is
$$
     F_n(x,y)=x^n y^{10-n}+y^n x^{10-n}
                  -x^{2n}y^{10-2n}-y^{2n}x^{10-2n}
$$
for normalized eigenvalues $x,y$. With $x\ge y$ and $r=y/x$ this equals
$x^{10}r^n(1-r^n)(1-r^{10-3n})$. Zero pairs contribute neither. The exact ratio $D_2/D_1$, when defined, is a convex average of
$$
                   R(r)=\frac{r(1+r)(1-r^4)}{1-r^7}
                       =\frac{r(1+r)(1+r+r^2+r^3)}{\sum_{j=0}^6 r^j}
$$
with the nonnegative $D_1$ weights. In particular $0\le D_2/D_1\le8/7$. The derivative numerator after using the second form is
$$
    (1-r^2)(1+4r+8r^2+14r^3+16r^4+14r^5+8r^6+4r^7+r^8).
$$
Thus a single contributing pair of spacing $u$ gives $R(e^{-u})$, and even that ideal reading need not have log slope $u$. Almost equal energies give a slope tending to $\log(7/8)<0$. With mixtures, for any $d>0$ the fraction of $D_1$ coming from spacings $\le d$ is at least
$$
            \max\left(0,\frac{D_2/D_1-R(e^{-d})}{8/7-R(e^{-d})}\right).
$$
The spacings include differences between **excited** levels. A rate for the vacuum gap would require further control. The original infinite-clock identification also uses an increasing word schedule.

For illustration, reprocessing the stored Wave 52 means in the high-weight plaquette-plus-winding schedule gives the following. The last column is the spacing giving the observed response if there were just one contributing pair. Sampling uncertainty and multi-pair mixing prevent interpreting it as a measured mass.

| Model and coefficient | $D_2/D_1$ | Raw log slope | One-pair equivalent |
|---|---:|---:|---:|
| $SU(2)$, 2.30 | 0.49082 | 0.71168 | 1.00613 |
| $U(1)$, 2.30 | 0.72995 | 0.31478 | 0.66659 |
| $O(2)$, 2.30 | 0.61425 | 0.48735 | 0.81758 |

The code averages over the three ordered plane choices $(1,2),(1,3),(2,3)$ using the **first** axis for the winding. These use directions $1,1,2$. Cubic symmetry equates the corresponding expectations after rotations for an isotropic spatial box, but the samples do not average equally over all three winding directions.

## 4. A one-step coarse reading at positive time separation

For a single spatial coarse slice from the straight, APE2 or sym19 two-link rule in this experiment, the fine variables used lie between the two adjacent fine time planes. Both tilted paths in time occur with the same weight. Conditional on the fine field the additional pin draws on different slices are independent. Let $X$ be any real time-reflection-invariant reading of such a slice, including a spatial winding. Center at the **ensemble** mean. Insert its conditional mean into the two-tick slab integral with the same endpoint half-weights. Denote this self-adjoint insertion by $A$ in Perron units, including the centering. If the fine transfer is $K$ and there are six coarse ticks on the time circle, then
$$
     C(j)=\frac{\operatorname{Tr}(A K^{2(j-1)} A K^{2(5-j)})}
                        {\operatorname{Tr}K^{12}}\ge0,\qquad 1\le j\le5.
$$
The equality follows from the overlapping endpoints of the consecutive slabs and the inequality by expanding in a positive transfer eigenbasis. In particular $C(1),C(2),C(3)$ are decreasing and log-convex (symmetry and Cauchy–Schwarz on positive exponential sums). There is no such formula here for $C(0)$ with two independent pin samples. The actual variance includes pin noise and the reading inside one slab. A negative empirical $C(1)$ is compatible with noise and with the negative bias of centering at an estimated chain mean. It cannot establish a numerical lower bound on a decay rate.

For a fundamental $SU(2)$ winding of length three the additional pin has an exact correction. Each independent draw around $B$ with density proportional to $e^{\kappa V\cdot B}$ has conditional mean $u B$, $u=I_2(\kappa)/I_1(\kappa)$, by the sphere integral. Each winding uses three distinct coarse links, so for different times $C_{\rm pin}(j)=u^6 C_{\rm det}(j)$. The same holds for sums over directions. With $\kappa=46$ at $b=2.30$ the factor is $0.8205425$. The Wave 52 first-lag means $0.0024875$ and $0.0030477$ compare to the prediction $0.0025007$ using the latter. At $b=1.50$ the pinned mean $-0.0000144$ has reported standard error $0.0000660$. Those small values leave the rate undetermined.

## 5. Independent finite checks and starting fields

[Run script](scripts/wilson_transverse_modes.py) · [Readings](scripts/wilson_transverse_modes.c) · [All chain means and raw lag products](data/wilson_transverse_modes.json)

The test reuses the four existing local samplers from Wave 52 and implements the readings above separately. Six chains per initialization, $512$ burn-in sweeps and $1536$ readings two sweeps apart were used at $T=12$. In the ordinary $SU(2)$ and $U(1)$ models each sweep also uses one overrelaxation pass. The three ordinary actions have $b=2.30$. The other Abelian model has fixed weights $0.2\cos\theta+10\cos2\theta$. The test of a plane wave of amplitude $10^{-5}$ on side four gave the expected transverse squared signal divided by amplitude squared, $64/12$ at $q=1$ and $64/3$ at $q=2$, within $3\cdot10^{-9}$. The corresponding longitudinal readings were below $2\cdot10^{-32}$. Sixty-four seeded random gauge checks had maximum discrepancy below $3.2\cdot10^{-15}$.

Here are the normalized lag-one readings of the complex **linear** Fourier observations. They use the average of products with conjugation over the listed polarizations and time origins, divided by the corresponding average zero-lag norm. The uncertainties are leave-one-chain-out estimates. They do not cover systematic sampling error. The two sets of starts are kept separate.

| Action | Side | Start | $q$ | Transverse | Longitudinal |
|---|---:|---|---:|---:|---:|
| $U(1)$ | 4 | identity | 1 | $0.2638\pm0.0005$ | $0.0020\pm0.0010$ |
| $U(1)$ | 4 | Haar | 1 | $0.2653\pm0.0006$ | $0.0012\pm0.0008$ |
| $U(1)$ | 6 | identity | 1 | $0.3782\pm0.0006$ | $0.0030\pm0.0007$ |
| $U(1)$ | 6 | Haar | 1 | $0.3771\pm0.0005$ | $0.0051\pm0.0014$ |
| Two harmonics | 4 | identity | 2 | $0.2675\pm0.0013$ | $0.0030\pm0.0016$ |
| Two harmonics | 4 | Haar | 2 | $0.1591\pm0.0403$ | $0.0307\pm0.0042$ |
| Two harmonics | 6 | identity | 2 | $0.3811\pm0.0010$ | $0.0032\pm0.0011$ |
| Two harmonics | 6 | Haar | 2 | $0.2120\pm0.0319$ | $0.0493\pm0.0039$ |

The $q=1$ transverse lag-one response in the two-harmonic identity starts was $0.0105\pm0.0007$ and $0.0141\pm0.0009$ at sides four and six. The $q=2$ observation detects a slowly decaying signal there. The initialization discrepancy is substantial. These data alone do not certify equilibrium or masslessness.

For the transported squared transverse observation at $q=1$ and side six, the connected lag-one ratio in $SU(2)$ was $-0.0020\pm0.0028$ and $0.0059\pm0.0038$ in the two sets. This tree reading did not resolve a positive lag there. In $O(2)$ it was $0.1365\pm0.0027$ and $0.1248\pm0.0187$. The fraction of **negative-determinant spatial windings** in $O(2)$ was $0.00013$ versus $0.40281$ on side four, and $0.00022$ versus $0.49074$ on side six. The local chains exhibit strong dependence on initialization even when the plaquette means look close. See [the separate global move and its limitations](WILSON_ORIENTATION_MOVE.md).

The exact results above concern the channel, the moment formula and the response function. The statistical comparisons are finite diagnostics. In particular none of the fitted plaquette coefficients at different blocking depths is a bound on the distance between the full blocked measure and a single-parameter Wilson law.
