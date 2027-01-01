# A neutral spectral comparison after integrating the center signs

Research draft · [Neutral matrices](WILSON_NEUTRAL_EXTENSION.md) · [Finite checks](scripts/wilson_neutral_closure.py) · [Data](data/wilson_neutral_closure.json)

The [finite stationary comparison](WILSON_ADJOINT_DYNAMICS.md) treats unmodified measurements with sparse sign checks and gives a separate longer-duration result using adjoints alone.

**Result for review.** A Markov kernel on short records of adjoint links retains the neutral gap up to a constant factor and an arbitrarily small exponential error on the growing Wilson cubes. A single rejection test on the fundamental plaquettes is used in forming the records. The estimate applies to every square-integrable neutral function, including functions concentrating on arbitrarily rare cuts. Its multiplicative loss is independent of the spatial volume.

**Open step.** This removes the possible loss of such states in passing to adjoint observations. It leaves their separation in the continuous adjoint variables open. It gives no proof of the continuum mass gap. The law of the records is modified on rejected paths. Applying the result to unmodified adjoint measurements would require an additional argument.

## 1. The comparison

Use the ordinary four-dimensional homogeneous SU(2) Wilson model on an even periodic spatial cube of side $n$ with $8\mid n$ and $V=n^3$. The action is $b\sum_p s_p$ where $s_p=1-\operatorname{Tr}U_p/2$. Work at $b\to\infty$ and
$$
       c_*=3\pi^2/11\le (\log n)/b\le C_*<\infty .
$$
Use the stationary infinite-time path, whose spatial cut law is the squared Perron function times product Haar. Write $P$ for the Perron-normalized Markov transfer on the neutral cut Hilbert space. This space consists of functions invariant under spatial site gauges and all flat spatial center flips. Write $1=q_0>q_1\ge\cdots\ge0$ for the spectrum, and $\mathcal E(f)=\langle f,(I-P)f\rangle$.

Choose integers $k\ge k_0(C_*)$, $L=8k$, $h=L+1$, with $k\le b^2$ for definiteness. Observe the spacetime adjoints of every link on the closed slab $B=\mathbb T_n^3\times[-L,L]$, modulo site gauges. Call this record $A$. Apply the following test to the original path.

* Join two faces of $B$ if both belong to one elementary three-cube. For every connected set $S$ with $k\le |S|\le21k$, require $\sum_{p\in S}s_p\le |S|/4$. Write $G$ for passing all the tests.
* On $G$ output $O=A$. On failure replace it by an independent draw from the law of $A$ given $G$. Use fresh randomization for each record. Observing a separate rejection symbol instead works as well. Each local test has bounded range for fixed $k$.

The variable $O$ has law $\mu=\mathcal L(A\mid G)$. For an integer $d\ge1$, take two such slabs with middle times $0$ and $2h+d$, reversing the second slab in time when reading it. Their joint law gives the conditional kernel $R_d$ of the second output given the first. Only **this pair** is used to define the kernel. The original sequence of observations need not be a Markov process.

Then $R_d$ is a positive semidefinite compact reversible Markov operator. For its ordered eigenvalues $\lambda_i$, including multiplicities and padding with zeros, the assertion is
$$
 \boxed{\quad
 1-q_i^d\ \le\ 1-\lambda_i\
    \le (1+84h/d)(1-q_i^d)+16e^{-bk/16}.
 \quad}                                                            \tag{1}
$$
The two top eigenvalues $q_0,\lambda_0$ equal one. The constants allow slack. In particular at $d=1$ one may fix $k$ large enough that $k/16>C_*$. The [neutral dynamical test N21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) is equivalent to
$$
  \liminf_{b\to\infty}\ \min_{8\mid n,\;(\log n)/b\in I}
              b^{-1}\log[n(1-\lambda_1)]>0                         \tag{2}
$$
on each of its intervals $I$. Indeed $n e^{-bk/16}\to0$, and for $q_1\ge1/2$ the log energy and $1-q_1$ differ by at most a factor two. The other branch already passes the test. For $k=\lceil b\rceil$ and $d=\lceil b^2\rceil$, (1) has multiplicative loss $1+O(1/b)$ and additive loss $O(e^{-b^2/16})$ on the $d$-tick gap.

The [earlier free sign lift](external/yang_mills/WholeNeutralWilsonCutsFromAdjointSlabsAndOccupationPressure.txt) controls bounded insertions between arbitrary states. The [two-posterior comparison](external/yang_mills/TwoPosteriorWilsonLiftsAndAdjointSlabVariance.txt) estimates ordinary mean-square prediction up to a tail of $|f|^2$ at small stationary probability. That term can be large for a normalized eigenfunction. Here we test a path *before* making the prediction, compare to a median under the free lift, and control the rejected paths in transfer norm. This leads to an operator inequality on the full neutral Hilbert space.

## 2. The rejected kernel is small

Use the padded cuts at $-h,h$. Let $K_E$ denote the $2h$-step transfer marked by a slab event $E$, so that
$$
 \langle u,K_E v\rangle=\mathbb E[\overline{u(X_{-h})}\,v(X_h)\mathbf1_E].
$$
For the time-symmetric failure event, write $\epsilon=e^{-bk/16}$. We claim
$$
                    \|K_{G^c}\|\le\epsilon,\qquad
                    \mathbb P(G^c)\le\epsilon .                   \tag{3}
$$
For one prescribed set of $j$ faces, the event $\sum_S s_p>j/4$ costs at most $\exp[-bj/4+Cj\log(2+b)]$ in operator norm. Here is a direct proof using the [cell reflection estimate](WILSON_NEUTRAL_REDUCTION.md#2-a-spacetime-estimate-for-the-whole-error). Work on all physical sectors. Bound the even powers $\operatorname{Tr}(K_E^*K_E)^r$ by periodic integrals. In every copy erase the $j$ marked prices after extracting $e^{-bj/4}$. The padding keeps the lists disjoint. Split prices among their four incident four-cells. Repeated site reflection and Cauchy–Schwarz give the geometric mean of the one-cell repeated integrals. The cells untouched by deletion repeat to the original integral. Each of the at most $8rj$ affected cells repeats to an integral at most one before common normalizations. The original Haar integral in four-volume $W$ is at least $(2+b)^{-C W}$ by restricting links to identity caps of radius $(2+b)^{-1/2}$. This bounds the ratio to the undeleted integral by $\exp[C rj\log(2+b)]$. The unmarked Perron-normalized trace has $2r$-th root tending to one as $r\to\infty$ at fixed spatial regulator, proving the claim for the one list.

The graph has maximum degree at most 20. There are at most $C V(1+L)20^{2j}$ connected sets of size $j$, by traversing a spanning tree. Sum the marked bounds by nonnegative kernel domination. Since $\log V\le3C_* b$, choosing $k_0$ sufficiently large proves (3). The probability bound follows by testing the constant function.

We need a consequence for $L^2$ amplitudes. For a real $f$ write $f_j=f(X_j)$ and let $a=(f_{-h}+f_h)/2$, $c=(f_{-h}-f_h)/2$. Since $a^2=f_{-h} f_h+c^2$,
$$
 \begin{aligned}
 \mathbb E[\mathbf1_{G^c} f_0^2]
 &\le 2\mathbb E[(f_0-a)^2+c^2]+2\epsilon\|f\|^2\\
 &\le 4h\mathcal E(f)+2\epsilon\|f\|^2 .                          \tag{4}
 \end{aligned}
$$
The first expectation before its factor two is the mean of the two endpoint squared differences. Each is $2\langle f,(I-P^h)f\rangle\le2h\mathcal E(f)$. The small operator norm in (3) is essential for the term with both endpoints.

## 3. Uniform comparison to a free lift on every passing path

Given $A$, draw a second path $U'$ by choosing a lift and summing over all its link signs in $B$ with weights proportional to
$$
                   \exp\!\left(b\sum_{p\subset B} w_p\,\operatorname{Re}U'_p\right).
$$
Here $\operatorname{Re}$ is the half trace, $w_p=1/2$ on the two spatial boundary layers and one elsewhere. No boundary signs are pinned on this second path. The procedure is independent of the chosen lift, up to gauge transformations when using different representatives of $A$. Use the actual adjoint representative for the comparison with $U$.

Write $D$ for the disagreement faces, the coboundary modulo two of the relative link signs. Call the pair exceptional if a connected component of $D$ meeting a spatial face of time zero has at least $k$ faces. We show uniformly in each passing $U$ that
$$
             \mathbb P_{U'|A}(\text{exceptional})\le1/4.          \tag{5}
$$
First, on $G$ **every** connected set of at least $k$ faces has total price at most one quarter of its size. Root a spanning tree and remove bottom-up subtrees when their size first reaches $k$. Each removed tree has size at most $1+20(k-1)$. A final remainder of size below $k$ can be attached to a neighboring removed piece, so the tested sizes suffice.

Each component is a closed two-cochain because among the six faces of any elementary three-cube the disagreeing ones are either absent or in one component with even count. The absolute second cohomology of the slab over $\mathbb F_2$ has dimension three, that of its spatial torus. A component with nonzero class has at least $n$ faces since it pairs oddly with all $n$ parallel translates of some coordinate two-torus. The sum of the classes is zero. Given an exceptional component, adjoin at most three other components of nonzero class to make an exact union $S$, by choosing a basis from the other classes. All chosen components have size at least $k$ for large $b$. Thus $\sum_S s_p(U)\le |S|/4$.

For a prescribed such list, flip $U'$ alone by a fixed primitive of $S$. This is an injection into the unrestricted free lifts. On the list event the old weight divided by the new one is
$$
 \exp[-2b\sum_S w_p\operatorname{Re}U_p]
       \le e^{-b|S|/2}
$$
since the weighted real-part sum is at least $|S|/2-\sum_S s_p$. Boundary signs of $U'$ are free, which permits this injection. Lists of total size $j$ number at most $(C V(1+L))^4 C_1^j$ by the connected-set count and the at most four roots. Summing for $j\ge k$ proves (5) after increasing $k_0$. This argument does not assert a similar bound for two lifts drawn from the stationary posterior with their two Perron boundary weights.

## 4. A median prevents amplitude loss

Put $f'_0=f(U'_0)$. On nonexceptional pairs use the [free-lift switch](external/yang_mills/WholeNeutralWilsonCutsFromAdjointSlabsAndOccupationPressure.txt). Each disagreement component meeting a middle spatial face is supported inside a contractible four-box with a cell margin, away from the slab ends. This follows by following its fewer than $k$ faces from the middle, since $L=8k$ and $n\gg k$. A closed two-cochain there has a primitive vanishing at the boundary by $H^2(\mathrm{box},\partial\mathrm{box};\mathbb F_2)=0$. Extend by zero and sum the primitives using a deterministic choice depending only on $D$.

Multiply **both** paths by the resulting signs. This involution fixes the boundary, the adjoints and $D$. All changed plaquette traces exchange, so the joint law is preserved. On the middle spatial cut the new first path differs from the old second path by closed signs, and conversely. Hence $f_0,f'_0$ exchange by gauge and center invariance. In particular, writing $J$ here for the nonexceptional event,
$$
 \mathbb E[\mathbf1_J|f_0-f'_0|^2]\le4\mathbb E|f_0-f_{-h}|^2
                                      \le8h\mathcal E(f).          \tag{6}
$$
Apply $|x-y|^2\le2|x-z|^2+2|y-z|^2$ with $z=f_{-h}$, fixed by the switch. The passing test $G$ does **not** have to be invariant under this switch. It has been omitted from (6).

Take the lower median $m_f(A)$ of $f'_0$ under the free lift. For every passing $U$, at least half the free values lie on the opposite side of this median from $f_0$, allowing ties. At least one quarter still do so on $J$ by (5). Consequently
$$
  \mathbb E[\mathbf1_G |f_0-m_f(A)|^2]\le 32h\mathcal E(f).
$$
All formulas may first be used on bounded real functions. Replacing the median on passing paths by the optimal predictor $F_f(A)=\mathbb E[f_0\mid A,G]$ only improves the estimate and makes the map linear. Its $L^2(\mu)$ norm squared is at most $\|f\|^2/\mathbb P(G)$. On failure the independent replacement contributes at most twice (4) plus $2\epsilon\|f\|^2/(1-\epsilon)$. Thus
$$
                  \mathbb E|f_0-F_f(O)|^2
                    \le40h\mathcal E(f)+8\epsilon\|f\|^2.          \tag{7}
$$
By truncation and continuity this holds for all real $L^2$ functions in the neutral space. Real and imaginary parts give the complex version. For the separate rejection symbol take predictor zero on failure, giving the same bound.

## 5. The transfer on the observations

Define $J_+F(x)=\mathbb E[F(O)\mid X_h=x]$. Its range is neutral because simultaneous site gauges and flat center changes throughout the path preserve the observation rule. This uses the actual accept or reject decision, even though the output on acceptance consists only of adjoints. The conditional expectation is a contraction, $J_+1=1$, $J_+^*1=1$, and $J_+^*f=\mathbb E[f_h\mid O]$. The endpoint estimate from (7) is
$$
 \begin{aligned}
 \langle f,(I-J_+J_+^*)f\rangle
  &\le\mathbb E |f_h-F_f(O)|^2\\
  &\le 84h\mathcal E(f)+16\epsilon\|f\|^2 .                        \tag{8}
 \end{aligned}
$$
The space of predictors is the full $L^2$ of one observation. The stationary Markov property and time reversal on the second slab give
$$
                     R_d=J_+^* P^d J_+ .
$$
This proves the claimed Markov, positivity and compactness properties. For $Q=J_+J_+^*$ use the other Gram product $D=P^{d/2}Q P^{d/2}$. The estimate $\lambda^d(1-\lambda)\le(1-\lambda^d)/d$ for $0\le\lambda\le1$ and (8) give
$$
 I-P^d\ \le I-D\ \le(1+84h/d)(I-P^d)+16\epsilon I .
$$
Min–max and equality of nonzero Gram spectra prove (1).

The stationary observation kernel can equivalently be obtained from the original pair of adjoint records together with their two binary acceptance indicators by resampling at failures. It is a reversible two-record comparison for the original theory. Its powers describe a new Markov chain. No assertion identifies those powers with repeated observations of the original path. In particular [the one-cut memory example](external/yang_mills/SlowMemoryInTheExactOneTickWilsonAdjointMarginal.txt) cautions against making that identification.

## 6. Verification boundary

The [finite replay](scripts/wilson_neutral_closure.py) checks incidence, the local detector and its partition, the median argument and the spectral comparison on a finite hidden-state model. It checks no infrared inequality. The Wilson norm estimate, switching argument and the growing-volume result are analytic derivations.

