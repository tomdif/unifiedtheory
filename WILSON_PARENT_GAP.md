# A three-dimensional estimate for the Wilson parent Hamiltonian

24 December 2026 AST · Proof for review · [Gemini Route C Wave 31](mass_gap_swarm_20261221/route_c_crossover/WAVE31_3D_ONEILL_GREENSITE_PARENT_AND_HILBERT_KS.md) · [Local verifier](scripts/wilson_parent_gap.py) · [172 integer witnesses](data/wilson_parent_gap.json)

## 1. The operator and result

Use the [spin-gradient normalization](WILSON_SPIN_GRADIENT.md). On a periodic three-dimensional cubic lattice of any periods at least three let
$$
 H_0=-\frac12\sum_e\Delta_{S^3,e},\qquad
 V=\sum_p\tfrac12\operatorname{Tr}U_p,\qquad
 f=\tfrac d6 V,\qquad d\nu=Z^{-1} e^{2f}d\mu_{\rm Haar}.
$$
For **$0\le d\le 141/50=2.82$**, the parent Hamiltonian $L_f=H_0-\sum_e\nabla_e f\cdot\nabla_e$ in $L^2(\nu)$ has a full-space spectral gap of at least **$3/50=0.060$**, uniformly in the periods. The associated Wilson law satisfies
$$
       \operatorname{Ent}_\nu(g^2)\le
              1.9\cdot 10^{18}\sum_e\nu|\nabla_e g|^2
$$
for smooth real $g$. Both estimates restrict to gauge-invariant functions. This extends the Wilson parent result W31-1B(ii) in Gemini's calculation by using a four-link inequality with unequal singleton norms.

The ground-state transform in Wave 31 is important. Writing $\Gamma(V,V)=\sum_e|\nabla_e V|^2$, the operator on product Haar with ground vector proportional to $e^f$ is
$$
      \widehat L_f=e^fL_fe^{-f}=H_0-dV+\frac{d^2}{72}\Gamma(V,V).
$$
Indeed $H_0 V=6V$. The true Kogut–Susskind Hamiltonian $H_0-dV$ differs by the multiplication operator $-d^2\Gamma(V,V)/72$. This term is extensive and nonconstant. Subtracting its mean leaves its oscillation unchanged. The theorem here gives no ground-to-excited gap for that shifted Hamiltonian at $d=2.82$.

## 2. Local and global bounds

The Wilson coefficient of $\nu$ is $b=d/3\le47/50$. Each link lies on four squares. In the calculation on a single face every exterior field therefore has length at most $3B$ with $B=47/50$, and the two-spin tilted fields have length at most $4B$. The same holds with arbitrary weakening of the individual plaquette coefficients or arbitrary boundary values on links outside a rectangular vertex set. Allow rectangular products of cycles and intervals. As before a face with fewer than four variable edges has at most one, since an edge is internal precisely when both its endpoints are inside. Short cycles of length three do not cause two different unit squares to share two edges.

Use [the nine tests](WILSON_FOUR_LINKS.md#2-four-links-and-the-extra-tests) and [the four-norm separation argument](WILSON_STAPLE_GAP.md#local-certificate-and-the-four-unequal-singleton-norms), now with constant target $\mu=19/25$. The numerical changes from the four-dimensional proof are as follows.

1. The outer grid ends at $\lceil 3B\cdot1024\rceil=2888$, with interval length measured in units of $1/1024$. The integrated kernel estimates retain the larger $5B$ bound in the analytic tail, which is safe. No argument of an actual moment evaluation reaches 5. The original small-product check holds without modification.
2. The tilted grid has 61 intervals, hence 1,891 unordered pairs. The actual tilted estimate never exceeds $0.22989413$. We use $c=0.23$.
3. [The replay](scripts/wilson_parent_gap.py) covers 198 boxes with 172 terminal certificates. As in the earlier calculation, the exact rational forms and four principal minors separate every possible limiting slow mode, at every local coefficient up to $B$.

Thus $h_p^2\ge0.76h_p$ on every face. Summing gives
$$
      H^2\ge(4\cdot0.76-3)H=0.04H,\qquad H=\sum_i(1-E_i),
$$
for the rate-one heat bath. The [one-link Poincaré gap of 3](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion) gives $\sum_e\nu|\nabla_e g|^2\ge0.12\operatorname{Var}_\nu g$. Its half is the parent Dirichlet form, proving the gap.

We also have $2(1-3c)/(1-c)>0.76$, so the [direct weighted-inverse bound](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate) holds with $\Gamma=0.04$. Counting displacements in three dimensions only lowers the four-dimensional estimate $3c$. In particular correlations of the spatial Wilson law decay along a coordinate at rate $0.338$ since $\operatorname{arcosh}(1+0.04/(3c))>0.338$. This spatial correlation rate and the rate $0.060$ for the parent semigroup refer to different evolutions.

## 3. Entropy estimate

All constants of [the entropy argument](WILSON_STAPLE_ENTROPY.md) can be used here. To check this explicitly, $4B=3.76<4.2$ bounds the tilt, so both the one-link log-density ratio and the entropy-to-gradient comparison hold. The heat-bath gap $0.04$ exceeds $0.006$. The comparison across an overlap of width one costs at most $8B n^2\le 12(0.700)n^3$. For a thicker overlap the gradient product of the two boundary sums is at most $4B^2 n^2\le 6(0.700)^2 n^3$ at $n\ge64$. At $m=1/8$ the inverse margin $0.04-3c(\cosh m-1)$ is larger than $0.006$, so the covariance estimate used there is valid. There are fewer splits per size band and fewer links in the terminal boxes. The uniform rectangular estimate in §2 permits side lengths down to three. These comparisons give the claimed constant.

## 4. Replay

~~~sh
python3 -B scripts/wilson_parent_gap.py --bits 192
python3 -B scripts/wilson_parent_gap.py --bits 320
~~~

Both replays give the same box counts and outward rounded pair bound. They use python-flint and the four hashed files of [the companion calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/proof.md). Analytic estimates and the identification of the parent with its diffusion are given in the notes above.
