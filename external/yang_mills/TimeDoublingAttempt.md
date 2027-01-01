# A time-doubling attempt at the mass gap

Date: 2026-11-14. Status: a proved elementary conditional implication and
explicit counterexamples, not a Yang–Mills mass-gap proof. No Lean module was
added or compiled for this note, and no novelty claim is made.

## 1. What has to improve?

Fix a nonnegative self-adjoint physical Hamiltonian H and subtract its full
zero-energy projection P0. For a centered vector psi, let

    C_psi(t) = <psi, exp(-t H) psi>
             = integral exp(-t E) d mu_psi(E).

These diagonal correlations are nonnegative. The pinned construction's
`YM/EveryPhase/Decay.lean`, theorem `inverse_square`, supplies a bound
C_psi(t) <= M_psi / t^2 for compact-test word states after subtracting P0.
The constant depends on the word; the theorem is not a uniform operator-norm
estimate on the entire excited Hilbert space.

A polynomial upper bound allows spectral weight arbitrarily close to zero.
The proposed additional question is about the *relative cost of doubling
time*, rather than directly requesting the final exponential estimate.

## 2. Can polynomial decay seed a nonlinear bootstrap?

Yes, under a precise additional hypothesis. Let mu be a probability measure
on [0,infinity), and write

    F(t) = integral exp(-t E) d mu(E).

Suppose M,A > 0, 0 <= p < 2, and

    F(t) <= M/t^2                         for t >= 1,
    F(2t) <= A t^p F(t)^2                 for t >= t0.

Choose

    T >= max(1, t0, (2^(p+1) A M)^(1/(2-p))),
    g(t) = 2^p A t^p F(t),
    q = g(T).

Then 0 < q <= 1/2, and the second hypothesis gives exactly

    g(2t) <= g(t)^2.

Induction therefore gives

    F(2^n T) <= q^(2^n) / (2^p A (2^n T)^p).

Set m_star = -log(q)/T >= log(2)/T > 0. For every 0 <= a < m_star,

    mu([0,a]) <= exp(a 2^n T) F(2^n T)
              <= exp(-(m_star-a) 2^n T) / (2^p A (2^n T)^p)
              -> 0.

Thus mu([0,m_star)) = 0, and consequently

    F(t) <= exp(-m_star t)                for every t >= 0.

The spectral-support argument uses only dyadic times and loses no factor
of two in the exponent. Constants and time here refer to the physical
semigroup; a separate lattice relaxation process cannot be substituted.

## 3. Must the upper estimate be equally good at every scale?

No. There is a more flexible sufficient condition. Suppose positive bounds
B_k satisfy

    F(2^(k+1) T) <= B_k F(2^k T)^2.

For a normalized Laplace transform the actual doubling ratio is at least
one, so these bounds can be taken B_k >= 1. If

    S = sum_(k>=0) 2^(-k-1) log(B_k) < infinity,
    -log F(T) > S,

then mu has no support below

    m_star = (-log F(T) - S)/T > 0.

Indeed, b_k = -log F(2^k T) satisfies

    b_n / 2^n >= b_0 - sum_(k<n) 2^(-k-1) log(B_k)
               >= b_0 - S.

Apply the same spectral-support argument. Taking B_k = A(2^k T)^p
recovers S = log(A T^p) + p log 2 and the previous bootstrap.

This version permits occasional expensive scales. It still requires proved
upper bounds and a strict positive margin; their existence is not supplied
by the recurrence. Choosing B_k to equal the unknown exact ratios simply
rewrites the spectral question and does not solve it.

## 4. Does positivity supply the needed upper bound?

No. Cauchy–Schwarz gives the opposite direction:

    F(t)^2 <= F(2t).

The semigroup identity and spectral positivity therefore do not establish
F(2t) <= A t^p F(t)^2. Calling it a gluing estimate is a proposed mechanism,
not an assertion that a Euclidean cutting argument already proves it.

There is also an exact probabilistic interpretation. Define the tilted
spectral probability measure

    d mu_t(E) = exp(-t E) d mu(E) / F(t).

Then

    F(2t)/F(t)^2 = 1 + chi_squared(mu_t || mu).

The missing estimate bounds the concentration created by energy filtering.
This spectral probability measure is not automatically a local Gibbs law,
and an auxiliary heat-bath inequality does not automatically apply to it.

## 5. Can a gapless example pass the proposed test?

The following family checks both hypotheses and the critical exponent:

    d mu_(alpha,m)(E)
      = 1_(E>m) (E-m)^(alpha-1) exp(-(E-m)) / Gamma(alpha) dE,
    alpha > 0, m >= 0.

A change of variables in the Gamma integral gives

    F_(alpha,m)(t) = exp(-m t) (1+t)^(-alpha),
    F_(alpha,m)(2t)/F_(alpha,m)(t)^2
      = ((1+t)^2/(1+2t))^alpha
      ~ 2^(-alpha) t^alpha.

The doubling ratio is independent of m. It cannot diagnose a gap by itself.

| Parameters | Quadratic seed | Subquadratic doubling | Spectral gap |
| --- | --- | --- | --- |
| alpha=2, m=0 | Yes, M=1 | No | No |
| alpha=3/2, m=0 | No finite M | Yes | No |
| alpha=3/2, m>0 | Yes | Yes | Yes |
| alpha=3, m>0 | Yes | No | Yes |

Thus both assumptions matter, and the criterion is sufficient, not necessary.
The gapless alpha=2 model exactly saturates quadratic loss:

    F(t) = (1+t)^(-2),
    lim_(t->infinity) [F(2t)/(t^2 F(t)^2)] = 1/4.

It is an actual spectral model: take H to be multiplication by E on
L^2((0,infinity), E exp(-E) dE) and psi(E)=1, adding a separate vacuum
summand if desired. H has spectrum accumulating at zero. This is not a
Yang–Mills model; it disproves an inference from the heat assumptions alone.

Even a logarithmic improvement over quadratic doubling would suffice. More
precisely, with G(t)=F(2t)/F(t)^2, the condition

    limsup_(t->infinity) G(t)/t^2 < 1/(4M)

implies a gap. Choose C strictly between that limsup and 1/(4M), so that
G(t) <= C t^2 eventually. Then g(t)=4 C t^2 F(t) obeys
g(2t) <= g(t)^2 and g(T) <= 4 C M < 1 for sufficiently large T.
In particular G(t)=o(t^2) suffices. The gapless example reaches the boundary
value 1/(4M), so replacing the strict inequality by a non-strict one fails.

## 6. How would one rate apply to all physical states?

Proving the bootstrap separately for each word can yield positive rates
m_j with inf_j m_j=0. That would not establish a mass gap.

A possible repair is one faithful positive mixture. Assume there is a
countable total family of centered compact-word vectors psi_j in the
selected phase's excited Hilbert space, each satisfying

    C_j(t) <= M_j/t^2,    M_j >= 0,    t >= 1.

For j=0,1,... set

    a_j = 2^(-j-1)/(1+M_j+||psi_j||^2),
    Z = sum_j a_j ||psi_j||^2,
    mu = (1/Z) sum_j a_j mu_j,
    F(t) = (1/Z) sum_j a_j C_j(t),
    M = (1/Z) sum_j a_j M_j.

If the excited space is nonzero, totality gives Z>0. All sums converge,
mu is a probability measure, and F(t)<=M/t^2. For every Borel set B,

    mu(B)=0  implies  ||P(B) psi_j||^2=0 for every j.

Totality then implies P(B)=0 on the entire excited space. A successful
bootstrap for this single F therefore gives a common spectral gap and

    <psi, exp(-t H) psi> <= exp(-m_star t) ||psi||^2

for every centered psi. This is stronger than separately proving positive
word-dependent rates. Positive weights prevent cancellations; they do not
prove the missing doubling estimate.

The countable total family and compatibility with the actual compact-word
interface are integration obligations, not verified upstream theorems in
this note. The infinite mixture need not itself be a local field insertion.

## 7. What has this attempt actually accomplished?

It proves an elementary sufficient bootstrap and isolates a possible
alternative analytic target on the actual physical heat semigroup:

    F(2t) <= A t^(2-delta) F(t)^2,    delta > 0,

for a faithful positive mixture, at all sufficiently large physical times.
The weaker little-o(t^2) ratio target or the weighted scale-cost criterion
would also suffice. No estimate of this kind has been derived here for the
Yang–Mills construction. In particular, reflection positivity, the existing
inverse-square theorem, and the RG identities do not by themselves supply it.

This route does not require first proving a Dobrushin threshold crossing,
but it replaces that task with another unproved nonperturbative estimate.
It has not been shown to be easier. Any proposed geometric or slab-gluing
mechanism must control the full vacuum-subtracted physical correlations
and their long-time constants, including their continuum limits if proved
through lattice approximations.

Validation: direct spectral-measure proof; explicit gamma-family controls;
SymPy simplification of the doubling ratio, its independence of m, the
critical limit 1/4, and the rescaling identity. These checks are algebraic,
not numerical or formal verification of a Yang–Mills bound.

## 8. Follow-up: trying to derive the missing estimate

The next attempt tested two mechanisms: controlling the doubling ratio
through filtered energy variance, and obtaining that control by mixing
states with individually good bounds. The first gives an exact differential
criterion. The second fails, as shown by the counterexample below. Spectral
reweighting also fails to provide a free improvement of the critical exponent.
The Yang–Mills doubling bound remains unproved.

### 8.1 Exact differential reduction

For any probability measure mu on [0,infinity), its Laplace transform has
all derivatives at t>0: E^k exp(-t E) is bounded for each fixed k and t.
Define the heat-filtered measure, mean energy, and energy variance by

    d mu_t = exp(-t E) d mu / F(t),
    h(t) = integral E d mu_t = -d/dt log F(t),
    V(t) = Var_(mu_t)(E) = d^2/dt^2 log F(t).

For G(t)=F(2t)/F(t)^2 one has the exact identity

    d/dt log G(t) = 2(h(t)-h(2t))
                  = 2 integral_(t to 2t) V(s) ds.

Consequently, if for some T>0 and 0<=v<2,

    V(s) <= v/s^2                    for every s>=T,

then

    d/dt log G(t) <= v/t,
    G(t) <= G(T) (t/T)^v             for every t>=T.

This proves the desired doubling bound with p=v and A=G(T)/T^v.
Combined with the quadratic seed, it proves a gap for the spectral measure.
For a faithful measure it proves the physical operator gap.

The variance here is the variance of the physical energy in the tilted
spectral measure. It is not a linkwise Dirichlet energy, configuration-space
variance under the Wilson Gibbs law, or a heat-bath relaxation rate.

The gamma-family controls give

    h(t) = m + alpha/(1+t),
    V(t) = alpha/(1+t)^2.

Thus the gapless alpha=2 example approaches the critical coefficient 2.
Taking any alpha>2 still satisfies a quadratic seed but gives an arbitrarily
large limiting coefficient alpha. The quadratic seed alone supplies no
universal upper bound less than 2 on t^2 V(t).

### 8.2 The mixture has an additional variance term

Write F(t)=sum_j w_j F_j(t), where w_j>0 and sum_j w_j=1, and each F_j is a
normalized Laplace transform. Let

    p_j(t) = w_j F_j(t)/F(t),
    h_j(t) = -d/dt log F_j(t),
    V_j(t) = d^2/dt^2 log F_j(t).

The law of total variance gives

    V(t) = sum_j p_j(t) V_j(t)
           + sum_j p_j(t) (h_j(t)-h(t))^2,
    h(t) = sum_j p_j(t) h_j(t).

All moments are finite at positive t for the combined probability measure;
the decomposition follows by conditioning on the state label. The second
term is nonnegative and cannot be dropped in an upper bound. Even perfect
control of every within-state variance does not control the variation
between their mean energies.

### 8.3 Explicit counterexample to the averaging step

Take a Hilbert space with a vacuum Omega and orthonormal excited basis e_j,
j=0,1,..., and define

    H Omega = 0,
    H e_j = E_j e_j,       E_j=2^(-j).

This is a bounded nonnegative self-adjoint Hamiltonian. Its only zero-energy
eigenvectors are vacuum multiples, but its excited energies approach zero.
The excited basis is total. Every individual basis correlation satisfies

    F_j(t) = exp(-t E_j),
    F_j(2t) = F_j(t)^2,
    V_j(t) = 0,
    F_j(t) <= M_j/t^2,     M_j=4 exp(-2) 4^j.

Thus each basis state has exactly the same doubling constants A=1, p=0.
Now form the faithful mixture with

    w_j = (7/8) 8^(-j),
    F(t) = (7/8) sum_(j>=0) 8^(-j) exp(-t 2^(-j)).

The weights sum to one and have finite total polynomial budget:

    sum_j w_j M_j = 7 exp(-2) < 1.

Therefore F(t)<=1/t^2 for all t>0. In fact t^2 F(t)->0, by dominated
convergence: each term t^2 exp(-t E_j) tends to zero, and its supremum is
M_j, whose weighted sum is finite.

Reindexing the positive series gives the exact recurrence

    F(2t) = F(t)/8 + (7/8) exp(-2t).

It follows that

    G(t)/t^2 >= 1/(8 t^2 F(t)) -> infinity.

In particular no A<infinity and p<2 can satisfy the proposed doubling bound
for this mixture at all sufficiently large times. Even the stronger seed
F=o(t^(-2)) does not fix the averaging step. All of this model's filtered
energy variance comes from the between-state term in section 8.2.

This is a counterexample to an abstract inference, not a counterexample to
Yang–Mills. It shows that positivity, totality of the state family, a finite
sum of polynomial constants, and identical individual doubling bounds are
insufficient to deduce the mixture bound. The faithful-mixture reduction in
section 6 remains valid; it cannot manufacture its required analytic input.

### 8.4 Can spectral reweighting lower the exponent for free?

For the gapless measure d mu(E)=E exp(-E) dE, try applying H^(-b/2) to the
state, with 0<b<2. Its squared norm is finite. After normalization the new
measure is

    d nu(E) = E^(1-b) exp(-E) dE / Gamma(2-b),
    F_nu(t) = (1+t)^(-(2-b)).

This does give subquadratic doubling, with exponent 2-b. But it destroys the
quadratic seed: t^2 F_nu(t) tends to infinity. Inverse-energy filtering has
amplified precisely the low-energy spectral weight that the seed restricted.
Qualitative density of compact-word states does not preserve a uniform
polynomial constant when approximating the filtered vector.

By contrast, a bounded positive reweighting d nu=w d mu/Z with
0<c<=w<=C<infinity gives

    (c Z/C^2) G_mu(t) <= G_nu(t) <= (C Z/c^2) G_mu(t).

Such reweighting cannot change the critical growth exponent in this model.

### 8.5 Connection to the inspected construction

The inspected source chain is

    EveryPhase/Light.lean: annulus -> dyadic -> light_bound,
    EveryPhase/Decay.lean: decay -> inverse_square.

It uses cone support, spectral positivity, commutator localization, total
word masses, and spatial dimension three to obtain an *upper* bound on
low-energy spectral weight. It supplies no comparison between the first
and second moments of energy in mu_t strong enough to prove section 8.1.

`EveryPhase/Implement.lean` supplies stress-tensor covariance, conservation,
and commutator identities. Those identities are not an upper bound on the
tilted energy variance. The existing local `Infrared.lean` likewise makes
the locality cost explicit; its `localization_cost_lower` theorem shows
that accurately approximating a nonzero packet below epsilon forces that
cost to grow at least proportionally to epsilon^(-2). Qualitative density
therefore cannot justify the reweighting shortcut.

A sufficient remaining estimate is

    sum_j p_j(t) V_j(t)
      + sum_j p_j(t) (h_j(t)-h(t))^2 <= (2-delta)/t^2,
    delta>0, for all sufficiently large t,

for an actual faithful physical spectral mixture, with 0<delta<=2. This is
another formulation of the missing analytic task, not a newly established
Yang–Mills hypothesis. No inspected source proves it, and the counterexample
rules out deriving it by discarding the between-state variance.

Follow-up validation: the counterexample is proved by exact positive-series
identities and dominated convergence. SymPy checked the weight sum, the
budget 7 exp(-2), and the gamma-family derivative identities. A truncated
250-term sum checked the recurrence and variance numerically as a diagnostic;
the proof does not depend on that truncation. No Lean verification or
Yang–Mills mass-gap result is claimed.

## 9. Attempt through probability concentration

The next attempt checked whether log-concavity or a standard information
concentration inequality could supply the missing coefficient below 2.
Neither gives that conclusion without further input.

### 9.1 Information variance is not energy variance

Fradelizi, Madiman, and Wang, [*Optimal Concentration of Information Content
for Log-Concave Densities*](https://arxiv.org/html/1508.04093), Theorem 2.3,
bounds the variance of -log f(X) by the dimension for a log-concave density f.

For a tilted spectral density f_t(E)=exp(-tE)rho(E)/F(t), however,

    -log f_t(E) = tE - log rho(E) + log F(t).

The theorem does not bound Var(tE) by itself; covariance with log rho can
matter. For the critical gamma example rho(E)=E exp(-E), f_t is log-concave
on the positive half-line, but

    t^2 Var_(f_t)(E) = 2t^2/(1+t)^2 -> 2,
    Var_(f_t)(-log f_t(E)) = pi^2/6 - 1 < 1.

The second identity follows by scaling Y=(1+t)E to a Gamma(2,1) variable:
the random part of the information content is Y-log Y,
Var(Y)=2, Cov(Y,log Y)=1, and Var(log Y)=pi^2/6-1.
Thus even the sharp one-dimensional information-variance theorem cannot
be read as the energy-variance bound needed here.

### 9.2 Strong log-concavity also allows the critical gapless behavior

Take rho(E)=2E exp(-E^2) for E>0, extended by zero to E<=0. It is a probability
density, smooth on its positive support, with potential curvature

    (-log rho)''(E) = 2 + 1/E^2 >= 2.

Its support still accumulates at zero. Since rho(E)<=2E,

    F(t)<=2/t^2.

For k=0,1,2, substitution x=tE and dominated convergence give

    t^(k+2) integral E^k exp(-tE)rho(E)dE -> 2 Gamma(k+2).

Consequently

    t^2 F(t) -> 2,
    t^2 Var_(mu_t)(E) -> 2,
    G(t)/t^2 -> 1/8.

The last limit is exactly the critical constant 1/(4M) for the optimal
quadratic seed M=2. This example has no spectral spikes or discrete-state
mixing pathology. Strong log-concavity alone does not improve the critical
doubling exponent.

Even the pointwise strict inequality V(t)<2/t^2 for every t>0 would not be
enough: the earlier gamma example has V(t)=2/(1+t)^2 and is gapless. A useful
margin must persist strongly enough at arbitrarily late times.

## 10. Attempt through time differences and slab gluing

This attempt does give a stronger polynomial estimate for states obtained
from the actual word vectors by time translation. It does not yet give
the gluing estimate needed to turn that decay into a gap.

### 10.1 A proved improvement of the polynomial seed

Let U(a)=exp(iaH), with the opposite sign convention giving the same result.
For a word vector psi whose vacuum-subtracted correlation satisfies

    C_psi(t)<=M_psi/t^2,                t>=1,

set chi_(a,k)=(I-U(a))^k psi, for a real a and integer k>=1. The operator
I-U(a) kills the full zero-energy subspace. Spectral calculus gives

    C_chi(t) = integral |1-exp(iaE)|^(2k) exp(-tE) d mu_psi(E).

Use |1-exp(iaE)|<=|a|E and the elementary maximum

    sup_(E>=0) E^(2k) exp(-tE/2) = (4k/(e t))^(2k).

For t>=2 this proves

    C_chi(t) <= |a|^(2k) (4k/(e t))^(2k) C_psi(t/2)
              <= 4 M_psi |a|^(2k) (4k/e)^(2k) t^(-2k-2).

In particular,

    C_((I-U(a))psi)(t) <= 64 exp(-2) a^2 M_psi / t^4.

This is an implication from the already established word estimate, with no
mass-gap assumption. It concerns the unnormalized vector; normalizing chi
divides the bound by ||chi||^2 when chi is nonzero.

The source's `EveryPhase/Polynomials.lean`, `cov_operator_vac`, identifies
translations of word vectors with words formed by translating their test
functions. A finite time difference is a finite linear combination of such
words; translating compact test supports preserves compactness. Thus this
operation stays within the compact-word framework. This spectral-calculus
derivation has not been added as a Lean theorem.

For each fixed k, these filtered states can still be total in the excited
space. More precisely, if D is a total family of compact word vectors, take
two nonzero times a,b with irrational a/b. A vector orthogonal to both
(I-U(a))^k D and (I-U(b))^k D must have spectral support simultaneously on

    {E : aE is in 2*pi*Z} and {E : bE is in 2*pi*Z}.

Their intersection is {0}. Hence the closed span of these differences is
the full zero-energy complement. This density statement is conditional on
the original compact-word totality; no new implementation of that interface
has been verified here. Constants still depend on the original word.

### 10.2 Why this looked potentially useful

The doubling bootstrap is not special to the exponent 2. Given

    F(t)<=M t^(-r),
    F(2t)<=A t^p F(t)^2,
    0<=p<r,

the same g(t)=2^p A t^p F(t) satisfies g(2t)<=g(t)^2 and tends to zero.
Thus the t^(-4) seed could tolerate a gluing loss t^3. A naive count of
degrees of freedom on a three-dimensional interface might suggest such a
loss. This counting argument is not a proof of a gluing inequality.

### 10.3 An exact control shows what that counting misses

Start again with the gapless measure d mu(E)=E exp(-E)dE, so F(t)=(1+t)^(-2).
For one real time difference, the unnormalized correlation is

    D_a(t) = integral |1-exp(iaE)|^2 exp(-tE) E exp(-E)dE
           = 2/(1+t)^2 - 1/(1+t-ia)^2 - 1/(1+t+ia)^2
           = 2a^2 [a^2+3(1+t)^2]
             / [(1+t)^2 ((1+t)^2+a^2)^2].

For a!=0, its squared norm N_a=D_a(0) is positive and

    D_a(t) ~ 6a^2 t^(-4),
    F_a(t)=D_a(t)/N_a,
    lim_(t->infinity) [F_a(2t)/(t^4 F_a(t)^2)]
      = (a^2+3)/(48(1+a^2)^2) > 0.

Thus the improvement from t^(-2) to t^(-4) raises the critical doubling
cost from t^2 to t^4 in this gapless control. No gluing bound with p=3
can hold for it at all large times.

One can see the missing factor directly in a massless free scalar mode
kernel. Write p=|spatial momentum|>0. For k time derivatives at each end,
consider the Euclidean spectral kernel

    K_k(t,p) = (1/2) p^(2k-1) exp(-tp).

Its exact Fourier-space gluing identity is

    K_k(2t,p) = [2 p^(1-2k)] K_k(t,p)^2.

For k=1, the gluing multiplier is 2/p. At momenta of order 1/t, it costs
another factor t. The three-dimensional interface scale t^3 alone misses
this factor, producing the actual critical power t^4. In general the
inverse multiplier contributes t^(2k-1), giving t^(2k+2) together with the
interface scale. This matches the improved polynomial exponent exactly.

This is a check in a specified free-field mode kernel, not an asserted
formula for the Yang–Mills slab measure. It demonstrates why a geometric
interface-volume count cannot establish the desired bound by itself. For
Yang–Mills one would need a controlled gluing operator on the relevant
insertions, including its low-energy behavior, before estimating its cost.

### 10.4 Outcome of this attempt

The time-difference estimate is a positive, unconditional consequence of
the existing polynomial word bound. On a suitable total family it makes
arbitrarily high polynomial exponents available, one family for each fixed
order k. It does not provide a common operator-norm bound or one fixed
family with uniform constants for every k.

The attempted gluing closure fails in the explicit control because the
inverse gluing factor restores the lost powers. No estimate for the actual
Yang–Mills gluing operator has been proved here. Its physical, infrared
control remains the substantive missing step; the generic probability and
finite-difference manipulations do not supply it.

Validation: analytic maximum and spectral-calculus argument for section
10.1; exact rational formula and asymptotic limit for the gapless difference
state; exact mode-by-mode gluing identity. SymPy checked those identities,
the coefficient 64 exp(-2), the strong-convexity example's normalization,
and the gamma varentropy constant. No Yang–Mills mass-gap proof or additional
Lean verification is claimed.
