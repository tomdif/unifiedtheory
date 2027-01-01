# Compact-group heat flow: a route to test, not a mass-gap proof

Date: 2026-11-14. Status: an analytic reduction on finite products of SU(2),
with an explicit unproved uniform curvature estimate. No new Lean proof,
continuum limit, or physical mass-gap bound is claimed.

The heat-flow branch reached an impasse after the three follow-up audits
below. The user subsequently resumed the goal; the latest section tests
the stronger requirement of uniformity under arbitrary partial pinning.
The full actual posterior or observable-weighted estimate remains
unproved. No physical Yang--Mills mass gap is established.

## Why reconsider this route?

The open research [literature scan, PR 16](https://github.com/rohanarun/yang-mills-mass-gap-auto-research/pull/16)
at `d54e888e9eb2c199dc11c92c040eceaa9751a173` reports that it did not find a
compact-manifold formulation of the multiscale curvature method. Checking
the primary source reveals a relevant formulation: Section 3.6, Theorem
3.20 of Bauerschmidt, Bodineau, and Dagallier,
[*Stochastic dynamics and the Polchinski equation: an introduction*](https://arxiv.org/html/2307.07619).
It allows a Riemannian state space and negative curvature bounds, subject
to a terminal convergence assumption and a finite integral criterion.

This removes an apparent formulation obstacle. It does not supply any
Yang–Mills curvature bound. Below is a direct fixed-metric compact-group
specialization, with the terminal condition checked explicitly. No claim
of novelty is made.

## The exact finite-volume interpolation

Let M=SU(2)^N with the product unit-three-sphere metric and normalized Haar
measure h. Then Ric=2g. Let S be a smooth gauge-invariant action; the bare
finite-volume Wilson action is one example. Define

    f_0 = exp(-S),            Z = integral f_0 dh > 0,
    P_t = exp(t Delta_g/2),
    f_t = P_t f_0,            V_t = -log f_t,
    d nu_t = (f_t/Z) dh,
    Q_t F = P_t(f_0 F)/f_t.

The parameter t is an auxiliary smoothing parameter, not physical
imaginary time. P_t here is not the Wilson transfer operator.

Compactness and strict positivity make these expressions well defined.
Direct differentiation gives

    partial_t V_t = (1/2) Delta V_t - (1/2)|grad V_t|^2,
    partial_t Q_t F = L_t Q_t F,
    L_t = (1/2) Delta - grad V_t . grad,
    integral Q_t F d nu_t = integral F d nu_0.

For s<=t the Markov propagator is

    Q_(s,t) F = P_(t-s)(f_s F)/f_t.

Left and right multiplication are isometries of each SU(2) link. A lattice
gauge transformation acts by such multiplications on the product, so P_t
commutes with it. Gauge invariance of f_0 therefore implies gauge invariance
of f_t and of Q_t F for invariant F. No gauge-fixing chart is used.

At every fixed finite N, heat flow on the connected compact product gives

    f_t -> Z,
    P_t(f_0 F) -> integral f_0 F dh,

uniformly for smooth F. Thus Q_t F converges uniformly to integral F d nu_0,
and nu_t converges to Haar measure. This verifies the terminal convergence
condition for this particular finite-volume interpolation. It does not
give a convergence rate uniform in N.

## Direct entropy calculation and the margin required

Suppose a real, locally integrable function kappa(t) satisfies, as quadratic
forms at every configuration,

    Hess_g V_t + (1/2) Ric_g >= kappa(t) g.

Write Lambda(t)=integral_0^t kappa(s)ds. For smooth strictly positive F,
set F_t=Q_t F and I(t)=integral |grad sqrt(F_t)|^2 d nu_t. The heat equation,
the dual evolution of nu_t, and the Bochner identity give

    d/dt Ent_(nu_t)(F_t) = -2 I(t),
    I'(t) <= -2 kappa(t) I(t).

Integrating these inequalities and using terminal convergence proves

    Ent_(nu_0)(F) <= 2 J integral |grad sqrt(F)|^2 d nu_0,
    J = integral_0^infinity exp(-2 Lambda(t))dt,

when J is finite. Standard approximation extends this to the usual
nonnegative Sobolev test functions.

A sufficient, explicitly quantitative condition is:

    kappa(t) >= -K(t) for 0<=t<=T,   K(t)>=0,
    B = integral_0^T K(t)dt < infinity,
    kappa(t) >= r>0 for t>=T.

Then

    J <= exp(2B) [T + 1/(2r)],
    gamma := 1/J >= exp(-2B) / [T + 1/(2r)].

Thus a finite interval of negative curvature is allowed. For a bound
uniform in volume, B,T,r must be controlled independently of N. Merely
proving these quantities finite at each N does not suffice. Uniformity
along a continuum coupling trajectory is another requirement.

The factor normalization can be checked at S=0: V_t is constant,
kappa=1, J=1/2, yielding the Ricci-based sphere-product entropy inequality.

## The full posterior covariance appears explicitly

Let k_t(x,y) be the single-link heat kernel with respect to Haar measure and

    K_t(x,y) = product_(e=1 to N) k_t(x_e,y_e).

For each t>0 and complete output configuration x, define the actual
posterior measure

    d pi_(t,x)(y) = K_t(x,y) exp(-S(y)) dh(y) / f_t(x).

Let a_(t,x)(y)=grad_x log K_t(x,y), a vector in T_x M. Differentiation along
geodesics at x, followed by polarization, gives the tensor identity

    Hess V_t(x)
      = - E_pi[Hess_x log K_t(x,Y)]
        - Cov_pi[a_(t,x)(Y)].

The first term is block diagonal in link coordinates before expectation.
The second includes every cross-link posterior covariance; it is not a
covariance under independent link noise after the Wilson input is included.

Define single-link quantities

    ell(t) = sup_(x,y) lambda_max(Hess_x log k_t(x,y)),
    s(t) = sup_(x,y) |grad_x log k_t(x,y)|,
    Sigma_(t,x) = Cov_pi[a_(t,x)(Y)].

They are finite for each t>0. One obtains

    Hess V_t + (1/2)Ric
      >= [1 - ell(t) - sup_x ||Sigma_(t,x)||_op] g.

Therefore one concrete sufficient late-time target is

    sup_x ||Sigma_(t,x)||_op <= 1 - ell(t) - r,
    t>=T, r>0,

with T and r independent of volume, together with a uniform early-time
integrated lower-curvature bound. The operator norm, rather than an
absolute row sum, is the relevant quantity. An unweighted average of
Sigma over x cannot replace the all-configuration bound in this argument.

The elementary bound is only

    ||Sigma_(t,x)||_op <= E_pi |a|^2 <= N s(t)^2.

At fixed N, convergence of the single-link heat kernel to 1 in C^2 makes
ell(t) and s(t) tend to zero. Hence it eventually yields kappa>=1/2. Together
with smoothness near t=0, this recovers a finite-volume entropy inequality.
It does not produce a uniform onset time: the displayed bound retains N.
Replacing N s(t)^2 by a sufficiently small volume-independent bound is
unproved for the required Yang–Mills regime.

## Exact test of whether compact heat smoothing alone supplies uniformity

The gauge-invariant shared-sign construction in
[PR 12's control record](https://github.com/rohanarun/yang-mills-mass-gap-auto-research/blob/ac461fb132186393e184fb99aaf57773e5ced88a/auto-research/negative-results/2026-11-13-T03-averaged-curvature-gap/README.md)
can be adapted to this heat flow. The following calculation tests the
uniformity requirement for the present interpolation; it is not a Wilson
law or a counterexample to Yang–Mills.

Choose n edge-disjoint plaquettes, with normalized real traces W_j, and
0<b<1. Relative to product Haar, set

    f_0 = (1/2) product_j (1+b W_j)
            + (1/2) product_j (1-b W_j).

This is smooth, strictly positive, normalized, and gauge invariant. Each
W_j satisfies Delta W_j=-12 W_j in the unit-sphere product metric: it is
a linear sphere coordinate in each of four distinct links, each contributing
-3 W_j. Disjoint link supports make heat convolution factor on each product.
Therefore the heat evolution is exact:

    f_t = (1/2) product_j (1+b_t W_j)
            + (1/2) product_j (1-b_t W_j),
    b_t = b exp(-6t).

There are configurations with every W_j=0. At such a configuration,
f_t=1, grad f_t=0, and |grad W_j|^2=4, with mutually orthogonal gradients.
The vector v=(sum_j grad W_j)/(2 sqrt(n)) is unit and gauge horizontal.
Expanding the products to second order gives

    Hess V_t(v,v) = -4(n-1)b_t^2,
    [Hess V_t + (1/2)Ric](v,v) = 1-4(n-1)b^2 exp(-12t).

Thus no common finite time T makes the curvature uniformly positive in n.
For a prescribed 0<r<1, a lower bound kappa(t)>=r for all t>=T_n requires,
whenever the logarithm is positive,

    T_n >= (1/12) log(4(n-1)b^2/(1-r)).

The obstruction persists in a gauge-horizontal direction. It is not a
coordinate singularity or an unremoved gauge direction.

There is also a direct variational test. Haar moments are E W=E W^3=0 and
E W^2=1/4. Under f_t, distinct W_i,W_j have covariance b_t^2/16. Testing
the auxiliary Poincare quotient with sum_j W_j gives

    lambda_aux(n,t) <= 48/[4+(n-1)b^2 exp(-12t)].

At every fixed finite smoothing time this tends to zero with n. The
geometric flow and its finite-volume convergence are therefore insufficient
by themselves. A successful Wilson application must use information that
excludes such coherent posterior fluctuations for its actual local law.
This example's logarithmic action is nonlocal; it does not preclude such
an application.

## What about the linear gauge-fixed route?

A separate exact calculation shows why bare global convexity on a linear
connection space cannot simply be assumed. Use orthonormal SU(2) generators
with [T_1,T_2]=c T_3, c>0 (c records the metric convention). On a unit-volume
periodic box take constant

    A_1=x T_1,  A_2=y T_2,  A_3=A_4=0.

With action normalization S=(1/(2g^2)) sum_(mu<nu) integral |F_(mu,nu)|^2,
the restriction is S(x,y)=c^2 x^2 y^2/(2g^2). At x=y=R its Hessian is

    (c^2 R^2/g^2) [[1,2],[2,1]].

The unit direction (delta A_1,delta A_2)=(T_1,-T_2)/sqrt(2) has curvature
-c^2 R^2/g^2. It satisfies the linear divergence gauge and is orthogonal to
infinitesimal gauge directions: derivatives integrate to zero on the torus,
and [A_1,delta A_1]=[A_2,delta A_2]=0. Thus this negative direction is not
removed by simply projecting onto the gauge-horizontal tangent space.
Adding or subtracting a fixed quadratic reference does not bound it below
uniformly as R grows.

This calculation does not exclude the multiscale theorem: its hypothesis
concerns renormalized potentials at positive scales. In particular a
failure at t=0 alone is not a proof that every positive-scale bound fails.
Nor is the linear-field calculation a statement about the bounded Hessian
of a compact-link action. It is a limitation of a direct bare-convexity
argument in unrestricted linear coordinates.

## Can a rapidly growing metric supply the missing curvature?

For a spatially constant metric rescaling g_t=c(t)g, c(t)>0, c(0)=1, define
tau(t)=integral_0^t ds/c(s). The corresponding heat flow is just the fixed
metric flow at time tau(t). If kappa_base(tau) is its curvature bound, the
time-dependent criterion has

    kappa_scaled(t) = [kappa_base(tau(t)) + c'(t)/2]/c(t),
    Lambda_scaled(t) = Lambda_base(tau(t)) + (1/2)log c(t).

The apparently beneficial metric derivative cancels in the entropy bound:

    integral exp(-2 Lambda_scaled(t))dt
      = integral_0^(tau(infinity)) exp(-2 Lambda_base(tau))d tau.

If tau(infinity)=infinity, the bound is unchanged. If tau(infinity) is
finite, the terminal mean condition generally fails: the fixed-metric heat
flow has run for only a finite amount of time. Thus this simple choice of
an expanding metric cannot manufacture a gap. This argument concerns
scalar metric rescalings, not all possible configuration-dependent metrics.

## Relation to the actual mass-gap objective

The Wilson transfer code has a different exact identity:

    Var_(ground)(f) - Var_(ground)(P f)
      = E_(ground)[Var_(row_u)(f)],

in `WilsonPhysicalVariance.mean_rowVariance_eq_loss`. It proves ordinary
contraction, not a uniform positive fraction of variance lost. The existing
`WilsonCollectiveGram.slab_contraction` retains both a Gram bound and a
coercivity hypothesis. The strong-coupling transfer theorem is strict only
for beta<1/36. None is discharged by the compact heat-flow construction.

The entropy inequality above concerns auxiliary diffusion on configuration
space. A successful uniform estimate would still need a justified bridge
to Euclidean correlation decay or to the original transfer operator, and
then estimates surviving the continuum scaling. It is not the physical
heat-signal estimate from `TimeDoublingAttempt.md`.

Current result: the manifold formulation exists, its terminal condition
can be verified at finite compact volume, and its exact Wilson-posterior
input is explicit. No volume-independent integrated curvature estimate,
continuum physical gap, or new formal verification has been obtained.

Validation: direct heat-equation, covariance, and entropy calculations;
primary-source inspection of the Riemannian theorem; SymPy verification of
the constant-field Hessian, its negative horizontal direction, and the
scalar-metric change-of-variable cancellation. The shared-sign curvature
formula follows from the all-n product expansion; SymPy checked n=2,3,4,5
as diagnostics and simplified the exact variational quotient. The general
analytic derivation has not received independent review.

## Follow-up: testing cancellation by gauge symmetry

The next attempt used the actual input law's gauge symmetry to try to
remove long-range posterior score covariance. The symmetry identities
below are exact, but they do not establish the required uniform bound.

### Conditioning changes which symmetry is available

Write mu for the normalized Wilson law and G_v for the product of site
gauge groups. The product heat kernel obeys

    K_tau(g x, g y)=K_tau(x,y).

For the posterior pi_(tau,x)(dy) proportional to K_tau(x,y)mu(dy), this gives

    pi_(tau,g x)=g_* pi_(tau,x).

It does not give invariance of pi_(tau,x) under arbitrary transformations
of y while x is held fixed. Thus a vanishing bare open-link moment cannot
simply be inserted into the conditioned covariance formula. In the local
Lean source, `WilsonGaugeProbeObstruction.mixed_moment_zero` and
`covariance_zero` concern the unconditioned interacting Wilson law; their
measure is not the heat posterior.

One can restore invariance by replacing the kernel with its gauge average:

    Kbar_tau(x,y)=integral_(g in G_v) K_tau(x,g y)dg.

Gauge invariance of mu implies that this leaves f_tau(x)/Z unchanged.
Kbar is gauge invariant in y, and also in x. On gauge-invariant observables
the resulting Q_tau agrees with the original Q_tau. Nevertheless it does
not remove a covariance term from Hess V_tau.

To see this, condition on y and weight g proportionally to K_tau(x,g y).
Let a_g=grad_x log K_tau(x,g y), and let gamma_y denote this conditional
law of g. Then

    grad_x log Kbar_tau = E_(gamma_y) a_g,
    Hess_x log Kbar_tau
      = E_(gamma_y) Hess_x log K_tau(x,g y) + Cov_(gamma_y)(a_g).

Let pibar be the posterior on y associated with Kbar. Total covariance
gives

    Cov_(joint g,y)(a_g)
      = E_(pibar) Cov_(gamma_y)(a_g)
        + Cov_(pibar)(E_(gamma_y) a_g).

After the change of variable z=g y, the joint law of z is the original
posterior pi_(tau,x). Substitution into the Hessian formula reproduces
exactly the original Hess V_tau. Covariance removed from the averaged
score reappears inside Hess log Kbar. The score of the averaged kernel is
also no longer a local single-link probe.

This rules out a symmetry-only cancellation in this representation. It
does not exclude a different, quantitatively controlled quotient-space
argument or improved estimates using the Wilson action.

### Exact effect of smoothing on actual Wilson correlations

Let A and B be smooth observables depending on disjoint sets of links,
and suppose

    Delta A=-lambda_A A,    Delta B=-lambda_B B.

Their gradients have disjoint link supports, so

    Delta(AB)=-(lambda_A+lambda_B)AB.

For nu_tau=mu P_tau, self-adjointness of heat flow relative to Haar gives
E_(nu_tau) F=E_mu P_tau F. Therefore

    Cov_(nu_tau)(A,B)
      = exp(-(lambda_A+lambda_B)tau/2) Cov_mu(A,B).

This holds for the actual finite-volume Wilson law, at every coupling;
indeed it holds for any input probability measure. No factorization of
the input law has been assumed.

For a nondegenerate fundamental SU(2) plaquette with four distinct links,
W_p is a linear coordinate on S^3 when any single link varies with the
others fixed. The sphere Laplacian contributes -3 W_p for each link,
including inverse orientations, so Delta W_p=-12 W_p. Thus for
edge-disjoint plaquettes p,q,

    Cov_(nu_tau)(W_p,W_q)=exp(-12 tau) Cov_mu(W_p,W_q).

At any fixed finite noise time tau, the multiplier is independent of the
plaquettes' separation. Consequently noise does not change the spatial
exponential decay exponent of this correlation, when that exponent is
defined. In particular it cannot turn a nonzero power-law tail into an
exponential tail. The statement concerns these correlations, not an
identification of a physical Hamiltonian for the smoothed measure.

This is also an exact diagnostic against a naive truncation in the small
heat-kernel amplitude: closed-loop correlations of the original law
survive. Dropping them because bare open-link moments vanish would miss
the original Wilson dynamics. No volume-uniform expansion remainder has
been proved here.

### A necessary condition on any proposed uniform auxiliary gap

Choose n edge-disjoint plaquettes and set A=sum_j W_j. Then P_tau A equals
exp(-6 tau)A. Conditional variance for the heat-noise channel yields

    Var_(nu_tau)(A)
      = exp(-12 tau) Var_mu(A)
        + E_mu[P_tau(A^2)-(P_tau A)^2]
      >= exp(-12 tau) Var_mu(A).

Meanwhile disjointness and the sphere-gradient identity give

    integral |grad A|^2 d nu_tau
      = 4 sum_j E_(nu_tau)(1-W_j^2) <= 4n.

Whenever Var_mu(A)>0, the auxiliary Poincare constant therefore satisfies

    lambda_aux(n,tau) <= 4n exp(12 tau)/Var_mu(A).

A uniform positive lambda_aux at one fixed tau would in particular bound
Var_mu(A)/n uniformly. No sign assumption on individual covariances is
needed. Conversely, a uniform susceptibility bound for these plaquettes
alone would not prove a mass gap or a uniform bound for every observable.

Outcome: gauge covariance, gauge averaging, and the exact noise channel
do not discharge the full posterior covariance estimate. The finite-volume
identities above are direct analytic calculations. They are not a new
uniform Yang–Mills estimate, a proof of physical gaplessness, or a new Lean
verification. This attempt has not advanced the required gap bound.

## Follow-up: local Wilson forces and the weighted-curvature obstacle

This calculation uses the actual local Wilson action, rather than only
gauge invariance or compactness. It supplies an averaged estimate but does
not close the entropy inequality. All constants below use the unit-S^3
metric and S=beta sum_p(1-W_p), beta>=0. Plaquettes have four distinct
links, and each link belongs to at most six plaquettes in four dimensions.
Other action normalizations change the constant.

Choose the global orthonormal frame D_i of left-invariant vector fields
on the product group, with i indexing a link and a Lie algebra component.
These fields have zero Haar divergence and commute with the product heat
semigroup. Write s_i=D_i S. For a constant coefficient vector v, D_v=sum_i
v_i D_i has geodesic integral curves, so D_v^2 S=Hess S(v,v).

### A volume-independent averaged force bound

Haar integration by parts gives the exact identities

    E_mu s_i=0,
    E_mu(s_i s_j)=E_mu(D_i D_j S).

The last matrix is symmetric after expectation; equivalently it is the
expectation of the Hessian in this frame. If the links indexed by i,j do
not share a plaquette and are distinct, D_i D_j S vanishes identically.
Thus this particular force covariance is finite range, even though
generic gauge-invariant observable covariances need not be finite range.

For completeness, along a product geodesic the second derivative of a
normalized plaquette trace satisfies

    |D_v^2 W_p| <= (sum_(e in p) |v_e|)^2
                 <= 4 sum_(e in p) |v_e|^2.

The first inequality follows by differentiating the four unit-quaternion
factors twice and using multiplicativity of quaternion norm, including
inverse orientations. Summing plaquettes and using the incidence bound
gives

    |Hess S(v,v)| <= 24 beta |v|^2,
    0 <= Cov_mu(s) = E_mu Hess S <= 24 beta I.

There is no volume factor here. This is a bound on action derivatives,
not a Poincare inequality for arbitrary physical observables.

### What conditioning preserves

Let Y have law mu and X, conditional on Y, have density K_tau(X,Y).
Then X has law nu_tau, and Y given X=x has the full posterior pi_(tau,x).
Total covariance now proves

    E_(nu_tau) Cov_(pi_(tau,x))(s(Y)) <= Cov_mu(s) <= 24 beta I.

The bound holds at every auxiliary time, but is averaged over the complete
output configuration x. It concerns input force s, distinct from the
output heat-kernel score a used earlier. To relate it correctly to the
renormalized Hessian, commute D_v through P_tau and differentiate twice:

    D_v V_tau(x) = E_pi D_v S,
    Hess V_tau(x)(v,v)
      = E_pi Hess S(Y)(v,v) - Var_pi(D_v S).

Directions at Y and x are compared in the fixed left-invariant frame.
Polarization gives the matrix identity. Combining it with total
covariance yields

    E_(nu_tau) Hess V_tau
      = Cov_(nu_tau)(E_pi s)
      = E_(nu_tau)[(D V_tau)(D V_tau)^T],
    0 <= E_(nu_tau) Hess V_tau <= 24 beta I.

In particular, an unweighted average of the renormalized Hessian is
nonnegative. This does not give a pointwise lower curvature bound, or a
bound after multiplying by the observable-dependent gradient tensor.

### The exact term still needed in the entropy proof

For positive smooth F, put F_tau=Q_tau F, u_tau=log F_tau, and
I(tau)=E_(nu_tau)|grad sqrt(F_tau)|^2. Direct differentiation and the
Bochner identity give, with the present generator normalization,

    I'(tau)
      = -(1/4) E_(nu_tau)[F_tau |Hess u_tau|^2]
        -(1/2) E_(nu_tau)[F_tau (Hess V_tau + Ric/2)
                                      (grad u_tau,grad u_tau)].

The factor F_tau in both integrands is essential. For example it makes
the identity homogeneous under multiplication of F by a positive
constant. The pointwise curvature condition from the
[Riemannian multiscale theorem](https://arxiv.org/html/2307.07619#S3.Thm20)
is sufficient to control the second term, but is not a necessary
condition: an appropriate integrated estimate retaining the nonnegative
Hessian-square term could also work.

Substituting the input-force representation into this identity produces
the adverse term

    E_(nu_tau)[F_tau Cov_pi(s)
                           (grad u_tau,grad u_tau)].

The averaged operator bound above controls constant vectors with no
weight. Here both the positive weight F_tau and the vector grad u_tau
depend on x. It does not follow that this expression is at most
24 beta E_(nu_tau)[F_tau |grad u_tau|^2]. The elementary inference already
fails for a scalar nonnegative random variable Z: E Z<=C does not imply
E[w Z]<=C E w for an arbitrary nonnegative weight w.

This observation is a limitation of that inference, not a counterexample
to an estimate for the actual Wilson law with these specific weights.
Such an estimate would have to be proved using further information about
F_tau, the posterior, or the positive Hessian-square term. None is proved
here. In particular, no uniform early curvature budget, late positive
margin, physical transfer contraction, or continuum mass gap follows
from this calculation. These are analytic identities, not new Lean
verification. The remaining uniform weighted/posterior estimate is still
unresolved.

## Follow-up: testing Hessian-square absorption on a Wilson box

The positive Hessian-square term in the previous section cannot simply
be assumed to absorb the adverse curvature term. Here is an analytic
test using the ordinary SU(2) Wilson action on a four-dimensional unit
box with free boundary, rather than a nonlocal comparison potential.
It shows initial increase of the relative Fisher quantity for a smooth
gauge-invariant test density at sufficiently large beta. It does not
rule out a finite negative-curvature budget followed by contraction.

The general possibility that relative Fisher information increases under
simultaneous heat evolution is also known in Euclidean settings; see
[Wibisono, Example 6](https://arxiv.org/html/2502.05623v2#S3.SS2.SSS2).
That source is not a Yang--Mills estimate. The box calculation below is
derived directly in the current compact-group normalization.

### A gauge-invariant test density and an exact derivative

The box has vertices x in {0,1}^4, its 32 positively oriented edges, and
its 24 square plaquettes. Let

    S_beta(U)=beta sum_p(1-W_p(U)),
    d mu_beta(U)=exp(-S_beta(U))dh(U)/Z_beta.

On the edge (x,m), put z_(x,m)=(-1)^(sum_(n<m) x_n). Multiplication of
each link by this central sign defines a product isometry J. The product
of signs around every plaquette is -1, so

    W_p(JU)=-W_p(U),
    S_beta(JU)=48 beta-S_beta(U).

The probability measure rho_beta=J_*mu_beta has smooth gauge-invariant
density relative to mu_beta

    F_beta(U)=exp(2 S_beta(U)-48 beta).

In particular E_mu F_beta=1; its normalization has not been omitted.
For the product heat channel define

    nu_(beta,tau)=mu_beta P_tau,
    F_(beta,tau)=Q_tau F_beta,
    I_beta(tau)=E_(nu_(beta,tau)) |grad sqrt(F_(beta,tau))|^2.

The measure F_(beta,tau) nu_(beta,tau) is rho_beta P_tau. Thus I_beta is
one quarter of the relative Fisher information of the two evolving
probability measures. At zero noise time, log F_beta=2 S_beta-48 beta.
The exact derivative from the preceding Bochner calculation is

    I_beta(0)=E_(rho_beta)|grad S_beta|^2,
    I_beta'(0)
      =-E_(rho_beta)[|Hess S_beta|^2
                     + Ric(grad S_beta,grad S_beta)
                     + 2 Hess S_beta(grad S_beta,grad S_beta)].

Pulling back through J preserves the first two terms and reverses the
sign of the third. Also each plaquette obeys Delta W_p=-12 W_p, hence
grad Delta S_beta=-12 grad S_beta. Integrating the Bochner identity for
S_beta against mu_beta gives

    E_mu[|Hess S_beta|^2+Ric(grad S_beta,grad S_beta)]
      =12 E_mu|grad S_beta|^2
        + E_mu Hess S_beta(grad S_beta,grad S_beta).

Consequently the exact test reduces to

    I_beta(0)=E_mu |grad S_beta|^2,
    I_beta'(0)=E_mu Hess S_beta(grad S_beta,grad S_beta)
                                -12 E_mu |grad S_beta|^2.             (A)

### Accounting for the gauge directions

Write V=S_beta/beta. Its zero set consists of flat configurations.
Every flat connection on this box is pure gauge: after setting a
spanning tree to identity, the plaquette relations set all remaining
edges to identity. Thus the zero set is the smooth gauge orbit of the
identity connection, of dimension 3(16-1)=45. There is no unidentified
discrete family of minima in this free-boundary box.

At the identity, let d0 be vertex-to-edge incidence and d1 be
edge-to-plaquette incidence. In unit imaginary-quaternion coordinates,

    V(exp A)= (1/2) sum_p |(d1 A)_p|^2 + O(|A|^3).

The Hessian is K=(d1^T d1) tensor I_3. The identity d1 d0=0 accounts for
the infinitesimal gauge directions. Direct finite matrix calculation
gives rank d0=15 and rank d1=17, so ker d1=range d0. Therefore the
45-dimensional kernel is exactly tangent to the critical manifold;
the remaining 51 directions have positive quadratic form. Gauge
transformations act by isometries, so its normal eigenvalues are the
same at every flat configuration. No quotient smoothness assumption
near a singular orbit is needed for this statement in the ambient
product manifold.

For one color, the spectrum of d1^T d1 is

    0 (multiplicity 15), 4 (6), 6 (8), 8 (3).

One can also obtain these multiplicities analytically. The cubical
one-form Laplacian d0 d0^T+d1^T d1 is a tensor sum of the interval
Laplacians. Eigenvalue 2k has multiplicity k binomial(4,k). Its exact
one-form part has multiplicity binomial(4,k), inherited through d0
from the vertex Laplacian, for k>0. Removing that part leaves
(k-1)binomial(4,k) positive eigenvalues of d1^T d1 at 2k, for k=2,3,4.
The 15 exact directions instead have eigenvalue zero for d1^T d1.

Including three colors gives

    Tr K=288,       Tr(K^2)=1728.

The incidence identities, ranks, eigenvalues, and central signs were
checked using exact integer/SymPy matrix arithmetic, not Monte Carlo.
These checks verify the finite combinatorics; the analytic limit below
uses the stated local expansion and compactness.

### Fixed-volume large-beta limit

Use tubular normal coordinates n around the compact flat orbit C.
Uniformly on C, with K restricted to its positive normal subspace,

    V(q,n)=(1/2)<n,K_q n>+O(|n|^3),
    grad V=K_q n+O(|n|^2),
    Hess V=K_q+O(|n|).

After n=z/sqrt(beta), the normal law converges to the centered Gaussian
with covariance K_q^(-1). Polynomial moments needed here converge as
well: in a small fixed tube V is bounded below by c|n|^2, while outside
the tube it has a strictly positive minimum. Gaussian domination in
the tube and exponential suppression outside it justify the limits.
Integration over C supplies only the usual volume/Jacobian factor;
all the traces below are constant on C by gauge isometry.

It follows that

    lim_(beta -> infinity) E_mu|grad S_beta|^2/beta = Tr K,
    lim_(beta -> infinity)
       E_mu Hess S_beta(grad S_beta,grad S_beta)/beta^2 = Tr(K^2).

In the second line the leading Gaussian observable is <z,K^3 z>,
whose expectation is Tr(K^2). Equation (A) now gives

    I_beta(0)/beta -> 288,
    I_beta'(0)/beta^2 -> 1728,
    I_beta'(0)/I_beta(0) = 6 beta + o(beta).

Thus I_beta'(0)>0 for all sufficiently large beta, and smoothness gives
a short positive-noise interval with an increase as well. No explicit
threshold beta or uniform length of that interval is claimed.

### Scope of the failed absorption argument

This is a Wilson measure on an actual four-dimensional finite box and
a legitimate positive gauge-invariant test density. It refutes the
claim that the Hessian-square term automatically makes I'(tau)<=0 for
every such test from the start. A bound I'<=-2 kappa I valid for all
tests at zero noise time would require kappa<=-3 beta+o(beta) here.

It does not refute the multiscale curvature criterion, which expressly
allows negative kappa. It does not estimate the integrated negative
budget, the duration of the initial interval, the later positive
margin, or their volume dependence. Nor does it concern decay in
physical imaginary time or prove a vanishing physical mass gap.
Relative entropy still decreases under this heat channel; its
derivative is -2 I. Initial increase of I causes no contradiction.

Outcome: automatic nonnegative absorption is unavailable even in this
Wilson example. The required uniform weighted estimate through the
remaining scales has not been proved. No new Lean verification or
physical gap estimate was obtained.

## Final audit of this attempt

The third follow-up rechecked the actual transfer statements rather
than introducing another conditional sufficient criterion:

- `WilsonPhysicalVariance.mean_rowVariance_eq_loss` identifies exact
  physical variance loss and proves it nonnegative, without the needed
  uniform strictly positive fraction of the starting variance.
- `WilsonCollectiveGram.slab_contraction` still assumes both `hrow`
  (uniform Gram control) and `hcoerce` (coercive response).
- `WilsonStrongCouplingTransferGap.spectral_ratio_lt_one` provides its
  strict volume-independent contraction only for the local Lean coupling
  b<1/36. Its action is b sum(2-Re tr U_p), so the normalized Wilson
  coupling used in this note is beta=2b; see the later normalization audit.
- `WilsonSlabSpectralRatio.finite_energy_lower` has the explicit lower
  bound exp(-24 b card(SpatialVertex n))/a in that local coupling. At
  fixed b>0 and a>0
  this tends to zero with spatial volume; it is not a uniform gap proof.
- `WilsonVacuumCompression.transfer_of_excited_bound` retains the
  strict compressed-operator estimate as hypothesis `hq`.

The research repository's main head and open PR heads 10--16 were
fetched again and matched the previously examined revisions. No new
estimate was available there. No running verification process or
external computation remained to await.

The actual unresolved task is a uniform quantitative control of the
interacting conditional law, sufficient for physical contraction and
the required continuum scaling. The present heat-flow approach has
not proved its uniform integrated curvature budget or later positive
margin, nor the physical bridge. The force identities and the finite
Wilson-box diagnostic do not replace those requirements.

This is an impasse of the current attempt. Further progress requires
a new mechanism establishing such a bound or additional rigorous
input. No claim of an unsurpassable mathematical obstruction, a
completed continuum construction, or a mass-gap proof is made.

## Resumed attempt: an obstruction to arbitrary partial pinning

The direct finite-block route had already been audited without closing
the reference-coupling estimate. A further source check found
[Rajabu's version 2.2 preprint](https://www.academia.edu/179796640/Explicit_strong_coupling_mass_gap_and_a_robust_landing_interface_for_four_dimensional_SU_2_lattice_Yang_Mills_theory),
which reports larger strong-coupling windows but explicitly leaves
intermediate couplings and actual blocked actions uncontrolled. Its
warning about pinning suggests a sharper diagnostic. The claimed new
strong-coupling certificates have not been independently verified here
or imported into Lean.

Below the pinning reduction is derived directly, using the original
[Frohlich--Simon--Spencer infrared bound](https://math.caltech.edu/SimonPapers/65.pdf),
Theorem 2.3, as the external mathematical input. The original PDF's
Hamiltonian convention and Theorem 3.1 were checked visually on printed
pages 81 and 85. The local copy is `tmp/pdfs/fss1976-infrared.pdf`.
The result excludes one stronger strategy, not the physical mass gap.

### Exact Wilson reduction after fixing spatial links

Use the periodic lattice Z_T times (Z_L)^3 with even L,T>=4. Set
N=L^3 and take unit-S^3 metrics on all SU(2) links. Our convention is

    S_beta(U)=beta sum_p(1-Re tr(U_p)/2).

Pin every spatial link U_i(t,x), i=1,2,3, to the identity, leaving the
temporal links q_t(x)=U_0(t,x) free. Every purely spatial plaquette is
identity. A temporal-spatial plaquette becomes

    q_t(x) q_t(x+e_i)^(-1),
    Re[q_t(x) q_t(x+e_i)^(-1)]=q_t(x) dot q_t(x+e_i),

where the last equality uses unit-quaternion coordinates in R^4.
Consequently the canonical conditional density factors exactly as

    product_(t=0 to T-1) Z_(L,beta)^(-1)
      exp(beta sum_(x,i=1,2,3) q_t(x) dot q_t(x+e_i))
      product_x dh(q_t(x)).

These are independent three-dimensional periodic O(4) spin models,
with each unoriented spatial bond counted once. Fixing links is an
intervention on the conditional specification, not a gauge fixing of
the unpinned Wilson measure. In finite volume the conditional is defined
by its continuous positive density, so no conditioning on a positive-
probability event is assumed.

The pinned input matches the fundamental SU(2) Wilson normalization.
The upstream `YM/Gauge/MatrixGroup.lean` defines price as one minus the
normalized real trace, and `YM/Wilson/Law.lean` counts each positive-axis
face once. No identification of a generated effective action with this
bare Wilson action is made.

### The infrared estimate in this convention

For one spin layer put M=N^(-1) sum_x q(x) and r_L=E|M|^2. Let

    lambda(k)=2 sum_(i=1 to 3)(1-cos k_i),
    G_L=(1/N) sum_(k!=0) 1/lambda(k),

with discrete momenta k_i in (2pi/L)Z modulo 2pi. The finite-torus
infrared bound, applied componentwise, gives for normalized Fourier
modes qhat(k)=N^(-1/2)sum_x exp(-ik.x)q(x), k!=0,

    E|qhat(k)|^2 <= 4/[beta lambda(k)].

Parseval and |q(x)|=1 therefore imply

    r_L >= c_L := 1-4G_L/beta.                              (B)

Here G_L tends to

    G_3(0)=(2pi)^(-3) integral_[-pi,pi]^3
                    [2 sum_i(1-cos k_i)]^(-1) dk.

It is finite in dimension three. Thus c_L has a strictly positive
limit when beta>4G_3(0). The quoted threshold is approximately 1.010924;
the exact integral defines the threshold, not that decimal. In the
source's Theorem 3.1 notation, I(3)=2G_3(0) and J=beta.

### A test that is gauge invariant before restriction

A magnetization component would already obstruct an inequality for all
functions, but is not gauge invariant. The following construction avoids
that limitation.

For each spatial site x choose a path from the spatial origin to x in
each time slice, with transport R_t(x). Define on the original link space

    Q_t(x)=R_t(x) U_0(t,x) R_(t+1)(x)^(-1),
    M_t(U)=(1/N)sum_x Q_t(x),
    F(U)=Re[M_0(U) M_1(U) ... M_(T-1)(U)].

Time indices are periodic. The averages M_t are quaternions, not
necessarily unit quaternions; their multiplication and real part are
well defined. Under an arbitrary gauge transformation,

    Q_t(x) -> g(t,0) Q_t(x) g(t+1,0)^(-1).

The product in F transforms by conjugation, proving that F is a smooth
gauge-invariant observable on the original finite lattice. After pinning
the spatial links, R_t(x)=1, so it reduces to the product of layer
magnetizations. It is a global observable built from closed winding
loops, not a claimed fixed-support local field in an infinite-volume
limit.

### Exact variance and Dirichlet energy of the restricted test

Each independent layer is O(4) invariant. For components a,b,

    E M_t=0,     E[(M_t)_a(M_t)_b]=(r_L/4) delta_ab.

Quaternion norm is multiplicative. Integrating one layer first and
then the remaining independent layers gives

    E F=0,       Var(F)=r_L^T/4.

For a derivative in q_t(x), cyclically move this factor to the front
inside the real part and let B_t be the product of the other layer
magnetizations in that cyclic order. Then

    |grad_(q_t(x)) F|^2
      = (1/N^2)(|B_t|^2-[Re(q_t(x)B_t)]^2).

B_t is independent of layer t. The one-site marginal q_t(x) is uniform
on S^3, even though sites in the same layer interact. Its second moment
therefore gives

    E|grad_(q_t(x)) F|^2=(3/(4N^2)) r_L^(T-1),
    E sum_(t,x)|grad_(q_t(x)) F|^2=(3T/(4N)) r_L^(T-1).

Only unpinned directions enter this conditional Dirichlet form. For
r_L>0 the Rayleigh quotient is exactly

    Dir(F)/Var(F)=3T/(N r_L).

In particular, if lambda_cond denotes any Poincare lower bound for the
pinned measure, even restricted to restrictions of original smooth
gauge-invariant functions, (B) proves whenever c_L>0 that

    lambda_cond <= 3T/[L^3 c_L].                           (C)

Taking T=L and beta>4G_3(0) gives an upper bound tending to zero like
L^(-2). Both the variance and the energy of this particular test may
become small; their ratio, which is what the inequality tests, is (C).

Thus a positive Poincare constant uniform in volume and in arbitrary
partial link pinnings cannot hold in this coupling range, even for
these gauge-invariant tests. A claim uniform for almost every pinned
configuration would not avoid the conclusion: at each finite volume
the variance and energy of the fixed smooth test depend continuously
on the pinned links, and the exterior marginal has full support.
A constant uniform outside a null set would extend to the identity
pinning by continuity.

### What this excludes, and what remains open

This refutes an arbitrary-pinning-stable conditional Poincare strategy
for the bare Wilson law above the stated threshold. It also prevents
using such an inequality as an unproved intermediate strengthening.
Gauge invariance of the tests alone does not repair that strengthening.

The result does not assert failure of the unpinned physical transfer
gap, the isotropic heat-posterior estimate, an averaged conditional
estimate, or the selected blocked law with its generated interactions.
None of those is identified with the pinned spin measure here. In
particular bar>1 alone does not imply bar>4G_3(0), and no blanket
statement about every reference coupling is justified.

The next viable estimate must be tailored to the actual conditional
law needed by the proof, without silently extending it to all partial
pinnings. This calculation supplies no positive continuum mass or
new contraction estimate for that actual law.

Validation: `tmp/ym-pinned-wilson-check.py` checks finite quaternion
factorization, the full gauge-invariant path construction, and the
directional gradient formula on a 4^4 lattice. Action factorization
agreed exactly in the run, gauge invariance differed by 1.36e-19, and
the largest finite-difference squared-gradient discrepancy was
9.46e-20. These are floating-point algebra checks, not Wilson sampling
or verification of the infrared theorem. The argument above is analytic
and uses that published theorem; it is not a new Lean verification.

## Unpinned Wilson law: a quantitative bridge to physical-time decay

The pinning obstruction does not prevent a Poincare inequality on the
unpinned law. This section makes the implication from that inequality
to physical-time decay explicit for the bare Wilson action. The weak-
coupling inequality needed along the continuum trajectory remains open.
The method is standard in spirit; compare
[Shen--Zhu--Zhu, Corollary 4.11](https://arxiv.org/pdf/2204.12737), whose
proof combines functional inequalities with local derivative bounds.
Their strong-coupling hypothesis is not extended here by citation.
The later section "A square-root bridge using the nonnegative Hodge
operator" improves the rate derived here and weakens its sufficient
cutoff-scaling requirement.

### Coupling and clock conventions

Continue to use beta for S=beta sum_p(1-Re tr(U_p)/2), and unit-S^3
metrics. The local Lean files instead use a parameter b in

    S_local=b sum_p(2-Re tr(U_p)),    beta=2b.

This follows from `WilsonParallelKernel.stateAction` and
`WilsonSingleLinkStaples.character_re`, which says character.re=2q.re.
The existing Lean threshold b<1/36 is therefore beta<1/18 in the
present convention. Numeric thresholds must not be compared without
this factor. The upstream normalized price uses the present convention
for the fundamental SU(2) representation.

Use a separate Langevin time s and semigroup R_s with generator

    L=Delta-grad S dot grad,
    d mu=Z^(-1) exp(-S) dh.

This is neither physical time nor the earlier independent heat-noise
time tau. Its invariant Dirichlet form is E_mu sum_e|grad_e F|^2.

### A conditional implication needing only the invariant sector

Assume that for all rectangular periodic lattices under consideration
and all smooth gauge-invariant real F,

    Var_mu(F) <= (1/alpha) E_mu sum_e |grad_e F|^2,    alpha>0,       (D)

with the same alpha at fixed beta. No uniformity under partial pinning
is assumed. Since gauge transformations are product isometries and S is
invariant, L preserves gauge-invariant functions. Thus (D) gives

    ||R_s F-E_mu F||_2 <= exp(-alpha s)||F-E_mu F||_2

on that sector. We next use the verified locality of this specific S.

Let n_(ef) count plaquettes containing distinct links e,f, and define
the graph distance d(e,f) by adjacency of links sharing a plaquette.
Each link belongs to at most six plaquettes, so sum_(f!=e)n_(ef)<=18.
With all other links fixed W_p is a height function on unit S^3.
Mixed derivatives on distinct links differentiate separate quaternion
factors. These give pointwise block bounds

    ||Hess_(ee) S|| <=6 beta,
    ||Hess_(ef) S|| <=beta n_(ef)   (e!=f).

For f_s=R_s F, the covariant gradient equation and the Kato inequality,
dropping the favorable Ricci term, give the comparison

    a_e(s) <= sum_f [exp(sB)]_(ef) a_f(0),
    a_e(s)=||grad_e f_s||_infinity,
    B_(ee)=6 beta,   B_(ef)=beta n_(ef) (e!=f).                    (E)

To justify (E), the product connection preserves the edge tangent
bundles. Their gradient equations have the diagonal Ricci term and
the Hessian blocks displayed above. Taking each block norm gives
(partial_s-L)|grad_e f_s| <= sum_f B_(ef)|grad_f f_s|.
One may regularize the norm at zero, use the scalar parabolic maximum
principle against the spatially constant supersolution exp(sB)a(0),
and then remove the regularization. No connection coefficients are
discarded: they are included in the covariant equation and Kato step.

For eta>0 set b_eta=beta(6+18 exp(eta)). Positivity, the triangle
inequality for d, and the power series for exp(sB) imply

    sup_e sum_f exp(eta d(e,f))[exp(sB)]_(ef) <= exp(b_eta s).

Indeed the corresponding row bound for B is b_eta and the weighted
row bound is submultiplicative. This estimate holds independently of
the number of links. For a local function define

    D(F)=sum_e ||grad_e F||_infinity.

If F,G have disjoint link supports at graph distance r, stationarity
and integration by parts give the exact covariance decomposition

    Cov_mu(F,G)=Cov_mu(R_s F,G)
                  + integral_0^s E_mu[grad R_v F dot grad G]dv.

The first term is bounded using (D); (E) bounds the second. For beta>0,

    |Cov_mu(F,G)| <= D(F)D(G)
       [exp(-alpha s)/alpha
          + exp(-eta r)(exp(b_eta s)-1)/b_eta].                  (F)

Choosing s=eta r/(alpha+b_eta) therefore proves

    |Cov_mu(F,G)| <= (1/alpha+1/b_eta) D(F)D(G) exp(-m_lat r),
    m_lat=alpha eta/[alpha+beta(6+18 exp(eta))].                (G)

Only (D) is an unproved input in this bare-action implication outside
the regimes where alpha is independently known. Bounds on the bare
action, the gradient comparison, and the covariance decomposition do
not assume a physical mass gap or arbitrary-boundary mixing.

### Why this controls the physical transfer

For time-zero spatial observables separated by k lattice time steps,
the link-support graph distance is at least k: moving within a single
plaquette changes the temporal coordinate of a link midpoint by at
most one. Take the temporal period to infinity at fixed spatial
volume. The standard Wilson transfer representation then gives

    Cov_mu(F,translate_k F)=<psi_F,T^k psi_F>,
    psi_F=(F-E_ground F)psi_0,

where T is the original normalized physical transfer and psi_0 its
positive ground vector. Finite-volume positivity and compactness
identify this cylinder limit; no volume-uniform gap is used to do so.
Equation (G) survives this limit with an observable-dependent finite
prefactor and the same m_lat.

The positive spectral measure of T for psi_F cannot charge any
interval above exp(-m_lat): such a contribution would contradict the
bound at arbitrarily large k. Smooth gauge-invariant time-zero tests
give a dense set of physical states at fixed spatial volume. Thus
bounded spectral projections extend the conclusion to that physical
space, giving

    ||T on Omega-perp|| <= exp(-m_lat).

The reasoning parallels `WilsonCylinderSpectralBridge`. It is not a
direct invocation of its Lean `CylinderDecay` premise, which asks for
all continuous tests. Here the derivative bound first applies to
smooth tests; density is used after obtaining the spectral conclusion,
not by assuming their derivative prefactors stay bounded during
continuous approximation. No new Lean replay or theorem is claimed.

### An unconditional strong-coupling endpoint

For the unit-S^3 product Ric=2g, and the already derived global bound
Hess S>=-24 beta g gives

    Ric+Hess S >= (2-24 beta)g.

The ordinary Bakry--Emery inequality therefore establishes (D), even
for all smooth functions, with alpha=2-24 beta when 0<beta<1/12.
Combining with (G) proves in this range the explicit lattice bound

    m_lat >= (2-24 beta)eta /
                [2-24 beta+beta(6+18 exp(eta))],    eta>0.       (H)

This is an independent derivation of a known strong-coupling range,
not a new weak-coupling theorem. In the Shen--Zhu--Zhu convention their
weight is exp(N theta Re tr U_p). For SU(2), beta=4 theta; their
theta<1/48 condition in four dimensions is beta<1/12, consistently.
The local Lean parameter range corresponding to (H) is b<1/24.
It is wider than the local b<1/36 result read above, but (H) has not
been formalized in those modules. No theorem has been overwritten.

For example beta=1/15 (local b=1/30), eta=1 gives

    m_lat >= 1/[2+3 exp(1)].

The proof remains in strong coupling and does not reach upstream's
reference beta>1 or a continuum coupling trajectory.

### The continuum requirement and what clock rescaling cannot fix

For temporal spacing a the physical rate certified by (G) is

    m_phys(a) >= alpha_a eta /
      {a[alpha_a+beta_a(6+18 exp(eta))]}.                        (I)

For this estimate a sufficient scaling condition is alpha_a>=c a beta_a
with c>0 independent of a. It would yield, for a fixed eta,

    liminf_(a->0) m_phys(a) >= c eta/[6+18 exp(eta)] >0.

No such alpha_a is proved along the required trajectory. Merely
knowing alpha_a>0 at each cutoff is not enough. For example, inserting
only alpha_a=c a^2 beta_a into (I) yields a rate tending to zero. Even
optimizing eta cannot repair this particular certificate, since

    eta/[6+18 exp(eta)] <= 1/[18 exp(1)].

This is a limitation of the displayed bound, not an upper bound on
the true physical mass. Rescaling the Langevin clock by a factor r_a
multiplies both alpha_a and b_eta by r_a; their ratio in (G) is
unchanged. Auxiliary clock speed cannot create a physical gap.

If the earlier multiscale heat argument proved alpha_a>=1/J_a, a
sufficient target for this bare-law bridge would consequently be
1/J_a>=c a beta_a, with uniformity in all required volumes. For a
generated selected law the bare finite-range Hessian bounds used in
(E) must also be replaced by justified bounds on the entire effective
action. The regular-sector bounds alone do not do that.

Finally, passage to a continuum Hamiltonian still requires convergence
of the relevant centered OS forms on a dense family and the actual
continuum construction. The transfer norm bound would remove the
observable-dependent correlation prefactor before this passage; those
continuum identifications are not supplied by this calculation.

Validation: finite 4^4 incidence enumeration confirmed six plaquettes
and mixed-row multiplicity eighteen at every link. Scalar checks
confirmed (G), its strong-coupling example, and its two displayed
scaling behaviors. The source's Corollary 4.11 proof was inspected in
the rendered PDF, `tmp/pdfs/szz2022-stochastic-yang-mills.pdf`, printed
page 28. Analytic arguments above are not a new Lean verification or
a continuum mass-gap proof.

## A square-root bridge using the nonnegative Hodge operator

The linear rate (G) is valid but loses information when bounding every
Hessian block by its absolute value in the gradient evolution. Keeping
the nonnegativity of the full weighted Hodge operator gives a better
conditional implication. In the same bare SU(2) Wilson normalization,

    m_lat >= asinh sqrt[alpha/(36 beta)].                       (J)

Consequently alpha_a>=c a^2 beta_a suffices for this improved bridge,
with liminf m_phys(a)>=sqrt(c)/6. The earlier a beta_a condition was
a sufficient condition for (G), not a necessary condition for a gap.
The estimate alpha_a>=c a^2 beta_a is itself still unproved. This
section is an analytic argument, not a new Lean verification or a
proof of the continuum Yang--Mills mass gap.

The covariance representation and the spectral correspondence between
functions and exact one-forms are standard operator tools; see
[Johnsen, Theorem 1.3 and equations (1.2), (1.11)--(1.22)](https://arxiv.org/html/1703.10011).
The compact product and invariant-
sector specialization used here is justified explicitly below. No
weak-coupling Yang--Mills estimate is imported from that reference.

### The gap is required only on gradients of invariant functions

Fix a finite rectangular periodic lattice with side lengths at least
four, M=(SU(2))^E with unit-S^3 product metric, and the smooth positive
measure mu=Z^(-1)exp(-S)dh for S=beta sum_p(1-Re tr(U_p)/2), beta>0.
Let d_mu^* denote the adjoint of the exterior derivative in L^2(mu).
The scalar and one-form operators are respectively

    A_0=d_mu^* d=-Delta+grad S dot grad,
    H_1=d d_mu^*+d_mu^* d.

They are the self-adjoint elliptic operators defined by their closed
quadratic forms on the compact manifold. On every smooth one-form w,

    <w,H_1 w>=||d_mu^* w||_2^2+||d w||_2^2 >=0.                (K)

Thus H_1 is nonnegative on ALL one-forms. This fact does not require
pointwise positive Ric+Hess S, and must not be confused with a positive
lower spectral bound independent of volume.

Assume the same unpinned gauge-invariant Poincare inequality (D), with
constant alpha>0. Gauge transformations are isometries preserving mu,
so A_0 commutes with the gauge action. Its centered invariant sector
has an orthonormal eigenbasis with eigenvalues lambda>=alpha.
If phi is such an eigenfunction, then

    H_1 d phi=d A_0 phi=lambda d phi,
    ||d phi||_2^2=lambda ||phi||_2^2.

It follows that the closed subspace

    E_GI=closure{dF: F smooth and gauge invariant}

is reducing for H_1, and H_1 restricted to E_GI is at least alpha.
Equivalently d A_0^(-1/2) is a unitary map from centered invariant
functions to E_GI. This proves the sector assertion without imposing
H_1>=alpha on the remaining one-forms.

For smooth invariant F,G, expansion in the same eigenbasis gives

    Cov_mu(F,G)=<dF,(H_1 restricted to E_GI)^(-1)dG>
              =integral_0^infinity <dF,exp(-s H_1)dG> ds.       (L)

The integral converges absolutely by the sector gap. Real functions
suffice; the complex version uses the usual conjugate in covariance.

### Spatial weighting costs cosh(eta)-1, not exp(eta)

The weighted Weitzenbock identity is

    H_1=nabla_mu^* nabla+Ric+Hess S.

In the product decomposition of one-forms by links, the rough
differential operator and Ric are block diagonal. Their coefficients
may depend on every configuration coordinate, but the connection
preserves each link summand. The only off-diagonal blocks are the
multiplication operators (H_1)_(ef)=Hess_(ef) S. As established above,

    ||(H_1)_(ef)||<=beta n_(ef),
    sum_(f!=e) n_(ef)<=18,

and n_(ef)=0 unless e and f share a plaquette. Norms here are uniform
pointwise bundle-operator bounds and hence also L^2 operator bounds.

Let A,B be the link supports of F,G and r=d(A,B) in the co-plaquette
graph. For eta>0 define a positive block weight

    (W w)_e=exp(w_e) w_e,   w_e=eta d(e,B).

The scalar w_e depends only on the link label, not on configuration.
For a finite lattice W and its inverse are bounded and preserve the
elliptic domains. On interacting links |w_e-w_f|<=eta. The symmetric
part of the conjugated operator satisfies the quadratic-form identity

    Re(W H_1 W^(-1))=H_1+E_W,
    (E_W)_(ee)=0,
    (E_W)_(ef)=[cosh(w_e-w_f)-1](H_1)_(ef),  e!=f.             (M)

The diagonal differential terms commute with W. The off-diagonal
identity follows by pairing each block with its adjoint. The symmetric
row bound, or the inequality 2ab<=a^2+b^2, gives

    ||E_W||<=delta_eta=18 beta[cosh(eta)-1].

Using (K), Re<W H_1 W^(-1)v,v> >=-delta_eta||v||_2^2. Applying
this to the norm derivative of W exp(-s H_1)W^(-1)v proves

    ||W exp(-s H_1)W^(-1)|| <= exp(delta_eta s).                (N)

One may first differentiate for smooth initial data and then use
density. This estimate is on the full one-form space, where only
nonnegativity, not the invariant-sector gap, was used. In particular,
W need not preserve exact forms or E_GI.

### Integrating the two bounds

Write D_2(F)=||dF||_2=(E_mu sum_e|grad_e F|^2)^(1/2).
Because W dG=dG and ||W^(-1)dF||_2<=exp(-eta r)D_2(F), (N) gives

    |<dF,exp(-s H_1)dG>|
       <=D_2(F)D_2(G) exp(delta_eta s-eta r).

The unweighted sector gap independently gives the upper bound
D_2(F)D_2(G)exp(-alpha s) for the same expression. Integrate the
minimum, switching at s_*=eta r/(alpha+delta_eta). Equation (L) yields

    |Cov_mu(F,G)| <=D_2(F)D_2(G)
      [(1/delta_eta+1/alpha)exp(-alpha eta r/(alpha+delta_eta))
        -exp(-eta r)/delta_eta].                              (O)

Choose delta_eta=alpha, equivalently

    eta=acosh(1+alpha/(18 beta))
       =2 asinh sqrt[alpha/(36 beta)].

Dropping the nonpositive last term of (O) proves

    |Cov_mu(F,G)| <= (2/alpha)D_2(F)D_2(G)exp(-m_lat r),
    m_lat=eta/2=asinh sqrt[alpha/(36 beta)].                    (P)

There is no pointwise curvature lower bound or arbitrary-pinning
hypothesis in this implication. There is still the explicit unpinned
Poincare assumption (D). Nonnegativity (K) alone does not give it.

### Physical transfer, cutoff scaling, and the remaining obligation

Apply the preceding physical-transfer argument to (P). At fixed
spatial volume, the D_2 norms of a fixed smooth time-zero observable
are bounded uniformly as the temporal period tends to infinity:
the supremum of its squared gradient on its compact support bounds
each expectation. Support distance for time translates is at least
their separation in lattice time steps. The cylinder limit therefore
gives exponential moments of the original positive Wilson transfer.
Spectral projections and density of smooth invariant tests imply

    ||T restricted to Omega-perp||<=exp(-m_lat),
    m_phys(a)>=(1/a)asinh sqrt[alpha_a/(36 beta_a)].             (Q)

Here alpha_a must be uniform in all the spatial and temporal volumes
used for the limit. At spacing a, a sufficient condition to certify
a specified physical rate m_*>0 is exactly

    alpha_a>=36 beta_a sinh^2(a m_*).

In particular, alpha_a>=c a^2 beta_a with c>0 yields

    liminf_(a->0) m_phys(a)>=sqrt(c)/6.                         (R)

This is a sufficient estimate for this particular auxiliary-dynamics
method, not a proved necessary condition for a physical mass gap.
Actual passage to a continuum Hamiltonian still requires convergence
of the centered OS forms on a dense physical family. No claim is made
that (Q) already constructs or identifies the continuum theory.

For the earlier known strong-coupling range, substituting
alpha=2-24 beta into (P) is unconditional when 0<beta<1/12. The
example beta=1/15 now gives m_lat>=acosh(4/3)/2=0.3976827306...,
improving the earlier certificate 1/(2+3e), without extending its
range of couplings. These beta values remain twice the parameter b
of the local Lean Wilson modules.

Multiplying the Langevin generator by a clock factor q_a multiplies
both alpha_a and the off-diagonal Hessian bound by q_a. Their ratio
in (P) is unchanged. The better scaling comes from (M), not from
changing the auxiliary clock. If the compact multiscale heat argument
provided alpha_a>=1/J_a, its new sufficient target would be

    1/J_a>=c a^2 beta_a,

again with the required volume uniformity. No such estimate has
been established here.

A direct compactness comparison illustrates what is still missing.
Product Haar measure on unit S^3 has Poincare constant 3. Since
osc(S)<=2 beta N_p for N_p plaquettes, comparison of the largest and
smallest Gibbs densities gives the valid finite-volume bound

    alpha_(beta,Lambda)>=3 exp(-2 beta N_p).

Indeed, use the Haar mean as a trial centering constant for Var_mu,
apply the Haar inequality, and bound the reverse density in the
Dirichlet integral. This holds even without restricting to invariant
functions. Its deterioration with N_p prevents a positive rate
uniform in volume when inserted into (Q). It does not prove that
the true alpha deteriorates, and replacing N_p by a constant has not
been justified. Thus compactness still does not close (R).

### What would be needed for a generated effective action

For a smooth positive gauge-invariant density on the same product,
the operator proof applies with the entire action S_eff if one can
control its mixed Hessian blocks. For any chosen link metric d set

    h_(ef)=sup_U ||Hess_(ef) S_eff(U)||,
    chi(eta)=sup_e sum_(f!=e) h_(ef)[cosh(eta d(e,f))-1].

If chi(eta)<=alpha, (N) holds with exp(alpha s), giving the bound
(2/alpha)D_2(F)D_2(G)exp(-eta r/2). This permits interactions beyond
one plaquette, provided the displayed weighted row sum is controlled
uniformly in volume. It needs the full mixed Hessian, not only the
regular-sector activity or a chamberwise expression. No such full-
action bound or weak-coupling Poincare estimate is supplied here for
the generated selected law.

Validation: `tmp/ym-hodge-bridge-check.py` checks the weighting identity
and semigroup bound on a 24-cycle Laplacian. Its full space has a zero
mode, its mean-zero sector has a positive gap, and W does not preserve
that sector; this specifically checks the distinction used in (N).
The symmetric-part identity residual was below 3e-16. It also checks
the integrated minimum, the continuum scaling in (R), and the exact
massive one-dimensional Gaussian Green function as an independent
square-root-scaling control. These are finite numerical checks, not
a Wilson simulation, a proof of (D), or a formal verification.

## Multiscale Poincare: retain the induced metric and conditional centers

The square-root bridge still needs an actual lower bound on alpha.
This follow-up tests a possible multiscale route to that bound. It
identifies two unjustified shortcuts and gives an alternative sufficient
criterion that keeps the normalization. No Yang--Mills estimate for
the criterion's coefficients is proved in this section.

### A candidate source does not discharge the missing input

[Eriksson, ai.viXra:2602.0040 v2](https://www.ai.vixra.org/pdf/2602.0040v2.pdf)
is explicitly conditional on an RG disintegration hypothesis. Its
Assumption 2.6 supplies small conditional score bounds; Theorem 3.1
requires conditional fast gaps; Lemma 4.4 supplies a terminal gap.
The final variance absorption is an implication from these inputs.
The paper also uses a shrinking block-average adjoint in its score
estimates while describing gaps in rescaled group coordinates.
The following calculations test that coordinate conversion. They do
not refute the abstract absorption implication when its gaps and
derivatives are all measured in the same metric.

There is also a range issue: the stated decreasing relation
beta_k=beta-c k+O(1), c>0, cannot, with a uniform remainder, hold at
fixed beta through k=floor(log_2(L/L0)) for arbitrarily large L while
beta_k stays above a fixed positive threshold. Stopping the controlled
flow before that threshold leaves a terminal lattice whose volume
still grows with L. Compactness of a fixed terminal box cannot then
supply a volume-uniform terminal gap.

The relevant complete pages 2--5 were rendered and inspected in
`tmp/pdfs/eriksson2026-martingale-poincare-v2.pdf`. The following
countermodels and bounds are independent calculations, not assertions
that these Gaussian models are Yang--Mills.

### Exact metric conversion for an averaging map

Let x be a Euclidean fine variable and y=Qx, with

    Q Q^*=q^2 I,    P=Q^* Q/q^2,

so P is the orthogonal projection onto the retained subspace. For
F(x)=g(Qx), the chain rule gives exactly

    |P grad_x F|^2=q^2 |grad_y g|^2.                          (S)

Consequently a Poincare gap c_bar of the coarse law, measured using
grad_y, supplies the gap q^2 c_bar for pulled-back functions measured
using the original fine gradient. It does not supply c_bar in that
metric. This conversion holds before any estimates of interactions.

A concrete model makes the missing factor visible. Take x in R^n,
y=n^(-1)sum_i x_i, P=11^T/n, z=(I-P)x, and the probability density

    d mu(x) proportional to exp[-|z|^2/2-y^2/2] dx.

The fast z conditional is a standard Gaussian on the orthogonal
subspace. The marginal y is a standard Gaussian. There is no
conditional score coupling between z and y. Nevertheless the fine
precision matrix is

    K=I-P+P/n,

whose smallest eigenvalue, hence exact Euclidean Poincare gap, is 1/n.
The test F=y has Var(F)=1 and Dir(F)=1/n. Using the two unit gaps
without (S) would instead produce a false volume-independent bound.
Fixed dimension of the coarse marginal does not repair this loss.

In a scale decomposition with q_k^2=4^(-k), for example, both a
coarse gradient score variance and its coarse Poincare gap acquire
the same q_k^2 factor in the fine metric. Therefore in a variance
absorption ratio

    D_k/c_k = [q_k^2 D_bar_k]/[q_k^2 c_bar_k]
            =D_bar_k/c_bar_k,                                (T)

the geometric factor cancels. Summability of sum_k q_k^2 alone is
not a proof that the absorption budget is small or even uniform.
Additional decay in the normalized interactions between scales is
needed. This does not forbid such decay for the actual measure.

### Absorbing a marginal action does not remove a moving conditional mean

Consider a second exact two-variable model,

    S(x,y)=kappa(x-h y)^2/2+lambda y^2/2,
    kappa,lambda>0.

Integrating out x leaves precisely lambda y^2/2 as the marginal
action; there is no residual interaction in that marginal. But the
normalized conditional x|y is N(hy,1/kappa). Its centered potential
score in the y direction is

    s_y=-kappa h(x-hy),
    E[s_y|y]=0,    E[s_y^2|y]=kappa h^2.                     (U)

Thus eliminating the marginal cross term does not make the
conditional commutator small. For F=x the differentiation identity
gives -Cov(F,s_y|y)=h, exactly the derivative of E[x|y]=hy.

One can instead use z=x-hy, making the conditional density independent
of y. However, writing F(x,y)=g(z,y) changes the ORIGINAL energy to

    |grad_(x,y) F|^2=|g_z|^2+|g_y-h g_z|^2.

The corresponding metric is [[1+h^2,-h],[-h,1]], not the identity.
Its smallest eigenvalue tends to zero as |h| grows. Likewise the
joint precision has determinant kappa lambda and smallest eigenvalue
asymptotic to lambda/h^2. Moving the conditional mean into the
coordinates does not eliminate the cost; it moves the cost into
the metric. This is the elementary issue a nonlinear RG fluctuation
coordinate system must control.

### A criterion based on interaction between scales

The following statement avoids paying separately for every absolute
scale. It is an analytic sufficient criterion, not an instantiation
for the original nonlinear Wilson blocking kernel.

First work in orthogonal coordinate blocks z_0,...,z_K, all measured
in the original Dirichlet metric. Let G_k=sigma(z_k,...,z_K),
F_k=E[F|G_k], Delta_j=F_j-F_(j+1), and

    v_j=||Delta_j||_2 for j<K,
    v_K=||F_K-EF||_2,
    a_k=||grad_(z_k) F||_2.

The martingale identity and orthogonality of the gradient blocks give

    Var(F)=sum_k v_k^2,    Dir(F)=sum_k a_k^2.                (V)

Assume the actual conditional inequalities, including the terminal
one, imply

    v_k <= c_k^(-1/2)||grad_(z_k) F_k||_2,    c_k>0.          (W)

These constants refer to the original metric. If first proved in
rescaled coordinates, they must be converted as in (S).

Suppose the conditional density of z_<k given z_>=k has differentiable
potential V_<k relative to a reference measure independent of z_>=k.
Include normalization by using the centered vector score

    s_k=grad_(z_k) V_<k-E[grad_(z_k) V_<k|G_k].

The exact derivative identity is

    grad_(z_k) F_k=E[grad_(z_k) F|G_k]-E[(F-F_k)s_k|G_k].

Resolve the score into its earlier martingale components,

    R_(kj)=E[s_k|G_j]-E[s_k|G_(j+1)],    j<k.

Conditional centering of Delta_j gives

    E[Delta_j s_k|G_k]=E[Delta_j R_(kj)|G_k].

Assume numbers sigma_(kj)>=0 satisfy the actual conditional operator
bound, with R tensor R denoting v -> <R,v>R,

    ess sup ||E[R_(kj) tensor R_(kj)|G_k]||_op
        <= sigma_(kj)^2.                                    (X)

The conditional mean of R_(kj) given G_k is zero, so this is a
covariance-operator bound. A trace bound would also suffice but can
introduce an unnecessary volume factor for a large coordinate block.
Apply conditional Cauchy--Schwarz after pairing with each unit vector,
then take the supremum and expectation. This proves

    ||E[Delta_j R_(kj)|G_k]||_2 <= sigma_(kj) v_j.

There is no pointwise comparison of conditional variance with total
variance here. Only the integrated identity E[Delta_j^2]=v_j^2 is
used. Jensen and the triangle inequality yield

    ||grad_(z_k) F_k||_2 <= a_k+sum_(j<k) sigma_(kj) v_j.

Define a nonnegative strictly lower triangular matrix by

    M_(kj)=sigma_(kj)/sqrt(c_k) for j<k, and zero otherwise.

Equations (W) and (V) imply componentwise

    v <= d+M v,    d_k=a_k/sqrt(c_k).

If the l2 operator norm satisfies ||M||<=rho<1, then
||v||<=||d||+rho||v||. Hence the rigorous conditional conclusion is

    alpha >= c_min (1-rho)^2,    c_min=min_k c_k.             (Y)

More generally the finite triangular inverse gives the bound with
|| (I-M)^(-1) diag(c_k^(-1/2)) || as the variance-to-energy norm;
nilpotence alone does not make this uniform as K grows.

Unlike an estimate using sum_k D_k/c_k, (Y) can remain uniform in
the number of scales when interactions decay in their separation.
For example, if

    M_(kj)<=epsilon theta^(k-j),  j<k,  0<theta<1,

the convolution bound gives ||M||<=epsilon theta/(1-theta).
Thus this number being strictly below one controls every finite
depth with the same margin. This is a genuine extra estimate on
normalized cross-scale scores; it does not follow from the factor
q_k in an averaging map. In rescaled notation,

    sigma_(kj)=q_k sigma_bar_(kj),    c_k=q_k^2 c_bar_k

leaves M_(kj)=sigma_bar_(kj)/sqrt(c_bar_k) unchanged.

An exact Gaussian family checks both the criterion and the scaling.
Let B be strictly upper triangular and

    S(z)=sum_j c_j[z_j-sum_(l>j) B_(jl)z_l]^2/2.

Then the conditional block gap is c_j and the independent Gaussian
innovations give sigma_(kj)=sqrt(c_j)|B_(jk)|. The full precision is
(I-B)^T diag(c_j)(I-B). This verifies (Y) independently by singular
values and allows direct comparison with its exact smallest eigenvalue.

### The matrix contraction is not automatic even for a free field

The criterion (Y) must also be tested before proposing it as a solution.
For the massless scalar Gaussian on an eight-site periodic chain,
remove the constant mode and use the orthonormal dyadic Haar basis:
four nearest-neighbor differences, two length-four differences, and
one length-eight difference. The three coordinate blocks have sizes
4,2,1. The fine precision is the cycle Laplacian restricted to the
mean-zero subspace. Successive exact Gaussian elimination gives the
conditional precision spectra

    C_0: {2,3,3,4},    C_1: {2/3,2},    C_2: {2/3}.

Write the upper block factorization of the precision as R^T C R,
with diagonal blocks R_(jj)=I. The conditional score contribution
from innovation block j to gradient block k has covariance
R_(jk)^T C_j R_(jk). Their largest eigenvalues are

    (j,k)=(0,1): 1/3,    (0,2): 1/3,    (1,2): 0.

Consequently the exact operator-score matrix in (Y) is

    M=[[0,0,0],[1/sqrt(2),0,0],[1/sqrt(2),0,0]],
    ||M||=1.

The strict contraction sufficient condition already fails at this
finite size. The actual Gaussian gap is 2-sqrt(2)>0; thus this is
a failure of the criterion in these coordinates, not a gapless
finite-volume counterexample. For larger dyadic chains the numerical
matrix norms in this same construction exceed one. The original
Wilson RG uses different, smoother filters, so this calculation
does not assert its corresponding matrix has the same norm.

In a Fourier basis the same free covariance is diagonal and M=0.
This contrast identifies a concrete task: control or diagonalize
the principal Gaussian coupling while retaining the induced metric,
then estimate the non-Abelian remainder. Merely labeling the coarse
action as absorbed does not accomplish it, as (U) demonstrates.

### What remains for the requested Yang--Mills proof

For the last section's bare-Wilson bridge, this approach would need
c_min(a)>=c a^2 beta_a and ||M_a||<=rho<1 uniformly in volume and
cutoff. It would then give alpha_a>=c(1-rho)^2 a^2 beta_a and the
certified limiting rate at least (1-rho)sqrt(c)/6. Neither of these
two estimates has been proved. The weakest c_k includes the retained
coarse sector; a bound only on the eliminated Gaussian fluctuations
does not control it.

For the actual selected construction there is a further concrete
identification to make. `YM/RG/Block.lean` defines a normalized noisy
kernel, with a sum over tags, rather than a deterministic linear
average. Therefore sigma(A_(k+1)) is not automatically a sub-sigma-
algebra of sigma(A_k). A joint Markov realization permits a decreasing
filtration generated by all remaining coarse variables, but the
gradient decomposition and conditional scores then need their own
proof in the original physical metric, including the noise and tag
dependence. Linear orthogonal projection formulas cannot simply be
declared for that realization.

Reinspection of `YM/RG/History.lean` confirms hatBeta increases with
the UV index, `Fits.delayed` keeps it above one, and `Selected.reaches`
ends at the reference coupling. It does not supply the uniform
coarse-sector or normalized-score estimates above across the missing
infrared regime.

Validation: `tmp/ym-scale-metric-check.py` checks the exact averaging
model for n=4,8,16,32; the moving-center score and induced metric;
the triangular-score criterion for 4,8,12 Gaussian scales; and the
Haar-block score matrix for periodic Gaussian chains. The eight-site
conditional spectra and score covariances above were also computed
with exact SymPy arithmetic. Every
derived certificate lies below the exact Gaussian spectral gap.
The analytical formulas, not those finite checks, establish the two
countermodels and (Y). No new Lean theorem, weak-coupling Wilson
Poincare bound, or continuum mass gap is claimed.

## Keeping the full Gaussian covariance removes the artificial scale loss

The preceding Haar-block failure is a failure of the scalar
cross-scale contraction estimate. It can be repaired at the Gaussian
level without changing those blocks: keep the conditional-mean maps
and their full covariance matrices. This also avoids requiring a
deterministic nested averaging map when the coarse observation has
noise. The repair does not establish the nonlinear estimate needed
for Yang--Mills.

### Exact covariance assembly

For a strictly positive Gaussian precision, in fine/coarse coordinates,

    K=[[A,B],[B^T,D]],
    C_f=A^(-1),    H=-A^(-1)B,
    S=D-B^T A^(-1)B,    C_c=S^(-1),    J=[H;I],

the block-inverse identity is

    K^(-1)=diag(C_f,0)+J C_c J^T.                            (Z)

Conditional on y, x is Gaussian with mean Hy and covariance C_f.
Thus g(y)=E[F(x,y)|y] satisfies

    grad_y g=E[grad_y F+H^T grad_x F|y].

Conditional Gaussian Poincare, Gaussian Poincare for the coarse
marginal, and Jensen yield

    Var(F)<=E[grad_x F^T C_f grad_x F]
             +E[(grad_y F+H^T grad_x F)^T
                  C_c(grad_y F+H^T grad_x F)]
           =E[grad F^T K^(-1)grad F].                        (AA)

This is the sharp Gaussian matrix inequality. No smallness of H or
of the preceding scalar matrix M is needed. Repeating (Z) through
the original Haar-block decomposition reconstructs the exact inverse
precision. On the periodic chain with its constant mode removed,
the resulting Euclidean gap is exactly 4 sin^2(pi/N), including the
eight-site example where the preceding contraction test had norm one.
It still tends to zero with N: Gaussian algebra does not generate
an infrared mass.

There is a directly relevant noisy-observation version. Let

    x~N(0,K^(-1)),    y=Qx+xi,    xi~N(0,Sigma),

with xi independent, K,Sigma positive. Set

    C_f=(K+Q^T Sigma^(-1)Q)^(-1),
    H=C_f Q^T Sigma^(-1),
    C_c=Q K^(-1)Q^T+Sigma.

For functions of x alone, the same variance decomposition gives

    K^(-1)=C_f+H C_c H^T.                                  (AB)

This is a covariance identity for the joint law, so it does not
assume sigma(y) is contained in sigma(x). In particular it resolves
the Gaussian version of the noisy-blocking filtration issue above.
For a massless gauge quadratic form one must first specify and retain
the treatment of its zero modes; writing an inverse without this
step is not justified.

### A two-scale estimate that charges only the residual score

The following is a Euclidean analytic lemma, under the stated
regularity and functional-inequality assumptions. It has not been
transferred to the complete compact gauge blocking law.

Let the actual joint density be proportional to

    exp[-(x-Hy)^T C_f^(-1)(x-Hy)/2-V_c(y)-W(x,y)],

where H is constant and C_f,C_c are positive matrices. C_c specifies
the desired coarse Dirichlet metric; it need not equal the actual
coarse covariance. Assume smoothness and integrability sufficient
for differentiating conditional expectations and integrating by parts
in x, with no boundary contribution. Denote the conditional law by
mu_y and its coarse marginal by nu. Suppose

    Var_(mu_y)(F)<=A E_(mu_y)[grad_x F^T C_f grad_x F],
    Var_nu(g)<=B E_nu[grad_y g^T C_c grad_y g],                (AC)

uniformly in y, with A,B>0. These are hypotheses, not conclusions
from compactness or the reference Gaussian.

Define the derivative along the reference conditional mean by

    D_H=grad_y+H^T grad_x,
    r=D_H W-E_(mu_y)[D_H W].

The exact conditional derivative identity is

    grad_y E_(mu_y)F=E_(mu_y)[D_H F]-Cov_(mu_y)(F,D_H W).     (AD)

To verify it, first differentiate the normalized conditional density.
Its Gaussian y-score is -H^T C_f^(-1)(x-Hy). Integration by parts
in x replaces its covariance with H^T E[grad_x F] minus the
covariance involving H^T grad_x W. Combining with grad_y W gives
(AD). This explicitly retains the conditional-mean response instead
of asserting that it disappeared when the coarse action was absorbed.

Assume the full residual satisfies the conditional operator bound

    ess sup_y ||C_c^(1/2) Cov_(mu_y)(D_H W) C_c^(1/2)||_op
       <=epsilon^2.                                       (AE)

Pairing the covariance in (AD) with each unit vector and using
Cauchy--Schwarz gives

    |Cov_(mu_y)(F,D_H W)|_(C_c)^2
       <=epsilon^2 Var_(mu_y)(F).

Set X^2=E[grad_x F^T C_f grad_x F] and
Y^2=E[(D_H F)^T C_c D_H F]. The law of total variance, (AC),
(AD), and the L2 triangle inequality now yield

    Var(F)<=A X^2+B(Y+epsilon sqrt(A) X)^2
           <=L(A,B,epsilon)(X^2+Y^2),                       (AF)

where L is the largest eigenvalue of the explicit two-by-two matrix

    [[A(1+B epsilon^2), B epsilon sqrt(A)],
     [B epsilon sqrt(A), B]].

Thus (AF) is a Poincare inequality in the original-coordinate metric

    C=diag(C_f,0)+J C_c J^T,    J=[H;I].

For functions depending only on x, use its upper-left block
C_f+H C_c H^T instead. The ordinary Euclidean gap is at least
1/[L ||C||], or the corresponding upper-left-block bound.
When W=0 and the laws are the reference Gaussians, A=B=1 and
epsilon=0, so L=1 and the exact result (AA) is recovered, regardless
of the size of H.

An explicit convenient upper bound is

    L(A,B,epsilon)<=max(A,B)
       exp[2 asinh(epsilon sqrt(A)/2)].                     (AG)

Indeed divide the matrix in (AF) by max(A,B) and compare its
nonnegative entries to [[1+u^2,u],[u,1]], u=epsilon sqrt(A).
The latter's largest eigenvalue is exp[2 asinh(u/2)].

### Iterating noisy steps and the remaining physical requirement

For an actual Markov chain of successive coarse observations one
can apply (AF) step by step to functions of the finer variable.
This uses the joint conditional law at each step, not a fictitious
deterministic filtration. Assemble its candidate Dirichlet matrices as

    C_k=C_(f,k)+H_k C_(k+1) H_k^T.

Suppose the terminal inequality has factor B_K, the fast conditional
factors satisfy A_k<=A_*, and the residual parameters epsilon_k
in the corresponding C_(k+1) metrics obey sum_k epsilon_k<=E_*.
Repeated application of (AG) then supplies the conditional bound

    B_0<=max(A_*,B_K) exp(sqrt(A_*) E_*),
    alpha_0>=1/[B_0 ||C_0||].                              (AH)

This follows from 2 asinh(u/2)<=u; the maximum prevents charging
the same fast-mode factor multiplicatively at every level. No
unproved commutator summability is concealed in the formula: it is
the explicit hypothesis E_*<infinity, uniformly over the relevant
cutoffs and volumes. A priori control of ||C_0|| is equally necessary.

To use the bare-Wilson square-root bridge, sufficient estimates would
be bounded B_0 and ||C_0(a)||<=C_*/(a^2 beta_a). These would give
alpha_a>=a^2 beta_a/(B_0 C_*) and a positive certified limiting rate.
They remain unproved. In particular, inserting the massless Gaussian
covariance into (AH) leaves its volume-divergent norm unchanged.
A terminal coarse-sector estimate cannot be omitted.

The existing regular-activity result in `external/yang_mills/README.md`
controls a chamberwise Hessian with allowance/threshold^2 tending
to zero in the UV. It is not the full conditional covariance (AE).
The forced gas, flag changes, and conditional-mean dependence remain
outside that estimate. For the actual tagged noisy kernel, applying
(AD) also requires justified fine-variable differentiation and
integration by parts for the full joint density, or a valid weak
replacement. Smoothness of the coarse output density alone does
not establish this joint-law identity in the proposed coordinates.

The directly defined posterior covariance target (100)--(101) in
that README remains available without differentiating the fine frame
selection. Neither it nor (AE) has been bounded across the required
intermediate-coupling regime. This is where this attempt currently
stops producing estimates for the actual measure.

Validation: `tmp/ym-gaussian-covariance-check.py` reconstructs the
exact Haar-block covariance for N=8,16,32,64,128, checks (AB) for
20 positive Gaussian observation models, and compares (AF)--(AG)
to exact relative Gaussian gaps in 40 quadratic perturbations. The
largest covariance reconstruction residual was below 5e-15 relative;
all tested inequalities passed. These checks validate the algebra,
not the Yang--Mills hypotheses. No Lean proof or physical gap is claimed.

External-state check: the research repository's main head is still
ff784a0ae4a886580dfb8e0c7aa4e9dac6ce94f6, and PR heads 10--16 match
the previous inspection. No new proof input was found there in this
check.
