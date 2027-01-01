# What two stationary wall records determine about the pressure

[Wilson wall estimate](WILSON_WALL_STRIP.md) · [Three-period test](WILSON_PRESSURE_SEARCH.md) · [One-scale amplification](WILSON_ENTROPY_SEED.md) · [Compact scalar](WILSON_ODD_PRESSURE_TEST.md)

In the ordered physical limits the joint law of two stationary Wilson wall records at a single separation determines pressure ratios at integer multiples from twice that separation onward, under the earlier-clock bounds in §2. There is a finite error estimate. Even the second moment of the likelihood ratio would suffice if it were sufficiently small at one physical size.

**The needed upper bound for Wilson theory is open.** A comparison in §§3–6 shows why a small error in the wall estimate and a vanishing fraction of observed variables do not give it. The comparison has strictly positive Markov kernels and exactly the rectangular partition functions of the gapless compact scalar. The realization of its winding dynamics is nonlocal. It is an obstruction to an inference from the stated operator and pressure information alone.

## 1. Recovering traces from one pair of records

At first use the actual stationary infinite-time Wilson law at finite cutoff, on a periodic spatial cube of side $n$. Use all sectors, its normalized positive transfer $P$ on invariant functions and the [gauge orbit of the wall record](WILSON_WALL_STRIP.md#1-the-statement) on $[0,h]$. Denote the stationary cut law by $\pi$, the record law by $\nu$, and put $Uf=\mathbb E[f(X_0)\mid R]$. The input from that argument is
$$
                P^h-\epsilon I\le U^*U\le I .                       \tag{1}
$$
For two records at the same wall locations on $[-h,0]$ and $[s,s+h]$, reverse the time order of the first, with the corresponding reversal of temporal links. Write $J_s$ for their joint law and $M_s$ for the integral operator of its likelihood ratio against $\nu\otimes\nu$. The Markov property through the two inner cuts and reversibility give
$$
                     M_s=UP^sU^* .
$$
In particular $M_s$ is a positive semidefinite Markov operator. This formula also proves existence of the likelihood ratio in $L^2$ for positive integer $s$. Indeed $P^s$ is Hilbert–Schmidt here and the resulting $L^2$ kernel integrates to the pair probabilities on product sets.

For real $p\ge2$ write $T_s(p)=\operatorname{Tr} M_s^p$, $z(t)=\operatorname{Tr}P^t$. For integer $p$, $T_s(p)$ is the integral of the product of the pair likelihood ratios around a cycle of $p$ independent records from $\nu$. This follows by composing the Hilbert–Schmidt kernels and taking their trace pairing. In particular
$$
     T_s(2)=1+\chi^2(J_s\Vert\nu\otimes\nu).
$$
For every such $p$,
$$
 \boxed{\begin{aligned}
 0\le z(ps)-T_s(p)
 &\le z(ps)-z(p(s+h))+p\epsilon z(ps)\\
 &\le \frac{2h}{e s}\,z(ps/2)+p\epsilon z(ps).
 \end{aligned}}                                                     \tag{2}
$$
Indeed $M_s$ has the nonzero spectrum of $P^{s/2}U^*UP^{s/2}$. With the eigenvalues $\lambda_i$ of $P$ and $\mu_i$ of $M_s$ in decreasing order, padded by zeros as needed, min-max gives
$$
        \lambda_i^s(\lambda_i^h-\epsilon)_+\le\mu_i\le\lambda_i^s .
$$
For the lower bound use the first $i$ eigenvectors of $P$ when $\lambda_i^h>\epsilon$ and positivity otherwise. Now $x^p-(x-\epsilon)_+^p\le p\epsilon$ for $0\le x\le1$. For the second line of (2), with $E=-\log\lambda_i$, use $1-e^{-phE}\le phE$ and $psE\,e^{-psE/2}\le2/e$. Zero eigenvalues make no contribution.

For a finite approximation, refine partitions of the record space along a countable generating sequence. The corresponding pair-density step functions converge to the full likelihood in $L^2$ by conditional expectation. Thus the finite matrices, whose entries in the normalized indicator basis are $J_s(A_i,A_j)/\sqrt{\nu(A_i)\nu(A_j)}$ for positive-probability bins, converge after embedding in Hilbert–Schmidt norm. Traces of each fixed integer power $p\ge2$ converge by telescoping the powers and using a second Hilbert–Schmidt factor in each trace. A single finite partition supplies no uniform upper bound on the discarded part.

### Lifting the records back to cuts

There is a direct interpretation of the error in (2) for $p=2$. Sample two independent stationary strips with cut and record pairs $(X,R),(Y,S)$, using the inner cut as time zero in each strip. Denote the product law by $Q$, the stationary two-cut density at separation $s$ relative to $\pi\otimes\pi$ by $G(X,Y)$, and the two-record density by $K(R,S)$. By reversibility and the conditional expectation formula above,
$$
 \mathbb E_Q[G\mid R,S]=K,\qquad
 \mathbb E_Q[(G-K)^2]=z(2s)-T_s(2)=:\Delta_s .
$$
Here $G$ is the kernel of $P^s$ on invariant cuts. Equivalently use gauge orbits as the cut variables.

* For **stationary** pairs the mutual informations satisfy
$$
      0\le I(X_0;X_s)-I(R_{\rm left};R_{\rm right})\le\sqrt{\Delta_s}.
$$
Indeed the difference is $\mathbb E_Q[G\log(G/K)]$. Given the records let $v$ be the conditional variance of $G$. Jensen for the probability tilt $G/K$ bounds the conditional contribution by $K\log(1+v/K^2)\le\sqrt v$, using $\log(1+x^2)\le x$ for $x\ge0$. Where $K=0$, $G=0$ conditionally almost surely. Apply Cauchy–Schwarz. All entropies used here are finite relative entropies since the densities are in $L^2$.
* For the two **opposite cuts on the periodic ring of length $2s$**, draw the wall pair with density $K^2/T_s(2)$ against $\nu\otimes\nu$, then independently sample each cut from its stationary conditional law given its own record. The total variation error of this simulated pair from the true ring pair is at most
$$
                    \sqrt{\Delta_s/z(2s)} .
$$
The true pair has density $G^2/z(2s)$ relative to $\pi\otimes\pi$ by the symmetric transfer trace, with both Perron factors cancelling. Compare the two densities $G^2/z(2s)$ and $K^2/T_s(2)$ on $Q$ before forgetting the records. Their affinity is exactly $\sqrt{T_s(2)/z(2s)}$ by conditional expectation. Cauchy–Schwarz on the sum and difference of their square roots gives the stated bound. The reweighted records are auxiliary and need not have the law of actual strips on the periodic ring.

## 2. Two conditional Wilson tests

For each fixed physical spatial side $L$ take $n/D\to L$, where $D$ is the number of ticks per physical unit. Assume the wall-strip hypotheses, so $b\asymp\log n$, $h=o(n)$ and $\epsilon=o(1)$. Assume the common bulk and reference bounds as in [the three-clock setup](WILSON_PRESSURE_EXIT.md#1-the-estimates-to-prove). At any fixed positive aspect under consideration we require the earlier clocks in (2) to remain inside the reference range, or simply assume their Perron-normalized traces bounded. In the reference range this follows from bounded bulk-subtracted logs on compact physical shapes and nonnegative excess Perron slope. Equation (2) then gives $T_s(p)=z(ps)+o(1)$ whenever $s/n$ tends to a fixed positive value and $p$ is fixed. Since both traces include the eigenvalue one, their logs differ by $o(1)$ too.

**One-size test.** Take $4\mid n$, $s=n/4$. At a fixed admissible physical size,
$$
      \frac{Z(n,n,n,n)}{Z(n/2,n,n,n)^2}
             =\frac{T_s(4)}{T_s(2)^2}+o(1).                       \tag{3}
$$
Consequently a lower limit above $0.9369$ for the right-hand ratio suffices. A stronger sufficient input is
$$
     \limsup\chi^2(J_s\Vert\nu\otimes\nu)<0.9369^{-1/2}-1
$$
because $T_s(4)\ge1$. The right-hand threshold is approximately $0.0331262$. By [one-scale amplification](WILSON_ENTROPY_SEED.md#1-results), for all sufficiently late cutoffs in the sequence, all spatial cubes of side at least $n$ at **that same coefficient** have first excitation at least $1/(30n)$ per tick. For the field implication use the [ordered-limit and reconstruction hypotheses](WILSON_ENTROPY_SEED.md#8-applying-the-criterion). An estimate only at sizes diverging in physical units would not give that physical rate.

At finite cutoff a [sufficient bound with an explicit error allowance](WILSON_PURITY_ANGLE.md#5-a-finite-criterion-for-the-stationary-observations) uses $\chi^2\le0.0313$ and relative Hilbert–Schmidt error at most $1/200$.

**Pressure curvature.** Use the notation of [the cumulative test](WILSON_PRESSURE_SEARCH.md#5-shortening-the-first-period). For $L=L_0 e^u$ with $j\le u<j+1$ take $t=t_j\le1/2$ with $1/t$ integral and $r=r_j$ a positive integer or half-integer. Choose the spatial grid to make $s=tn/2$ integral and all powers below integral. Set $k=2/t$. Then
$$
 \begin{aligned}
 d_t(u)&=F_u(t)-F_u(1)+\frac{1-t}{r}\big(F_u(1+r)-F_u(1)\big)\\
 &=\lim_{\rm mesh}\left[
       \log\frac{T_s(2)}{T_s(k)}
       +\frac{1-t}{r}\log\frac{T_s(k(1+r))}{T_s(k)}\right].
                                                                    \tag{4}
 \end{aligned}
$$
Indeed (2) replaces each moment with its Perron-normalized trace, and the linear clock term then cancels. The limit is along the common physical extraction. The bracket is nonnegative by log convexity and is bounded above by its first term because all $\mu_i\le1$. For the schedules in the cumulative test, the shortest comparison $tn/2$ in (2) is eventually in the reference range. The argument is uniform over a fixed bin by the compact shape bounds. Only after taking those mesh limits do we increase $j$.

Thus, for instance, take $t_j=1/\lceil 2+\log\log(j+2)\rceil$ and $r_j=\lceil(1+\log j)^2\rceil$. A bound $O(1/j)$ on the bin integrals of the limiting bracket is sufficient under the assumptions of that test. One may instead use upper bounds on the first term alone. There is a direct interpretation of that term using just the one pair law. Let $K(x,y)$ be its likelihood ratio. Start a **synthetic** stationary Markov chain $Y_i$ with transition $K(x,y)\nu(dy)$. Then
$$
 \log\frac{T_s(2)}{T_s(k)}=-\log(1-\ell),\qquad
 \ell=\frac{\mathbb E\|K(Y_0,\cdot)-K(Y_{k-2},\cdot)\|_{L^2(\nu)}^2}
                {2\mathbb E\|K(Y_0,\cdot)\|_{L^2(\nu)}^2}.
$$
The cross term is $\operatorname{Tr}M_s^{k-2}M_s^2$. This identity uses no Markov assumption on the sequence of records from the original process. A large $T_s(2)$ is compatible with a small relative loss if the eigenvalues contributing most to the second moment are close to one.

## 3. A strictly positive comparison with the same scalar partition functions

We now change models. The comparison uses [the compact scalar with a closed integer cochain](WILSON_ODD_PRESSURE_TEST.md#1-local-action-and-the-two-kinds-of-winding), with stiffness $b_{\rm sc}=\kappa/D^2$ unchanged across shapes. In the usual scalar transfer the spatial winding vector $w\in\mathbb Z^3$ is conserved. Its nonzero sectors contribute to the periodic trace but have zero probability in the stationary vacuum. We replace **only** this winding part of the transfer, preserving its entire spectrum and making the kernel strictly positive on the cut space.

Write $n_1,n_2,n_3$ for the spatial periods and $N_s=n_1n_2n_3$. By [the scalar lift and determinant](WILSON_ODD_PRESSURE_TEST.md#2-positive-transfer-and-reflection), a cut is described by
$$
      w\in\mathbb Z^3,\qquad
      z\in\mathbb R^{N_s}/(2\pi\mathbb Z\mathbf1).
$$
After subtracting the affine winding, the spatial cost splits into a part in $z$ and a constant. The ordinary scalar transfer is the tensor product of the $z$ transfer and a diagonal winding transfer with eigenvalues
$$
        a(w)=\exp\left[-2\pi^2 b_{\rm sc} N_s
                            \sum_{i=1}^3 w_i^2/n_i^2\right].
$$
Order this list as $1=a_1>a_2\ge a_3\ge\cdots\downarrow0$. Give $\mathbb Z^3$ any full-support probability $\sigma$. Enumerate its points and let $Q_k$ be conditional expectation on the partition into the first $k-1$ singleton points and their complement. Replace the diagonal transfer by
$$
                      A=\sum_{k\ge1}(a_k-a_{k+1})Q_k .            \tag{5}
$$
This is a positive semidefinite reversible Markov operator on $L^2(\sigma)$, with transition density at least $1-a_2$ against $\sigma$. Its eigenvalue on the one-dimensional range of $Q_i-Q_{i-1}$ is $a_i$, with $Q_0=0$. These ranges span the space because the partitions generate it. In particular all traces of positive integer powers of the winding transfer are unchanged. The choice of $\sigma$ illustrates a distinction between two information measures. The mutual information of the stationary winding pair alone is at most the entropy of $\sigma$, which can be arbitrarily small by concentrating on one point with a fixed finite-entropy conditional tail. Its $1+\chi^2$ at lag $s$ is $\sum_i a_i^{2s}$, independent of $\sigma$. This observation concerns the winding factor only.

Keep the $z$ transfer with its positive Gaussian kernel, normalized by the Perron eigenfunction for stationary calculations. Its unnormalized kinetic factor is
$$
              \sum_{j\in\mathbb Z}
                \exp[-b_{\rm sc}\|z'-z+2\pi j\mathbf1\|^2/2].
$$
The spatial half weights on each end are $\exp[-b_{\rm sc}\|d_s z\|^2/4]$. Thus the product transfer has a strictly positive kernel, and its unnormalized periodic traces, including the Perron factor of the $z$ transfer, agree **exactly** with the compact scalar at every cutoff and clock. In particular the partition functions are symmetric in the four lengths and have the common bulk subtraction, positive discrete readings and finite reference bound in [the scalar calculation, §§3–4](WILSON_ODD_PRESSURE_TEST.md#3-exact-cancellation-of-the-constant-mode).

The winding change (5) depends on the spatial periods. It is a global transition in the chosen time direction. Equality of rectangular traces does not give equality of the field laws under exchanging axes. We claim neither a single local action for (5) in all directions nor the Wilson plaquette identities. The purpose of (5) is to test the spectral and observation comparison with every thermally counted sector present in a strictly positive stationary realization.

## 4. The scalar wall record

On a spatial cube of side $n$, choose representatives of the sites with $0\le x_i<n$. At each time $q$ the site angle and real oriented spatial edge values are
$$
 \begin{aligned}
 \theta_q(x)&=z_q(x)+2\pi w_q\cdot x/n\pmod {2\pi},\\
 g_{q,i}(x)&=z_q(x+e_i)-z_q(x)+2\pi w_{q,i}/n .
 \end{aligned}
$$
The arguments of $z$ are taken periodically. Between successive cuts sample the integer $j_q$ of the kinetic sum with probability proportional to its summand for the chosen representatives. On a time edge use
$$
 g_{q,0}(x)=z_{q+1}(x)-z_q(x)+2\pi j_q+
                                  2\pi(w_{q+1}-w_q)\cdot x/n .
$$
All edge values are angle differences plus $2\pi$ times integers. Changing representatives simply relabels $j_q$. The construction is reversible with time edges reversed in sign. A winding change can create curls on temporal squares.

Let $\ell=\lfloor(\log n)^{1/100}\rfloor$. Partition the three circles into lengths in $[\ell,2\ell]$, and for times $0,\ldots,h$ retain only angles at wall vertices, spatial edge values tangent to walls and time edge values at wall vertices. This is a fraction $O(1/\ell)$ of all scalar variables in the strip. It is a scalar observation, with no Wilson gauge group.

At every time the winding in each direction is determined by summing $g$ along a coordinate circle in a wall. Subtract the known affine terms. The spatial wall graph is connected, so the wall differences and one wall angle specify a real lift of the wall values of $z$ up to a simultaneous shift by $2\pi\mathbb Z$. Choose this shift at time zero. The observed time edge values then specify compatible lifts across all times. In these lifts each kinetic cost is the ordinary real difference square. In detail, choose a fixed wall vertex with its value in a fundamental interval at each cut as the original representative. The observed time increment there determines the integer in the step sum after subtraction of the affine difference. Accumulating these integers in the successive lifts removes them from the kinetic cost at every site.

Conditional on this observation, all hidden $z$ coordinates are ordinary real Gaussian variables in the chosen lifts. The product measure on the quotient, in the representative with the fixed wall vertex in one interval, is constant times Lebesgue in the other variables. The observations just described fix the wall coordinates, windings and kinetic integers, leaving no further restriction on the interior. In the stationary strip law the two Perron factors multiply the original transfer kernels at the two outer ends. Each Perron factor is a Gaussian with positive semidefinite precision on a real lift. To verify this, diagonalize $d_s^*d_s$. For eigenvalue $\lambda>0$, integrating the one-step kernel against a Gaussian gives the fixed precision $b_{\rm sc}\sqrt{\lambda+\lambda^2/4}$ by completing a square. On the compact constant mode the positive Perron function is constant. Restricting the resulting quadratic form to the hidden coordinates preserves positive semidefiniteness, including when it couples different spatial boxes.

## 5. Uniform conditional decorrelation, including arbitrary square-integrable states

Let $\Lambda$ be the spatial Laplacian with zero variation at the walls, on the hidden vertices. Its smallest eigenvalue is at least $c/\ell^2$ by telescoping along each line from a wall and applying Cauchy–Schwarz. Its largest eigenvalue is at most 12 by bounded incidence. Diagonalize $\Lambda$ temporarily, ignoring the two outer Perron factors. Up to linear and constant terms, the conditional cost on an eigenmode with eigenvalue $\lambda$ is
$$
 \frac{b_{\rm sc}}2\left[
     \sum_{q=0}^{h-1}(x_{q+1}-x_q)^2+
      \lambda\left(\frac{x_0^2+x_h^2}{2}+\sum_{q=1}^{h-1}x_q^2\right)
                         \right].
$$
Put $\gamma_\lambda=2\operatorname{arsinh}(\sqrt\lambda/2)$. Integrating out the interior times gives the endpoint precision with diagonal $A_\lambda$ and off-diagonal $-B_\lambda$, where
$$
     A_\lambda=b_{\rm sc}\sinh\gamma_\lambda\coth(h\gamma_\lambda),
     \qquad
     B_\lambda=b_{\rm sc}\frac{\sinh\gamma_\lambda}{\sinh(h\gamma_\lambda)} .
$$
Indeed the homogeneous interior minimizer has coefficients $\sinh((h-q)\gamma_\lambda)/\sinh(h\gamma_\lambda)$ and $\sinh(q\gamma_\lambda)/\sinh(h\gamma_\lambda)$ on $x_0,x_h$. Substitute it into the endpoint derivative $b_{\rm sc}[(1+\lambda/2)x_0-x_1]$. Linear terms do not affect this precision.

In matrix notation $0\le B\le\alpha A$, where $\alpha=\operatorname{sech}(c' h/\ell)$ for an absolute $c'>0$. The Perron factors add the same positive semidefinite matrix $V$ at each end, so $B\le\alpha(A+V)$. Center the conditional Gaussian and change coordinates at each end by $(A+V)^{1/2}$. Orthogonally diagonalize $(A+V)^{-1/2}B(A+V)^{-1/2}$ on both ends. The resulting independent bivariate Gaussian pairs have precisions with diagonal one and off-diagonals $-r_i$, $0\le r_i\le\alpha$, hence correlations $r_i$. After marginal standardization, conditional expectation multiplies each product Hermite polynomial by the product of the corresponding powers of the $r_i$. This follows from the Gaussian exponential generating function, and the Hermite polynomials span Gaussian $L^2$. Consequently every centered pair of endpoint readings has conditional correlation in absolute value at most $\alpha$. This estimate is uniform in the observed wall values.

Write $P_{\rm sc},U_{\rm sc}$ for the normalized transfer and wall projection in this scalar model. For $f$ at both ends, average the conditional covariance bound using Cauchy–Schwarz. The product of the conditional means costs at most $\|U_{\rm sc} f\|^2$ by time reversal, and the conditional variances cost at most $\alpha\|f\|^2$. Thus
$$
 \boxed{\displaystyle
    P_{\rm sc}^h\le U_{\rm sc}^*U_{\rm sc}
                         +\operatorname{sech}(c'h/\ell) I .}       \tag{6}
$$
Taking $h=\lceil6\ell^2\log n\rceil$ gives error $n^{-\omega(1)}$. This is stronger in order than the error needed in (1). In this comparison the conditional law is Gaussian on hidden lifts. A uniform bound on the cross ratio of the density over arbitrarily large real endpoints is neither used nor asserted.

## 6. The signal that remains visible

Take the mesh limit at fixed spatial side $L$ and fixed time $tL$. From [the exact scalar formula (8)](WILSON_ODD_PRESSURE_TEST.md#4-uniform-reference-pressure) the log partition above bulk is
$$
 F_L(t)=c_* t+\log\Theta\!\left(\frac{t}{2\kappa L^2}\right)
    +3\log\Theta(2\pi^2\kappa t L^2)
    -\sum_{m\in\mathbb Z^3\setminus\{0\}}
                          \log(1-e^{-2\pi |m|t}),
 \qquad \Theta(y)=\sum_{a\in\mathbb Z} e^{-ya^2}.
$$
Every nonlinear summand is convex in $t$. For $t\le1/2$ and $r\ge1/2$, the curvature in (4) from the single oscillator $g(t)=-\log(1-e^{-2\pi t})$ alone is at least
$$
                 g(1/2)+g(3/2)-2g(1)>0 .
$$
This follows by monotonicity of the left and right secants through time one. It holds even with the rotor and all windings omitted from that comparison. With the rotor included, $z(L/2)$ in physical clock notation grows at least as $\Theta(1/(4\kappa L^2))\sim 2\sqrt{\pi\kappa}\,L$. By (2) the two scalar wall records at separation $L/4$ retain this growth in $1+\chi^2$ in the ordered limits. In particular the small error in (6) does not imply decorrelation of the observed walls.

There is also a bounded **local** gapless reading independent of the winding dynamics. Let $g_0$ be a smooth even nonnegative compactly supported function on the line of integral one and put $f(x)=g_0'(x_1)g_0'(x_2)g_0(x_3)$. In a nonwrapping cube about a spatial site use the sine of
$$
                 A_D=D^{-3}\sum_x f(x/D)\Phi_x ,
$$
where $\Phi_x$ is the primitive of the real spatial edge values from the center of the cube. Spatial curls vanish. Oddness in the first two coordinates makes the weights annihilate constants and every affine term exactly, so the reading uses only the perpendicular Gaussian modes of $z$.

At separation $T$ in physical units the covariance of $A_D$ in the stationary line tends, after mesh and then spatial volume limits, to
$$
 C(T)=\int_{\mathbb R^3}\frac{|\widehat f(p)|^2}{2\kappa |p|}
                      e^{-|T||p|}\,\frac{d^3p}{(2\pi)^3} .
$$
Indeed each nonzero orthonormal spatial mode has tick covariance $e^{-|q|\gamma_\lambda}/(2b_{\rm sc}\sinh\gamma_\lambda)$ at separation $q$, by inversion of its tridiagonal temporal precision. The spatial Fourier normalization contributes $n^{-3}$. For $p=2\pi m/L$ fixed, $D\gamma_\lambda\to |p|$ and the total prefactor tends to $1/(2\kappa L^3|p|)$. On principal frequencies $D\sinh\gamma_\lambda\ge c|p|$, and discrete summation by parts gives uniform inverse-power tails of the smooth smearing. This justifies the mesh limit at fixed $L$ and the integral limit by Riemann sums, with an integrable singularity at zero. The same covariance limit holds on the periodic cubes. The transfer factors over the winding and $z$ variables, and the reading ignores the winding and the compact constant mode. On each nonconstant mode the periodic time factor replaces $e^{-|q|\gamma_\lambda}$ by
$$
     \frac{e^{-|q|\gamma_\lambda}+e^{-(n-|q|)\gamma_\lambda}}
               {1-e^{-n\gamma_\lambda}}
$$
by summing the images of the tridiagonal inverse. In physical units $L|p|\ge2\pi$ for every nonzero mode, so this change is uniformly bounded and disappears away from zero momentum as $L\to\infty$. The same integrable tail and small-momentum estimates apply.

The sine covariance is $e^{-C(0)}\sinh C(T)$. Its first term alone has positive spectral weight on every sufficiently small positive energy interval since $\widehat f$ has a nonzero leading multiple of $p_1p_2$ near zero. The remaining terms have nonnegative spectral measures by convolution.

The obstruction concerns the common rectangular spectra, strict positivity of each cut kernel and the wall projection bound. The scalar record contains site angles and real link fields, and (5) is a nonlocal transfer of global winding. These features differ from the gauge-orbit observation and the ordinary local Wilson action used in §§1–2. Ruling out the signal in Wilson theory still requires an estimate on the correlations carried by the actual wall records or independent dynamical information.
