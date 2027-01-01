# An ordinary gap at fixed physical volume from matching tilted midpoints

28 December 2026 · Conditional Wilson estimate for review · [One-cube induction](WILSON_CUBE_PRESSURE_INDUCTION.md) · [Shorter spatial sides](WILSON_RECTANGULAR_SLICE_REPAIR.md) · [Status](WILSON_MIDPOINT_GUIDE.md)

## 1. A bound in all sectors

Let $r\ge64$, $16\mid r$, $H=rD_N$ as in [the cube induction](WILSON_CUBE_PRESSURE_INDUCTION.md#1-inputs-and-conclusion). Assume those single-cube history and repair hypotheses on the actual $H^4$ periodic Wilson lattice. These include substantive estimates at arbitrarily fine depth, not just a finite list of lattice checks. Let $T$ be the symmetric one-tick transfer in Perron units on spatial periods $L_i\ge H$. Include the whole physical space, all electric characters and all momenta. Write $\lambda_2$ for the largest eigenvalue after removal of one Perron vector, with zero for absence. Put $V=\prod_i L_i/H$.

For each $\epsilon>0$ there is a finite $C_{r,\epsilon}$ such that uniformly for the stated periods at all sufficiently fine depths
$$
 \boxed{\displaystyle
              -D_N\log\lambda_2
                      \ge r^{-1}\exp[-C_{r,\epsilon} V^{1+\epsilon}].} \tag{1}
$$
The units are physical inverse length. This bound is positive on every fixed bounded range of spatial sizes above the reference. It decays as volume grows. There is no prior assumption on an energy gap or a symmetry sector in (1).

Alternatively allow $L_i\ge H/4$ under the additional pressure input (1) of [rectangular slice repair](WILSON_RECTANGULAR_SLICE_REPAIR.md), using $V=\prod_i\max(1,L_i/H)$ and allowing the constant to depend on that input. This includes rounded lengths slightly smaller than the reference length.

The earlier [splice estimate (S2)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md#6-the-log-likelihood-and-transfer-gap) already gives a bound of this order for admissible cubes, using their respective histories. Here the geometric extension is to all larger rectangular spatial periods with no new histories, starting at a single fixed reference size. The midpoint calculation below also avoids a truncation of the eigenfunction by its probability under the vacuum law.

## 2. A change of measure which does not charge the rarity of a sign

For the main case use an ordinary ring of period $H$ with $k=H/2$. In the alternative case use period $2H$ with $k=H$. Put
$$
      K=T^k,\qquad S=T^{k/2},\qquad Z=\operatorname{Tr}K^2 .
$$
We use $\log Z\le C_r V$ and the ability to match a full midpoint cut at log cost $C_{r,\epsilon}(m+V)^{1+\epsilon}$ from starting log cost $m$, leaving both end cuts unchanged. These are (1) and (2) of [the induction](WILSON_CUBE_PRESSURE_INDUCTION.md), or (2) and (3) of [the alternative calculation](WILSON_RECTANGULAR_SLICE_REPAIR.md). The two end cuts $x,y$ are opposite each other, and the target cut is halfway along one arc. It is at physical distance at least $r/4$ from either end.

For any nonnegative real unit vector $f$ in slice Haar space with $a_f=\langle f,K f\rangle\ge1/2$, multiply the true ring law $\mu$ by
$$
        D_f(x,y)=\frac{Z f(x)f(y)}{a_f K(x,y)} .
$$
The denominator is positive. The opposite pair has density $K(x,y)^2/Z$ under $\mu$, hence
$$
       \mathbb E_\mu D_f=1,\qquad
       \mathbb E_\mu D_f^2=Z/a_f^2\le4Z .                           \tag{2}
$$
In the resulting law $\nu_f$, the target cut has density $(Sf)^2/a_f$ against slice Haar. In fact the joint density of ends and midpoint $z$ before tilting is $K(y,x)S(x,z)S(z,y)/Z$. The cancellation uses the second arc of the ordinary ring. There is no division by the stationary mass of the support of $f$.

Take any two such vectors $f,g$. Restrict the respective laws to
$$
                 1/16\le D_f\le64Z,\qquad
                 1/16\le D_g\le64Z .
$$
Under each tilted law the lower and upper losses are each at most $1/16$ by (2). Normalize each separately, and start an independent pair. The individual densities against $\mu$ are at most $128Z$. Match the two midpoint cuts with $m=\log(128Z)$. Let $b\le C_{r,\epsilon} V^{1+\epsilon}$ be the output log bound against $\mu$. Each output still has its own original ends and thus its own lower cutoff. Its law is at most $16e^b\nu_f$ or $16e^b\nu_g$ respectively.

Consequently the common midpoint law $\omega$ satisfies
$$
    \frac{d\omega}{dz}\le16e^b\min\{(Sf)^2/a_f,(Sg)^2/a_g\}
                  \le 16e^b (Sf)(Sg)/\sqrt{a_f a_g}.
$$
Integrate to obtain the positive matrix element estimate
$$
             \boxed{\displaystyle
                 \langle f,K g\rangle\ge
                  \frac{\sqrt{a_f a_g}}{16}\,e^{-b}
                         \ge e^{-b}/32 .}                         \tag{3}
$$
Only individual marginal upper bounds are needed, even though the matched law is concentrated on exact equality of two continuous records.

## 3. Applying it to an eigenfunction

Put $q=\lambda_2^k$. If $q<1/2$, (1) follows directly after increasing the constant. Otherwise take a real eigenfunction of $K$ at $q$, orthogonal to the strictly positive Perron vector. Its normalized positive and negative parts are nonnegative unit vectors $f,g$ of disjoint support. Write it as $\alpha f-\beta g$ with $\alpha,\beta>0$. With $c=\langle f,K g\rangle\ge0$ the eigenvalue equations give
$$
   \alpha(a_f-q)=\beta c,\qquad
   \beta(a_g-q)=\alpha c.
$$
Thus $a_f,a_g\ge q\ge1/2$. Since $K$ is a contraction,
$$
             c^2=(a_f-q)(a_g-q)\le(1-q)^2.
$$
Combine with (3) and $-\log q\ge1-q$ to get (1), using $D_N/k\ge1/r$. In particular a sequence of normalized eigenfunctions supported increasingly on rare sets would still obey this bound.

## 4. What the volume dependence allows

For every fixed maximum physical size, taking the mesh to zero retains a strictly positive lower bound on the first ordinary excitation on the corresponding boxes, conditional on the single-cube inputs. For a fixed physical spatial section a convergent finite-volume spectral table therefore has simple leading level. These statements are about the transfer spectrum and do not by themselves identify limiting fields.

Even a law with energies of order the reciprocal spatial side could obey (1) at all large volumes. In particular (1) is much too weak to supply the lower bound of order $Q/r$ in [the sparse invariant tests](WILSON_SPARSE_INVARIANT_RETURN.md). For an infinite-volume proof by that route one still needs quantitative control such as [the finite-record probability estimate](WILSON_FINITE_BAND_PERSISTENCE.md#1-the-experiment), along with all required trajectory and reconstruction hypotheses.

