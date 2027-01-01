# The smoothed Wilson price polynomial after removing the constants

29 December 2026 · Proof for review · [Polynomials](WILSON_RUNNING_POLYNOMIALS.md) · [Force](WILSON_RUNNING_FORCE_BOUNDS.md) · [Application](WILSON_BEYOND_ROOT_PRICE.md)

## 1. Statement and first order

Use the notation of [the running polynomial calculation](WILSON_RUNNING_POLYNOMIALS.md#1-algebra) and $r=2^s\le H_*=2^T$, $u=2^v$ at earlier times. For each order write $\bar f_n(s)=f_n(s)-f_n(s)(0)$ for the nonconstant polynomial. These constants are independent of the exterior law. We claim
$$
 \boxed{\displaystyle
 N_r(\bar f_n(s))\lesssim_\ell r^{-4+\gamma_n},\qquad
 (\gamma_0,\gamma_1,\gamma_2,\gamma_3,\gamma_4)=(0,0,1,1,2).}        \tag{1}
$$
The order zero polynomial after subtraction is exactly $|(dx)_f|^2/2$. The order-one polynomial can have only degree three. Its bare value is the inner product of $(dx)_f$ and a local quadratic, hence has size $O(r^{-4})$ for $x\in\mathcal B_r$. At earlier times the source is
$$
                -\nabla f_0(v)(x)\,\dot C_v F_1(x)
                   =-(dx)_f\cdot (d\dot C_v F_1(x))_f.
$$
Use the first-difference row sum $O(u)$ of $\dot C_v$ and $|F_1(x)|\le C r^{-3}$ from the bare estimates, giving $C u r^{-5}$ and hence $C r^{-4}$ after integration. This avoids a loss from rescaling the full term only by its cubic degree.

## 2. Quadratic terms of order two

The degree-four term has
$$
                   N_r(f_{2,4}(s))\lesssim_\ell r^{-4}.
$$
Indeed its sources are $-\nabla f_1\dot C_v F_1$ and $-\nabla f_0\dot C_v F_{2,3}$. Each has $N_u$ bound $C\ell^C u^{-4}$ by [the norm rules (5)](WILSON_RUNNING_POLYNOMIALS.md#2-a-deterministic-norm-for-the-estimates) and [the force bounds](WILSON_RUNNING_FORCE_BOUNDS.md). Apply the degree-four factor $(u/r)^4$ for integration. The bare term is local quartic. All inputs of this degree-four term are within $O(u)$ of the mark at time $v$, since no determinant or Haar terms occur in it.

The remaining nonconstant polynomial of order two has zero initial value and equation
$$
       \dot f_{2,2}(v)=
         \tfrac12\dot C_v:\nabla^2 f_{2,4}(v)
                         -\nabla f_0(v)\,\dot C_v F_{2,1}(v).        \tag{2}
$$
On $x\in\mathcal B_r$ the second term has size at most $C\ell^C r^{-2} u\,(u/r)u^{-3}=C\ell^C r^{-3}/u$. Here the leading derivative uses $dx$ and a curl of the covariance, and the linear force uses the rescaling estimate with the improved order-two bound. At a constant input this second term is zero.

For the first term of (2), denoted $H_v$, the bound on $\mathcal B_u$ is $C\ell^C u^{-4}$ and the range is $O(u)$. Let $c$ be the field constant in each direction given by the corresponding entries of $x$ at the mark base. On a sufficiently large ball of radius $C u$, $x-c$ and its first two differences are bounded by $C u/r^2,C/r^2,C/r^3$. After a cutoff as in §3 of the force proof this puts the difference in $C(u/r)^2\mathcal B_u$ on the relevant inputs. Both $x$ and $c$ belong to $(u/r)\mathcal B_u$. By polarization,
$$
        |H_v(x)-H_v(c)|\le C\ell^C (u/r)^3 u^{-4}.
$$
The integral therefore costs at most $C\ell^C r^{-3}$. Since the other source is zero on $c$, the integral of $H_v(c)$ itself equals $f_{2,2}(s)(c)$. By [the marked cancellation (1)](WILSON_FLAT_SHIFT_CANCELLATION.md#1-the-statement) this has size $O(r^{-4})$. This proves (1) at order two.

## 3. Higher terms and constants

Proceed in orders $n=3,4$ and decreasing degrees. The sources from lower orders have bounds $C\ell^C u^{-4+\gamma_i+\delta_j}$ for $i+j=n$ and $j>0$ by the norm rules applied to the nonconstant pieces, with the force loss $\delta$ from the force proof. Here $\gamma_i+\delta_j\le\gamma_n$. The same-order Hessian term has the desired size by induction down the degrees. All nonconstant degrees satisfy $k\ge 4-\gamma_n$ since at order three the linear term is forbidden by color, and at order four only even degrees occur. Thus the time integral satisfies (1) by degree rescaling. The local bare terms satisfy the estimate directly.

The constant for odd $n$ is zero by parity of field degree. Besides the explicit order-zero constant, the two constants can be estimated uniformly in $s$ by integrating $\tfrac12\dot C_v:\nabla^2 f_{n,2}$ at zero. No product of first derivatives in (2) of the polynomial calculation has a constant part, since the force vanishes at zero. The estimates above allow powers of $\ell$ arising from the maximum over the full patch, so by themselves give bounds $C\ell^C$ for these integrals. Only the nonconstant estimates (1) are needed for centering.

