# Running the action and a marked face as finite polynomials

29 December 2026 · Derivation for review · [Overview](WILSON_COMPACT_GAUSSIAN_FLOW.md) · [Constant fields](WILSON_FLAT_SHIFT_CANCELLATION.md) · [Force estimates](WILSON_RUNNING_FORCE_BOUNDS.md)

## 1. Algebra

Use $T$ for the terminal time, $H_*=2^T$, and the [finite range covariance](WILSON_SMOOTH_LINK_SHELLS.md) $C_s$ at $0\le s\le T$. Fix a single positive face $f$. Put $X(a;g)=g^{-2}(1-\operatorname{Re}U_f(a))$ with the scaled exponential links. Work modulo $g^5$, using [the bare interaction (1)](WILSON_SHORT_GHOST_CYCLES.md#1-statement) denoted by $I^T$. For a polynomial $h$ put $\mathcal H_s h=\exp(\frac12 C_s:\nabla^2)h$. This is the algebraic Gaussian contraction on finitely many coordinates. With translation-invariant sums first on an arbitrarily large torus define
$$
 \begin{aligned}
     I_s&=-\log\mathcal H_s\exp(-I^T),\qquad F_s=\nabla I_s,\\
     f_s&=\frac{\mathcal H_s(X\exp(-I^T))}
                       {\mathcal H_s\exp(-I^T)} .
 \end{aligned}                                                       \tag{1}
$$
The mark in $f_s$ is kept fixed. Since $I^T$ has no term of order zero, all formal exponentials, logs and reciprocals in these expressions terminate in the quotient. There is no integration of an exponentiated truncated interaction in a probability estimate.

By differentiation of (1), on each interval of the covariance path,
$$
 \begin{aligned}
 \dot I_s&=\tfrac12\dot C_s:\nabla^2 I_s-\tfrac12 F_s^*\dot C_s F_s,\\
 \dot F_s&=\tfrac12\dot C_s:\nabla^2 F_s-\nabla F_s\,\dot C_s F_s,\\
 \dot f_s&=\tfrac12\dot C_s:\nabla^2 f_s-\nabla f_s\,\dot C_s F_s
                      \qquad\bmod g^5 .                             \tag{2}
 \end{aligned}
$$
Here $F_s$ is a column, $\nabla F_s$ its symmetric derivative. The initial values are $I^T,F^T,X$ modulo $g^5$. The equation for the mark also follows by adding a formal parameter times $X$ to $I^T$ and taking its linear coefficient.

Write $F_{n,k}(s)$ and $f_{n,k}(s)$ for the terms of order $g^n$ and field degree $k$ without their factors of $g^n$. Use $F_n,f_n$ for the full order $n$. Each insertion of the Hessian term lowers field degree by two, while the quadratic term uses strictly smaller orders in $g$. Thus the equations for these coefficients can be integrated successively, first by increasing $n$, then decreasing $k$. All coefficients are real. They are local for $F_s$ and $f_s$ in the following precise sense. Each link output of $F_s$ uses only a fixed multiple of $H_*$ around it, and likewise for $f_s$ around its mark. This follows inductively from (2), since each application of $\dot C_s$ has range $O(2^s)$, every bare derivative uses $O(H_*)$, and the number of successive integrations is bounded independently of $T$. In a term made entirely from local plaquette or Haar coefficients the range is $O(2^s)$ at time $s$. In particular the coefficients stabilize exactly as the auxiliary torus grows. All counts and absolute sizes are at most polynomial in $B$ for our sizes.

The degrees for $F_n$ are at most $n+1$ of parity $n+1$, for $f_n$ at most $n+2$ of parity $n$. These rules follow from the bare degrees and (2). Common color equivariance forbids a constant term for the force and common color invariance forbids a linear term in the mark. Constant terms of the mark do occur. The order zero mark is
$$
                  f_0(s)(a)=\tfrac12|(da)_f|^2+c_0(s),\qquad
          c_0(s)=\tfrac32(d C_s d^*)_{ff},                           \tag{3}
$$
where the entry on the right uses one color. The action polynomials preserve translation invariance and the simultaneous coordinate inversion described at the end of the [bare calculation](WILSON_SHORT_GHOST_CYCLES.md#4-bare-coefficients-on-smooth-inputs).

## 2. A deterministic norm for the estimates

For $r\ge1$ let $\mathcal B_r$ consist of real link fields $x$ with all entries and ordinary coordinate differences of orders $j=0,1,2$ bounded by $r^{-1-j}$, using component norms. For a polynomial $p$ take $N_r(p)$ to be the supremum of the absolute output on this set, including the supremum over link outputs for a translation-invariant force. These norms can be taken on a periodic auxiliary cube of fixed sufficiently large multiple of $H_*$, or on the full grid. In local estimates a smooth input on a fixed larger domain may be multiplied by a smooth cutoff equal to one on the required stencils with derivatives of orders $j\le2$ bounded by $C H_*^{-j}$. This changes the estimates by fixed constants for $r\le H_*$. Homogeneous pieces of fixed degree have the same bounds separately up to constants by polynomial interpolation under scalar multiplication. Their polarized versions on inputs of the same norm are bounded by a fixed multiple, by expanding on sums of these inputs. In particular for degree $k$,
$$
        N_r(p)\le (u/r)^k N_u(p)\quad(1\le u\le r).                \tag{4}
$$

At time $s$ put $r=2^s$. On the relevant sets of diameter $O(H_*)$, for $\ell=\log(2B)$ and uniformly bounded degrees we have
$$
 \begin{aligned}
 N_r(\dot C_s:\nabla^2p)&\le C\ell^C N_r(p),\\
 \sup_{x\in\mathcal B_r}\|\nabla p(x)\dot C_s\|_{\infty\to\infty}
                         &\le C r^3 N_r(p),\\
 N_r(\nabla p\,\dot C_s q)&\le C r^3 N_r(p) N_r(q).                 \tag{5}
 \end{aligned}
$$
For the first, contract the second derivative with two copies of a Gaussian with covariance $\dot C_s$. The Gaussian is in $\mathcal B_r$ up to a random multiple with all fixed moments $O_p(\sqrt\ell)$ by the variance estimates (2) of the filter calculation and the union bound on Gaussian tails. Use the cutoff observation above if needed. For the second, any input of sup norm one sent through $\dot C_s$ belongs to $C r^3\mathcal B_r$ by the absolute derivative sums there. Apply polarization. The third line follows directly. The operator norm in the second line controls the absolute sum of each row, even for the marked scalar.

An input with only the separate moment bounds (6) of the filter calculation can also be used in these polynomial estimates. Over polynomially many entries and differences take the maximum at cost $O_p(B^\eta)$ for any fixed $\eta>0$, by fixed higher moments chosen sufficiently large. For any fixed finite list of products this slack can be taken arbitrarily small on the entire product. We keep this loss separate from logarithms.

