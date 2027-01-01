# Transporting a local color rotation against a real one-form

29 December 2026 · Proposed proof for review · [Overview](WILSON_STRETCHED_COLOR_COST.md) · [Estimates](WILSON_TRANSPORTED_ROTATION_BOUNDS.md)

## 1. Setup and time-dependent rotations

Use $B=\sqrt b,\ g=B^{-1},\ \delta=10^{-5},\ t_B=B^\delta,\ S=e^{t_B},\ T=\log_2 S,\ N=\lceil B^{4\delta}\rceil$ and an open cube $P$ centered about a root $0$ with side $L\asymp S^{4/3}$. All columns and stencils below start within distance $C S$ of the root and use at most $C(N+4)^2 S$ of additional margin. This fits inside $P$ for large $B$. Use a smooth cutoff $\chi$ supported on the rooted Wilson chart with each scaled sup norm at most $B^{1/10}$ as in [the uniform iteration](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup). In this step the probability $q$ of $\chi<1$ need not yet be small.

Choose an imaginary unit quaternion $e$, and let $Jw=[e,w]=2e\times w$ on all the color slots. Take a smooth function $h$ with $0\le h(z)\le z_+$, zero for $z\le1$ and equal to $z$ for $z\ge3$. At time $s\in[0,T]$, with $r=2^s$, put
$$
     \phi_s(y)=\frac1{t_B}h\!\left(t_B-\log\sqrt{r^2+|y|^2}\right).
$$
In particular $\phi_0(0)=1$ and $\phi_T=0$ for large $B$. Write $\Phi_s$ for scalar multiplication by this function on vertices and by its endpoint average on links. Write $\widehat\Phi_s$ for its value at the center of a column label in [the local factorization](WILSON_COMPACT_SHELL_COLUMNS.md#1-a-factorization-with-local-columns). These matrices are identical across all paired color slots and across paired ghost species. The field variation will be
$$
              X_s=J\Phi_s Z_s,\qquad \dot X_s=J\dot\Phi_s Z_s .
$$
The dot in this formula denotes only explicit time dependence at fixed fields. Rounding the center of a column label by a bounded amount is harmless. The use of $r^2$ in the profile keeps $X_s$ smooth at the current length even at the origin.

Let $\alpha$ be a real smooth one-form in the initial link logs, extended by zero in the odd coordinates. Work with the fixed frames and any exterior data as parameters. We use [equations (1)–(7) for earlier derivatives](WILSON_PAST_DERIVATIVE_TRANSPORT.md), in particular $b_s=\dot A_s F_s,\ (L_s)_k^j=\partial_k b_s^j,\ W_s=T_{0,s}\alpha$. In products with a tangent use $X_s L_s$ in the order indicated. Set
$$
 \begin{aligned}
   \mathscr H(s)&=\mathbb J_\chi\left[\sum_i X_s^i W_{s,i}\right],\\
   B_s&=K J \widehat\Phi_s\Omega K^t,\qquad
   D_s^0=J(\Phi_s K-K\widehat\Phi_s),\qquad
   D_s^1=D_s^0\Omega K^t .
 \end{aligned}                                                       \tag{1}
$$
Column rotations act by the same matrix $J$ on each copy of color. The superscripts on $D_s^0,D_s^1$ are labels only. Then
$$
    J\Phi_s\dot A_s=B_s+D_s^1,\qquad
        B_s^{ik}=-(-1)^{p_i p_k}B_s^{ki}.                            \tag{2}
$$
This uses $J^t=-J$ and the symmetry on even and antisymmetry on odd coordinates of $\Omega$. Both parts use only interior rows and columns. Even though the one-form may depend on all initial links, one may truncate its **output support** outside distance $L/4$ of the root. In (1) this has no effect by the finite ranges of the intervening matrices, also for the differentiated products below.

## 2. Formula

For all products of running coefficients take the sum through **total** order $N$, denoted here by $[\ ]_{\le N}$. This order ignores the probability, the cutoff, the fields themselves, $\rho_s$ of [the column formula (6)](WILSON_COMPACT_SHELL_COLUMNS.md#2-a-formula-on-columns-at-the-last-time), and $\alpha$ with its derivatives. Integrals of random-field expressions always mean integrals of joint moments at finitely many specified times. Define
$$
 \begin{aligned}
   V_s &= J\dot\Phi_s Z_s+J\Phi_s b_s-X_s L_s
                    -D_s^1 F_s-D_s^0\Omega\rho_s,\\
   \mathcal B_s^{ja}
       &=\sum_{ik} B_s^{ik}(T_{0,s})_k^j(T_{0,s})_i^a ,
 \end{aligned}                                                       \tag{3}
$$
where $j,a$ on $\mathcal B$ are even. In particular the order of the two possibly odd factors in $\mathcal B$ is fixed. Then
$$
 \boxed{\begin{aligned}
 \mathbb J_\chi\left[\sum_i (J\Phi_0 a)^i\alpha_i\right]
    ={}&\int_0^T\mathbb J_\chi\!\left[
        \tfrac12\sum_{ja}[\mathcal B_s^{ja}]_{\le N}
                         (\partial_j\alpha_a-\partial_a\alpha_j)
                   -\sum_a[(V_s T_{0,s})^a]_{\le N}\alpha_a
                              \right]ds+\mathcal E .
 \end{aligned}}                                                       \tag{4}
$$
Below we specify exactly what is included in $\mathcal E$.

For fixed earlier times in $W_s$, apply the mixed-test derivative (2) of the earlier derivative proof to the linear $X_s$. Differentiating the ordered integration domain of $W_s$ contributes $-[L_s W_s]_{\le N}$. At a coincident endpoint the joint moments use the same current fields. The result is
$$
 \mathscr H'(s)
  =\mathbb J_\chi\!\left[\sum_i\left(\dot X_s^i W_{s,i}
                          -X_s^i [L_s W_s]_{\le N,i}\right)\right]
       +\sum_{ik}(B_s^{ik}+(D_s^1)^{ik})P_k(s,W_{s,i}).             \tag{5}
$$
The derivative in $P_k$ includes the zero-time one-form. There is no factor of time increment multiplying the Euler derivative of the integration domain. Formula (5) holds off integer times and integrates over them by continuity. At fixed $B$ differentiation here can be done under each ordered integral by the finite Gaussian moment formula and smoothness on the chart.

For $D_s^1$ use [the column identity (5)](WILSON_COMPACT_SHELL_COLUMNS.md#2-a-formula-on-columns-at-the-last-time) exactly, obtaining the term with $-D_s^0\Omega\rho_s$. In particular this part does **not** differentiate the one-form in the resulting expression. For $B_s$ split $P_k$ into the polynomial force and the remainder $D_k$ of the earlier derivative proof. The force gives $B_s F_s=J\Phi_s b_s-D_s^1 F_s$. For the remainder use the earlier iteration (4) there. Its first-derivative terms through order $N$ give $-\mathfrak D_{s,k}W_{s,i}$ under $\mathbb J_\chi$. Contracting against $B_s$ changes this to the negative of the first term in (4), by the graded cancellation (7). All other terms in (5) now give the velocity $V_s$ through order $N$. Finally $\mathscr H(T)=0$ and $\mathscr H(0)$ is the left side of (4). Integrate the negative of (5).

The remainder $\mathcal E$ is defined by retaining with their actual integration signs the following pieces omitted in (4).

* In the earlier iteration for $B_s$, keep the terminations in $E_0$, $\chi'$, $R$ and the first node above order $N$ evaluated with the full $D_k$ in (1) of the earlier derivative proof.
* Keep products of $B_s F_s$ with $W_s$ above total order $N$. The integration-domain derivative in (5) was truncated already. The decomposition of $B_s F_s$ is made with the same total order on both pieces.

These rules give an exact identity when all such terms are included. Their estimates and those of the two surviving expressions require separate arguments. In particular mere smallness of the untransported force as a power of $g$ would be insufficient over this volume. The point of (3) is that a **constant** rotation gives $J b_s-(JZ_s)L_s=0$ by color equivariance in every order. Variation of the rotation over the support of a current coefficient will be used before absolute estimates.

