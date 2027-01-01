# A local comparison when the reference period can be longer

28 December 2026 · Finite Wilson inequality · [Equal half periods](WILSON_INDEPENDENT_CUBE_COMPARISON.md) · [Use in a slice](WILSON_LOCAL_CUT_MESSAGES.md)

## 1. A marked interval on two different circles

Let $T$ be the ordinary one-tick symmetric transfer in Perron units on the full slice Haar space. Write $Z(k)=\operatorname{Tr}T^k$. Use a common transverse section, Wilson coefficient and tick size. For any $0\le F\le1$ on the complete internal path of an interval of $w\ge1$ ticks, including both tangential end cuts, let $\mu_L F$ be its expectation at period $L>w$. Allow $F$ to depend on the mesh. Take an **even** comparison period $H>2w$ and put
$$
       g=L-w,\qquad d=H/2-w,\qquad
       0<\theta\le1,\qquad 2(g-\theta d)\ge1 .
$$
Then
$$
 \boxed{\displaystyle
 Z(L)\mu_L F\ \le\
 Z(2(g-\theta d))^{1/2}
 Z(2w)^{(1-\theta)/2}
 [Z(H)\mu_H F]^{\theta/2}.}                                      \tag{1}
$$
Nonintegral powers in $Z$ are spectral and can be bounded by rounding down. In particular there is a positive comparison exponent even when $L<H/2$. No uniform lower bound on an endpoint density is required.

Let $A$ be the kernel given by the $w$ Wilson steps with the mark $F$ inserted, including half potentials at the ends. Then $0\le A\le T^w$ **pointwise**, $\|A\|_{\rm HS}^2\le Z(2w)$ and $Z(L)\mu_L F=\operatorname{Tr}A T^g$. The mark need not be reflection symmetric. For $B=T^d$,
$$
 \sum_i |A_{ii}|^2\lambda_i^{2d}
 \ \le\ \|B^{1/2} A B^{1/2}\|_{\rm HS}^2
 = \operatorname{Tr} A B A^* B
 \ \le\ \operatorname{Tr} A T^{2d+w}=Z(H)\mu_H F .                \tag{2}
$$
Here the entries are in a real orthonormal eigenbasis of $T$ with eigenvalues $\lambda_i\in[0,1]$. In the last inequality expand the integral and erase the reflected mark, keeping the other one. All path weights are nonnegative. Cauchy–Schwarz bounds the trace at $L$ by
$$
       Z(2(g-\theta d))^{1/2}
                  \left(\sum_i |A_{ii}|^2\lambda_i^{2\theta d}\right)^{1/2}.
$$
Hölder interpolation of the sum between exponents $0$ and $2d$ gives (1). For $\theta=1$ one uses (2) directly. With $L\ge H$ and $\theta=1$ the two trace factors outside the marked term can be reduced using $Z(2L-H)^{1/2}/Z(L)\le1$.

## 2. Comparing a small box on a rounded rectangle

Take the ordinary compactness and common-coefficient setup of [the pressure criterion](WILSON_INVARIANT_PRESSURE_RETURN.md#1-inputs-and-list). Use $H=n_*=rD_N$ even, $n/H\to1$ and periods $(n,n,sn,tn)$ with $s\ge1/4,\ t\ge1$ fixed. Let $D$ be a closed box of width $w=H/16$ in all four directions, keeping internal links only. Write $\rho$ for its law on the rectangle and $\sigma$ for its law on the exact periodic four-cube with side $H$. Then on sufficiently fine meshes
$$
              \rho F\le e^C(\sigma F)^{1/64},\qquad
                   0\le F\le1,\qquad C\le C_0 P(1+t),              \tag{3}
$$
where $P=1+Y(1/8;1,1,1)$ and $C_0$ is absolute with the quoted rectangular estimates. A compact bound depending on the fixed shape is enough in the application.

Change the $s$ direction first with $\theta=1/4$, giving $2sn-11H/32$ and limit in width units at least $5/32$. For the other three directions take $\theta=1$ with $2(g-d)=2L-H$. Change the time period second. The four exponents on the marked expectations multiply to $1/64$. For the first change the required limiting log traces have spatial shape $(1,1,t)$ and clocks at least $1/8$. By the ordinary two-axis reading,
$$
       Y(1/8;1,1,t)\le t h(1/8)+Y(t;1,1,1/8)\le 2Pt+O(P).
$$
Indeed $Y(t;1,1,1/8)\le D(1/8,1)=h(1)/8+Y(1/8;1,1,1)$, with $D$ here the [subtracted rectangle](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable). The remaining changes have limiting transverse section $(1,1,1)$. Use compact passage for rounded lengths, monotonicity in the clock and $Z(L)\ge1$. Each application allows all transverse data and hence the same restricted mark.

For $\Lambda=d\rho/d\sigma$, positivity and (3) imply
$$
                      \rho\{\Lambda>e^b\}\le e^{C-b/64}.           \tag{4}
$$
The exceptional event has $\sigma$ probability at most $e^{-b}$. By [the collar calculation](WILSON_COLLAR_DECORATION.md#1-the-likelihood-ratio-uses-just-boundary-links), $\Lambda$ is measurable on a collar including every internal link sharing a plaquette with a link outside $D$. This holds with faces in all four directions, since every plaquette touching the remaining interior is unchanged in the two embeddings. This is the property needed to compare local modifications with the rectangle exterior retained.

