# A comparison posterior defined smoothly at every observation

27 December 2026 · Proof for review · [Stack geometry](WILSON_PINNED_ENERGY.md) · [Sampling](WILSON_AVERAGED_STACK.md) · [Localized relaxation](WILSON_LOCALIZED_RELAXATION.md)

## 1. Data and comparison

Consider the [actual normalized Wilson stack](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) on a periodic four-dimensional rectangle, $N=2^J$, $J\ge1$. Work in the simultaneous tree section and retain any deterministic subset $F$ of its lower free links as well as the last field $V$. Write $I$ for the remaining free links and $D=(V,U_F)$. In what follows $P$ denotes a polynomial $C N^a$ allowed to increase a fixed number of times, independently of all periods and of $F$. All statements about probabilities of the data refer to their **original** sampling law.

We construct a positive comparison density on $U_I$ for **every** $D$. It agrees with the true factors outside a small neighborhood of specified exceptional cells. For any $D$ it satisfies the [block gap theorem](WILSON_PINNED_RELAXATION.md#1-theorem) with one choice of the update geometry independent of $D$. The comparison is a device for studying the unmodified law.

Denote by $\bar U(V)$ the copy to cell-crossing links from [the local reference construction](WILSON_PINNED_ENERGY.md#2-reference-and-local-comparison). Use the numbers
$$
 t_x=\eta^{-2}\left(\sum_{f\text{ final at }x}|1-V_f|^2
                   +\sum_{e\in F\text{ at }x}|U_e-\bar U_e(V)|^2\right),
 \qquad \mathcal B=\{x:t_x\ge1/4\} .                                  \tag{1}
$$
Here $\eta$ is a sufficiently small inverse polynomial, fixed before $b$. In particular for $b\ge P$,
$$
                  \Pr(A\subset\mathcal B)\le e^{-b |A|/P}              \tag{2}
$$
for every deterministic cell set $A$. Indeed each affected cell contributes at least $b\eta^2/4$ to the untransformed part of [the simultaneous energy sum](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables). Apply its exponential moment and increase $P$.

Write $h$ for either a Wilson face price or a pin price, $x_h$ its cell and $\chi_h$ its radial factor $\chi_b(t)$ at that pin, one for Wilson. Strip the data-independent factors $w(b\alpha)^{-1}$ from all pin densities. The resulting price in the negative log is $L_h=b h-\log\chi_h$. Choose an absolute constant $A_0$ such that
$$
                   0\le L_h\le b A_0\qquad (b\ge1).
$$
The upper bound follows from bounded prices and $\chi_h\ge C^{-1}(1+b)^{-3/2}$. The combined price is smooth even at zero mean, since it uses the integral normalization of a smooth likelihood.

Take a fixed smooth $\rho\colon[0,\infty)\to[0,1]$ equal to one up to one and zero from two onwards. Use a fixed absolute $R_0$ sufficiently large for all comparison lists and local frames in the geometry proof. Set
$$
 a_h=\prod_{d(z,x_h)\le R_0}\rho(t_z),\qquad
 d_x=1-\prod_{d(z,x)\le 3R_0}\rho(4t_z),\qquad
 q_x(U)=\tfrac12\sum_{e\in I\text{ at }x}|U_e-\bar U_e|^2 .
$$
For both products use all cells in the indicated cover ball, with multiplicity on short tori. This permits repetition of periodic solutions on larger tori. The use of $d_x$ for an anchor coefficient is distinct from the distance $d(z,x)$. Define
$$
 \begin{aligned}
       L^\circ &= \sum_h(a_h L_h+(1-a_h)bA_0)+b\sum_x d_x q_x,\\
       H^\circ &= \sum_h(a_h h+(1-a_h)A_0)+\sum_x d_x q_x .           \tag{3}
 \end{aligned}
$$
The superscript refers to the comparison. In particular $L^\circ=bH^\circ-\sum_h a_h\log\chi_h$. Denote the normalized posterior by $\nu_D^\circ$ and the true one by $\nu_D$. We have the pointwise inequalities
$$
             0\le L^\circ-\sum_h L_h\le P b\,|\mathcal B| .           \tag{4}
$$
They hold before integration. Changes occur only in a fixed enlargement of $\mathcal B$. The formulas are gauge covariant on the section, and all data derivatives of the cutoffs of fixed order are polynomially bounded, since the sums are over a fixed number of cells with polynomially many links.

## 2. Coercivity and a smooth center

At an active price $a_h>0$, all nearby final plaquettes and constrained link deviations in (1) are $O(\eta)$. In its local frame the constrained links therefore differ from identity by $O(\eta)$. At a cell with $d_x<1$, every price in the comparison lists for its free links has $a_h=1$, since $t_z<1/2$ throughout the larger neighborhood. These two implications are why there are two cutoffs.

For an arbitrary center $Z$ in the remaining links with $\|Z-\bar U_I\|_\infty\le s$ use left logs $\xi_e$ of length at most $\pi$ there. If $s,\eta$ are sufficiently small inverse polynomials, then
$$
 \begin{split}
 P^{-1}\sum_{e\in I}|\xi_e|^2
 &\le H^\circ(\exp(\xi)Z,D)-H^\circ(Z,D)
                           -\mathrm d_I H^\circ(Z,D)[\xi]\\
 &\le P\sum_{e\in I}|\xi_e|^2.                                        \tag{5}
 \end{split}
$$
For active prices the proof of [the centered comparison (5)](WILSON_PINNED_ENERGY.md#3-subtracting-linear-terms-before-summation) applies with zero displacement at every constrained link. It compares the centered price to the price of the displacement at identity within $C(\eta+s)$ times the local sum of squares. For an anchor it compares to $\tfrac12\sum|1-\exp\xi_e|^2$ within $Cs$ times that sum of squares, without needing plaquette control. Multiply respectively by $a_h,d_x$. The negative parts have sum at most $P(\eta+s)\sum|\xi_e|^2$. For $d_x=1$ the anchor alone pays for the links at the cell up to this error. For $d_x<1$ use the trivial-field reconstruction on the list with displacement zero on $F$. That list consists entirely of full-strength terms. Counting overlaps and absorbing the errors gives (5). This argument also covers a cell having no variable in $I$.

At $\bar U_I$ the gradient in the free links is at most $P\eta$ in maximum norm, by the active frames and the zero anchor gradients. The Hessian is bounded between $P^{-1}$ and $P$ by (5). On a small product chart the free derivatives have fixed range and polynomial bounds, since every active mean there has length at least $1/2$. These polynomial bounds on **free** derivatives are independent of negative powers of $\eta$. As in [the stationary iteration](WILSON_PINNED_ENERGY.md#4-solving-for-the-center), take $s$ small enough for contraction with the fixed inverse Hessian at the lift, then take $\eta$ small enough to map the chart inside itself. This gives a unique absolute minimum $U^\circ_*(D)$ by (5), and
$$
 P^{-1}\sum_e|U_e-U^\circ_{*,e}|^2
 \le H^\circ(U,D)-H^\circ(U^\circ_*,D)
 \le P\sum_e|U_e-U^\circ_{*,e}|^2 .                                  \tag{6}
$$
The Hessian stays between polynomial bounds on a small inverse-polynomial box of free coordinates there.

The center is smooth in all the data. Indeed, near the graph of the center, a mean of length less than $1/2$ occurs only for an identically inactive price locally, by taking the preceding chart and thresholds with strict slack. The free Hessian has an exponentially decaying inverse by the geometric series of the stationary argument. Now one may include inverse powers of $\eta$ in the polynomial bounds for derivatives **in the data**. Implicit differentiation at every fixed order gives a bound $P\exp(-\operatorname{diam}/P)$ for a center derivative, using the location of the differentiated center link as well as all data indices in the diameter. Each product of inverse entries connects the marks through finitely many local derivatives, and summation after decreasing the exponential rate costs a polynomial.

## 3. Uniform comparison dynamics

Use a translated packing doing true conditional resampling **for the comparison density**. The following verifications allow direct use of [the local block bounds](WILSON_BLOCK_BURN_IN.md) and [the relaxation proof](WILSON_PINNED_RELAXATION.md).

* Complete the outside of the interaction layer by $U^\circ_*$. The ratio estimates in the local heating proof use (6) and the unchanged Haar measure on the remaining links. For each active pin the factor $\chi_h^{a_h}$ lies between $\chi_h$ and one and is bounded below by an absolute constant near the local center. An active pin at a small mean requires a fixed-size deviation. Inactive factors cost nothing in this comparison. Thus (1)–(5) of the local proof hold with new polynomials. In particular $\mathbb E_{\nu_D^\circ}\exp(bY_x/P)\le e^P$ for $Y_x$ the sum in (6) at $x$.
* On a box of good logs about this center, the true comparison potential including Haar has free Hessian at least $b/P$, and mixed block-to-layer Hessian norm at most $Pb$. Active log normalizers and their first two free derivatives are bounded on each stencil there. Outside that box the unrestricted layer TV estimate still holds by the global $Pb$ bound on first free derivatives of the combined prices and anchors.
* The sites, assigned by final cell, may have different numbers of free coordinates. The update probability and outside-layer incidences concern only their **locations**. Use the common polynomial upper bound on the number of coordinates. The block proof therefore gives a side $L\le P$, interaction radius $R$, and absolute $\gamma>0$ for every $D$, with the same constants in [the Hamming bound (4)](WILSON_PINNED_RELAXATION.md#4-exact-matching-and-the-root-of-the-contraction). The update geometry can be fixed before $D$ is specified.

In particular, after $3T$ steps with $T=\lceil A\log b\rceil$ and $A$ absolute, a discrepancy at one site gives expected Hamming distance at most $b^{-1/2}$. All estimates here are for the comparison system. The [localization argument](WILSON_LOCALIZED_RELAXATION.md) uses them in regions where the **actual** update has exactly the same kernels.
