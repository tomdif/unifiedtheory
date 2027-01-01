# Entropy loss in one ordered heat-bath sweep

26 December 2026 (New York) · Proof for review · [Product comparison](WILSON_UNPINNED_RATIO.md) · [Diffusion version](WILSON_LOCAL_FLOW_GAP.md) · [Pressure criterion](WILSON_PROJECTED_PRESSURE_DENSITY.md)

## 1. Finite-volume inequality

Let $\mu\propto e^{-H}$ on a finite product of compact Riemannian manifolds without boundary. Use product volume as reference and a smooth real Hamiltonian. For sites $i\ne j$ set
$$
 C_{ij}=\sup_{x_{-j}}\operatorname{diam}_{x_j}\{\nabla_i H(x)\}.
$$
Here $x_i$ is fixed while $x_j$ varies, so the two vectors being compared lie in the same tangent space. Let $P_j$ replace the value of a function by its conditional mean given all sites other than $j$. Number the sites in **any** desired order of updating. Write
$$
 C^+_{ij}= C_{ij}\,\mathbf 1_{\{j>i\}},\quad
 M=\|C^+\|_{\ell^2\to\ell^2},\quad
 S=P_N\cdots P_1.
$$
Use zero diagonal. An upper bound for $M^2$ is the product of the maximal row sum and the maximal column sum. For probability densities with respect to $\mu$ put
$$
 D(f)=\mu(f\log f),\qquad
 I_i(f)=\mu\left(\frac{|\nabla_i f|^2}{f}\right),
 \qquad I(f)=\sum_i I_i(f).
$$
The conclusion for a smooth strictly positive input is
$$
 \boxed{\displaystyle
      I(Sf)\le\frac{M^2}{2}\,[D(f)-D(Sf)] .}                       \tag{1}
$$
In particular no high-temperature smallness condition on $M$ is needed. If the **output** satisfies $D(Sf)\le I(Sf)/(2\lambda)+b$ for $\lambda>0$, then
$$
 \boxed{\displaystyle
        D(Sf)\le \kappa D(f)+(1-\kappa)b,\qquad
        \kappa=\frac{M^2}{M^2+4\lambda}.}                           \tag{2}
$$
A log-Sobolev inequality with $\operatorname{Ent}_\mu(u^2)\le(2/\lambda)\mu(|\nabla u|^2)$ gives this input with $b=0$. It suffices to check the displayed inequality on the orbit from the chosen initial density. Invariant inputs and a product action of isometries preserving $\mu$ yield invariant outputs, since each conditional mean commutes with the action. In that case an inequality restricted to invariant functions is sufficient. This includes the ordinary local gauge group acting by left and right translations at links, provided the initial density is invariant.

### Proof

For $g$ the density immediately before step $j$, put $h=P_jg$ and
$$
     \delta_j=D(g)-D(h)=\mu\left(g\log\frac{g}{h}\right)\ge0 .
$$
The step is exact resampling from the conditional distribution under $\mu$, since $P_j$ is self-adjoint in $L^2(\mu)$. It resets $I_j(h)=0$. For $i\ne j$,
$$
 \nabla_i h=P_j\nabla_i g - P_j\big[(g-h)\nabla_i H\big].
$$
After division by $\sqrt h$ the first term has $L^2(\mu)$ norm at most $\sqrt{I_i(g)}$ by conditional Cauchy–Schwarz. For the second term compare the conditional law to that tilted by $g/h$. The difference of the means of $\nabla_i H$ has norm at most $C_{ij}$ times their total variation distance, by testing every unit direction and subtracting a constant. The square of the distance is at most half their relative entropy. For completeness, project to the event on which $g/h\ge1$. Jensen bounds the entropy below by the binary entropy divergence. Its second derivative in the first parameter is at least four and its minimum is zero at equality of the parameters, giving the factor two. Restoring $\sqrt h$ and integrating gives
$$
              \sqrt{I_i(h)}
          \le \sqrt{I_i(g)}+C_{ij}\sqrt{\delta_j/2}.                \tag{3}
$$
From the reset at $i$ only steps $j>i$ contribute. Take the $\ell^2$ norm over $i$, use $M$ and telescope the sum of the $\delta_j$. This proves (1). Substitution and rearrangement give (2).

For sharper constants one can replace $C_{ij}^2/2$ in the squared cost in (3) by $2v_{ij}$ if each centered unit component of $\nabla_iH$ under the single-site conditional law at $j$ has log moment generating function at most $v_{ij}t^2/2$ for every real $t$, uniformly in the exterior. Indeed the entropy inequality gives a mean shift at most $\inf_{t>0}\{\mathcal D/t+v_{ij}t/2\}=\sqrt{2v_{ij}\mathcal D}$ with conditional entropy $\mathcal D$. Use $2\sqrt{v_{ij}}$ in place of $C_{ij}$ in (1).

## 2. Propagation at one range per sweep

Assume the opposite collars of the [product comparison](WILSON_UNPINNED_RATIO.md) are at circular temporal distance $s$ from one another in the $2n$ law. Write $\Sigma$ for their union. Suppose every conditional distribution at a site only uses sites at temporal distance at most $r$, with $r\ge1$ an integer. No bound on spatial range is necessary for the next argument. Keep one order in all sweeps, sorting the sites by **increasing** distance to $\Sigma$, with arbitrary tie breaking including within a time slice.

Let $k\ge1$ satisfy $2kr<s$. If the initial law has independent restrictions to the two closed $kr$-neighborhoods of the collars, after $k$ sweeps the opposite collars are independent. Here is the dependency argument. Sample every conditional from its own fresh independent random seed. The outputs on a collar depend on earlier updates in the same sweep by paths along which the distance to $\Sigma$ is nonincreasing. Crossing to an input of that sweep can increase this distance by at most $r$. Thus, traversing the sweeps backwards, the distance in the $j$-th sweep visited is at most $(j-1)r$ until reaching its input, where it is at most $jr$. The two $(j-1)r$-neighborhoods are farther than $r$ apart by $2kr<s$, so an earlier-update path in that sweep cannot switch collars. A step to its input stays in the corresponding $jr$-neighborhood. This gives disjoint seeds and independent initial restrictions. The order is important. An unrestricted sequential sweep around the time circle need not have this property.

Take the actual periodic law $\mu$ on the $2n$ torus, and allow the compatible gluing errors of (4) in the product comparison. The trial density is $S^k f_0$. If (2) holds on the orbit with the same $\lambda,b$, then
$$
 \boxed{\displaystyle
   \log\frac{Z(2n)^2}{Z(4n)}
     \le 2\kappa^k D(f_0)+2(1-\kappa^k)b+2\epsilon_2+\epsilon_4 .}   \tag{4}
$$
For a nonuniform defect $b_j$ at sweep $j$, replace the second term by $2(1-\kappa)\sum_{j=1}^k\kappa^{k-j}b_j$. Without the log-Sobolev assumption there is the alternative bound
$$
     \log\frac{Z(2n)^2}{Z(4n)}
      \le 2\log \langle f_0,(S^k)^* S^k f_0\rangle_\mu
                           +2\epsilon_2+\epsilon_4,                 \tag{5}
$$
by Jensen under $S^k f_0\,d\mu$. This is a forward and reverse sweep, with no reversibility assertion for $S$ itself.

Use as input the independent halves centered on the two collars. If $W$ is the sum of Hamiltonian terms cut at the two interfaces, then $f_0=e^W/\mu(e^W)$ has $D(f_0)\le\operatorname{osc}W$. With bounded total interaction strength per site and fixed temporal range this costs $O(L^3)$ for spatial side $L$. All Wilson plaquette terms are gauge invariant individually. Under the invariant version the entropy estimate is needed only for the successive gauge-invariant densities generated from the cuts. Only the unpinned periodic $2n$ measure enters that estimate.

## 3. Size and interpretation of the rate

With fixed collar width and separation $s=n-O(1)$ one may take $k=n/(2r)-O(1)$. Suppose the temporal lattice step is fixed at physical length $\ell$, with $M,r$ bounded above and $\lambda$ bounded below uniformly. If $D(f_0)=O(n L^3)$ and the defect and errors have zero ordered upper density per spatial volume for each tested $n$, the pressure exponent in physical units is at least
$$
            \frac{\log(1+4\lambda/M^2)}{4r\ell}.                    \tag{6}
$$
Here $M>0$ is an upper bound. If $M=0$, one sweep gives only the defect in (2). A polynomial times exponentially small density of errors or defects replaces (6) by the minimum with their decay rate. As in [the diffusion proof](WILSON_LOCAL_FLOW_GAP.md#6-units-and-the-missing-wilson-estimate), the coarse log ratios must match the fine ratios to the required accuracy, including period-dependent normalization constants. Then the [pressure criterion](WILSON_PROJECTED_PRESSURE_DENSITY.md) and [transfer to selected fields](WILSON_LOCAL_TO_SELECTED.md) apply under their hypotheses. A growing truncation range may destroy (6), which is one reason for the exponentially local diffusion version.

For example, for the actual four-dimensional Wilson plaquette law with link time given by its initial vertex and periods at least four, take $r=1$. Each link lies in six squares and each has three other links. The force from one square has norm at most $b_{\rm W}$ in unit-sphere metric, so both sums of $C$ are at most $36 b_{\rm W}$. Thus a positive invariant log-Sobolev lower bound at fixed lattice spacing implies the stated fixed-spacing pressure decay. The factor $36 b_{\rm W}$ is an upper bound, with no claim of optimality. This example supplies no new uniform log-Sobolev bound on the asymptotically free trajectory.


The [finite replay](scripts/wilson_joint_heat_gap.py) and [record](data/wilson_joint_heat_gap.json) check 2,308 kernels and 6,104 sweep lengths for 2,140 choices of ring parameters, including exact sampling laws on 1,024 and 6,561 states. The [17 Lean deductions](UnifiedTheory/Audit/WilsonJointHeatGap.lean) check finite algebra for the product, diffusion and sweep bounds. These checks leave the analytic hypotheses to the proofs and the uniform estimates open.
