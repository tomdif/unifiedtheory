# A finite energy interval sufficient for an infinite-lattice gap

29 December 2026 · Conditional theorem for review · [Dispersion](WILSON_LATTICE_DISPERSION.md) · [Four analytic tests](WILSON_SPEED_FILTER.md) · [Removing all lower energies](WILSON_NARROW_CONE.md)

## 1. Statement with explicit constants

Use the infinite, translation-invariant lattice with the axial and diagonal reflection hypotheses of [the clock comparison](WILSON_CROSS_CLOCK_SPECTRUM.md#1-reflected-spaces). This includes any periodic Gibbs state of the four-dimensional isotropic $SU(2)$ Wilson law at fixed $b>0$. Choose just **one** spatial axis. Take the full ordinary reflected time spectrum at finite energy and denote the momentum component on that axis by $p_1$ in $[-\pi,\pi]$. Write
$$
                x=1-e^{-2E},\qquad y=2|\sin p_1|.
$$
The following test on the actual theory remains open. Fix $0<\lambda<1$, $0<\delta\le1/2$ such that $\cos(\pi\delta/2)\ge\lambda^\delta$, and $0<H\le1/2$. Put
$$
               l=\frac{H}{2}\left(\frac{\delta}{512}\right)^{2/\delta}.
$$
If
$$
       \boxed{\displaystyle
        \mathbf1_{\{l<x<H,\ y>\lambda x\}}=0
                   \quad\text{as a joint spectral projection},}    \tag{1}
$$
then the positive energy infimum satisfies
$$
        \boxed{\displaystyle \gamma\ge -\log(1-l/128)\ge l/128.}   \tag{2}
$$
The constants deliberately give a wide interval. See also [the narrower-band version](WILSON_SPEED_BAND.md) for an implication with an arbitrary fixed ratio of endpoints at sufficiently small lattice energies.

For (2), the [four tests (1)–(2)](WILSON_SPEED_FILTER.md#1-two-scales-and-four-tests) show that the diagonal clock with step $t+x_1$ has
$$
       |1-e^{ip'(t-x_1)}|\le(1-e^{-E_d})/16
                         \quad\text{if }1-e^{-E_d}\le l.
$$
Thus [the narrow-cone test (6)](WILSON_NARROW_CONE.md#3-the-ordinary-time-axis) in the reverse direction proves (2). The effects of the two changes of clock are distinct. In the first the spectral phase at a low energy is restricted. In the second an analytic function peaking at the chosen radius rules out the energy itself. All levels of the original time transfer are tested in the conclusion, including those of spatial momentum zero. An invariant subspace at $E=0$ is allowed. No assertion that a positive-energy state exists follows from this implication alone.

## 2. A necessary feature of gaplessness

If the ordinary positive spectrum reaches zero, its support intersects
$$
             l<1-e^{-2E}<H,\qquad 2|\sin p_1|>\lambda(1-e^{-2E})
$$
for **every** choice above and every spatial axis. A nonempty open spectral intersection is visible to some bounded local positive-side reading, since these are dense in the reflected space. In particular for each axis
$$
             \limsup_{\substack{E\downarrow0\\\text{on support}}}
                              |p_1|/E=1 .
$$
The upper inequality follows from the one-component dispersion bound. For the reverse use the necessary intersections with $\lambda$ tending to one and $H$ tending to zero. The combined [three-component estimate (5)](WILSON_SPECTATOR_MASS.md#2-iteration-in-four-dimensions) forces the other two momentum components to be $o(E)$ on the resulting sequence. Applying the argument to both signs can use spatial reflection symmetry.

At a family of spacings $1/D$ one can take $H$ proportional to $1/D$ with fixed $\lambda,\delta$ in (1). Under that **uniform** absence of spectral weight the result gives a positive lower bound for $D\gamma$. This is an infinite-lattice argument. It uses no estimate on transfer eigenvalues of ordinary finite periodic spatial boxes. Any passage to a particular continuum field theory must still relate its positive-time matrix elements to the infinite-lattice limits.

