# Rigidity of an orientation-preserving Green correction

28 December 2026 · Analytic argument for review · [Local constraint](WILSON_LOCAL_FORCE_COMPATIBILITY.md) · [Application](WILSON_SINGLE_PATH_OBSTRUCTION.md)

## 1. Recovering the color kernel from two curls

On all positive link slots of $\mathbb Z^4$ let $d$ be the usual oriented plaquette curl, $K=d^*d$, and $G_\infty$ the scalar inverse of the positive Laplacian $\Delta$ on sites, used separately on each orientation. Let $B$ be a real skew matrix of three-by-three blocks satisfying
$$
       B_{(y,\mu),(z,\nu)}=\delta_{\mu\nu}H_\mu(y,z),\qquad
                        |H_\mu(y,z)|\le C(1+|y-z|)^{-2}.
$$
Set $D^B=K B K$ entrywise by the finite stencils. Suppose that for all slots $l,q$
$$
                      6D^B_{lq}=K_{lq}D^B_{ll}.                    \tag{1}
$$
Then for a **single constant skew matrix** $A$,
$$
                \boxed{ H_\mu(y,z)=G_\infty(y-z) A
                                    \quad\text{for every }\mu,y,z.} \tag{2}
$$
No translation invariance of $B$ is assumed.

Indeed let $A_l=D^B_{ll}/6$. Each is skew and $D^B_{lq}=K_{lq} A_l$. Taking transposes in the reverse equation forces $A_l=A_q$ when $K_{lq}\ne0$. The graph of these couplings is connected. Distinct edges of a plaquette share just that plaquette and hence have nonzero coupling. Opposite sides give transverse translations and adjacent sides change the direction at a common base, permitting also translations on the original axis. Write $A$ for the common value.

For $G_\infty A$ acting diagonally in orientation, $K(G_\infty A)K=K A$. To see this, $K^2=\Delta K$ since the link Laplacian is $K+DD^*$ with $D$ the vertex difference and $dD=0$. The scalar Green kernel commutes with all differences and $\Delta G_\infty=\mathbf1_0$. Put $M=B-G_\infty A$, so $K M K=0$. All manipulations require only finite differences of entries.

Now let $J=d M d^*$. Since $d K=\Delta d$ and $K d^*=d^*\Delta$ with scalar Laplacians on the face components,
$$
                              \Delta_y\Delta_z J(y,z)=0.
$$
For fixed $z$, each entry of $\Delta_z J$ is harmonic in $y$ and goes to zero at infinity by the decay bound. Hence it vanishes by the maximum principle on increasing cubes. Repeat in $z$ on $J$ to get $J=0$.

Finally fix a link orientation $\mu$ and choose distinct $\nu,\rho$ both different from $\mu$. Test $J$ between plaquettes of types $\mu\nu$ at $y$ and $\mu\rho$ at $z$. Only their $\mu$ edges can pair, so up to sign the resulting identity is
$$
        (1-\tau_{y,\nu})(1-\tau_{z,\rho})M_\mu(y,z)=0 ,
$$
where $\tau$ denotes a forward shift. For fixed $z$, $(1-\tau_{z,\rho})M_\mu$ is constant along the $y$-line and tends to zero there. Next $M_\mu$ is constant along the $z$-line and also tends to zero. This proves (2). Orientation diagonality is essential to this last argument. Without it the two-curl conclusion still holds.

## 2. Transported rotations must be the same at neighboring sites

Suppose for one orientation $\mu$ the blocks have the more specific form
$$
           H_\mu(y,z)=\lambda G_\infty(y-z)
                         R_y^\top\operatorname{ad}_e R_z,\qquad
                R_y\in SO(3),\quad |e|=1,\quad\lambda>0 .           \tag{3}
$$
By (2) the left and right rotations cannot vary with the site. Indeed the Green kernel is strictly positive at every displacement by its walk series. For fixed $y$, compare (3) for two different $z$ to obtain $\operatorname{ad}_e R_{z_1}=\operatorname{ad}_e R_{z_2}$. Since $\operatorname{ad}_e a=2e\times a$, the two projected rows perpendicular to $e$ agree. The remaining row is fixed by orientation. Thus $R_{z_1}=R_{z_2}$, including the rotation about the axis, which cannot be read off from just the diagonal blocks. The argument works separately in each orientation with its own family of rotations.

## 3. Passing from a random patch to this identity

In the setting of [the local test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites), choose one common system of frames on all fixed offsets by using prescribed local paths from $x$. Sample the translated arrays of blocks $\widehat B$ and rotations, padding outside the lifted region if necessary. If each fixed entry is uniformly bounded, joint subsequential laws exist by diagonal compactness on the countable product of compact coordinate sets. Assume (3) holds in the limit with $\lambda>0$, possibly random, and that other orientations satisfy the bounds and orientation structure of §1. By the local test every fixed equation (1) holds almost surely, hence so do all of them at once. Consequently for any fixed displacement $v$,
$$
              \mathbb E_*\,\|R_0-R_v\|_{\rm HS}^2\longrightarrow0   \tag{4}
$$
for the prelimit rotations as well, since they are bounded and every further limit has this equality. Padding at distances tending to infinity does not affect the conclusion.

For boxes with Dirichlet boundary going to infinity about the sample, $G$ at fixed offsets converges to $G_\infty$. Indeed the difference for a fixed pole is harmonic on the box with exterior data bounded by $C/(1+\operatorname{dist}(\text{pole},\partial))^2$ on its one-layer exterior by [the kernel estimate](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks). This also shows why a scalar multiple of the infinite kernel occurs in the limit for a profile varying by $o(1)$ on each fixed patch.
