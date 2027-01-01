# Matching the diagonal to a smoothly varying average of transports

28 December 2026 · Construction and estimates for review · [Attenuation mismatch](WILSON_ATTENUATED_FRAME_OBSTRUCTION.md) · [Force variance](WILSON_TRANSPORTED_SCORE_VARIANCE.md) · [Local rotation theorem](WILSON_LOCAL_FORCE_ROTATION.md)

The [two-endpoint comparison](WILSON_ANCHOR_OBSTRUCTION.md) subsequently rules out the global residual bound for this construction under the stated selecting assumptions.

## 1. Shared anchors with shortest paths

Assume $c\beta\le\log R\le C\beta$ and periods greater than $4R+8$. In root coordinates let $s=\lfloor\beta^{3/10}\rfloor$ and use the grid of multiples of $s$ on each axis. At each grid vertex $z$ in the working region choose a deterministic shortest coordinate path from the root, used by **every** endpoint assigned to this anchor.

At site $y$ form the point with coordinates $\operatorname{sign}(y_j)(|y_j|-s)_+$. Use the multilinear interpolation weights $\lambda_z(y)$ of this point on the grid. Thus there are at most 16 positive weights summing to one. They satisfy
$$
              \sum_z|\lambda_z(y)-\lambda_z(y')|\le 2/s
                                                   \quad(y\sim y').
$$
Each used anchor lies coordinatewise between the root and $y$, with $|y-z|_\infty\le 2s$. Append to its path the coordinate path from $z$ to $y$ in one fixed axis order. The concatenation is still shortest, including when a segment runs in the negative direction. Write $P_{zy}$ for its full product and put
$$
                    T_y=\sum_z\lambda_z(y)\operatorname{Ad}_{P_{zy}}.
$$
This contraction maps colors at $y$ to the root, using the same frame for all link orientations.

For input slot $k$ based at $y$, write $T_k$ for the same average with any traversal of $k$ replaced by a three-link staple avoiding it. Use $T_k^{(l)}$ for the pair version avoiding both $k,l$. Use a consistent priority rule. Keep the single-slot detours unless they or the original path hit $l$, and then use a staple avoiding both tested links for each forbidden traversal. Changing from one to two omissions only affects a bounded number of steps within a fixed distance of $l$ or $k$. More precisely if the change affects the detour at $k$ then $k$ must be within two steps of $l$. The other changes are at $l$. The original path may use edges in reverse.

## 2. A correction with a matched diagonal

Choose a smooth nonnegative cutoff $\chi$ on $\mathbb R^4$ equal to one on the ball of radius $1/8$, zero outside $1/4$, bounded by one, and set $\psi_k=\chi(y/R)$ for the tail $y$ of $k$. We use this profile to test the force throughout an interior ball. It has no claim to optimal scalar gauge cost. Write $g_{kl}=G_\infty(y_k-y_l)$ for the scalar infinite lattice kernel at the lifted displacement, on the support of the cutoffs. For a unit axis $e$ use
$$
 \begin{aligned}
 M_{lk}&=\mathbf1_{\rm same\ orientation}\psi_l\psi_k g_{kl}
                 (T_l^{(k)})^\top \operatorname{ad}_e T_k^{(l)}
                                                          &&(k\ne l),\\
 a_l&=\psi_l^2 g_{ll}\operatorname{cof}(T_l)^\top e
                                                          &&(k=l).
 \end{aligned}                                                       \tag{1}
$$
Here $\operatorname{cof}$ is the cofactor matrix, characterized by
$T u\times T v=\operatorname{cof}(T)(u\times v)$. Use the [paired-force formula](WILSON_PAIRED_FORCE_ROTATION.md) with ordinary left multiplication fields off the diagonal and its pole prescription on the diagonal. The coefficient $a_l$ now accounts for two transported arguments,
$$
             T^\top\operatorname{ad}_e T
                        =\operatorname{ad}_{\operatorname{cof}(T)^\top e}.
$$
This is the scalar triple product identity and holds at singular matrices too. In particular the axes in the two slots need not have retained unit length. All terms obey the required exterior independence and covariance. The norm of the cofactor is at most one by the product of the two largest singular values.

The signed estimate (7) of the paired-force proof holds for (1) with an absolute constant. Its proof uses just the decay bound for the kernel and the corresponding Schur estimate on the support, both of which hold also for $G_\infty$ by [the same proof](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks). The choice of an infinite kernel with cutoffs simplifies the discrete difference estimates. The law on which the identity holds remains the finite periodic Wilson law.

## 3. Spatial and configuration derivatives

Use the marking of [the sparse strip estimate](WILSON_SPARSE_ROUGH_STRIPS.md#1-estimate). On an unmarked site $y$, with $u$ the link from $y$ to a neighbor $y'$,
$$
        \|T_y\operatorname{Ad}_u-T_{y'}\|_{\rm op}\le C/s .         \tag{2}
$$
Indeed the change of weights costs $2/s$. For any common anchor the earlier path cancels. Moving the extra edge past the later coordinate runs in the connector requires at most three strips of width one, each of length at most $2s+1$. These can also be seen by changing one coordinate of the endpoint first and sliding that single step back through each subsequent run. For shortening a run interchange the two endpoints. The strip chords cost at most $1/s$ each and adjoint differences at most twice as much. All these strips lie in the prescribed collar. Single or double omissions in the local patch change the same estimates by $O(1/s)$ since they insert a bounded number of unit plaquette loops. In particular for any input $k$, changing $T_k$ to $T_k^{(l)}$ costs $O(1/s)$ if the output $l$ is based at an unmarked site, even when $k$ is far away. This last statement concerns changes at $l$ and the occasional changed detour next to it. In the reverse direction $T_l^{(k)}$ may differ far along an output path, but only for $k$ in a fixed tube about that path.

In configuration space each $T_k$ omits its own link. Every partial derivative on any one link is bounded by an absolute constant. For a fixed slot $k$ all possibly nonzero derivatives are confined to the fixed-width tubes about at most 16 shortest paths. If $D_j T_k$ and $D_k T_j$ can both be nonzero then the slots lie within bounded distance of one another. Indeed suppose the tail of $j$ is no closer to the root in sum norm. A step of a shortest path to $k$ within bounded distance of $j$ has only a bounded number of steps left until $k$. This argument also handles equal radii. Further, for any slot $l$,
$$
        \sum_{j:\ D_j T_k\ \mathrm{possibly\ nonzero}}
                         (1+|x_l-x_j|)^{-2}\le C .                 \tag{3}
$$
Every ball of radius $t\ge1$ meets at most $O(t)$ such slots on the tubes, since path steps increase the sum radius exactly by one. Sum on dyadic shells. Equations (2),(3) concern different derivatives and will be used separately.

## 4. The frame is nonzero on a fixed fraction of each large annulus

All statements here are deterministic. At sites where a single weight is at least $3/4$ the least singular value of $T_y$ is at least $1/2$ by the reverse triangle inequality. Such sites occupy a fixed positive fraction in a box $[r,2r]^4$ with $r/s\to\infty$. For instance take each coordinate of $y$ within $s/20$ above a multiple of $s$. The cofactor applied to any unit vector has length at least $1/4$ on these sites. Thus the matched local response is not made small just by damping every long path.
