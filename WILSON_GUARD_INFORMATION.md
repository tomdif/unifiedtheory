# Conditional information for macroscopic updates of the blocked Wilson law

27 December 2026 (New York) · Proof for review under the stated history estimates · [Separator](WILSON_GUARD_RECOVERY.md) · [Earlier C783–784](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_coarse.md#1-locality-in-an-averaged-sense) · [A pinned application S78–79](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/scales/coarse.md)

## 1. Conditional densities and TV

Use $Y=U_h$, $r$, $A,B,W,\Sigma,w$ and the hypotheses of [the separator proof](WILSON_GUARD_RECOVERY.md). Also use (C782) with a fixed calendar at level $h$, hence constants allowed to depend on $h$. Given the inputs including tags to the last noise, the densities of individual $Y$ links against probability Haar are between $e^{-a}$ and $e^a$ for $a=a_h<\infty$, independently of all other outputs. Thus the same bounds hold given any sublist of the other outputs by mixing. At $N=h$ use the original local Wilson weight with bounded coefficient at this fixed level.

Write $p,q$ for the true conditional joint density of $A,B$ given $W$ and the product of its conditional marginals. By revealing one link at a time and comparing densities with and without the opposite list,
$$
       |\log(p/q)|\le 2a\min(|A|,|B|)=:M .
$$
Consequently
$$
 \begin{aligned}
     I(A;B\mid W)&\le 2M\,\mathbb E\,{\rm TV}(p,q),\\
     \mathbb E|\log(p/q)|&\le (2M+2)\,\mathbb E\,{\rm TV}(p,q).
 \end{aligned}                                                      \tag{1}
$$
Indeed add the reverse entropy to majorize the first expression by the mean integral of $(p-q)\log(p/q)$. The negative part in the second comparison has integral at most TV, by $\log t\le t-1$. These bounds can now use (1) of the separator proof.

For example let $Q$ be any box of links, of arbitrary width, let $W$ consist of all links outside it within distance $L$ of $Q$, and take $B$ to be the rest. For definiteness the box is defined by the starting vertices of the links, with all orientations at each vertex included. The method works for a general union of sites. For $L$ sufficiently large use $\Sigma=\{x:d(x,Q)=L/2\}$ and $w=L/4$, where the distance is to the list of sites on the torus. The observed neighborhood lies inside $W$ by the Lipschitz property. If the level set is empty the remote list is empty. We obtain
$$
 \begin{aligned}
  &\mathbb E\left\|\mathcal L(Y_Q\mid Y_{Q^c})-
                         \mathcal L(Y_Q\mid W)\right\|_{\rm TV}
              \le C_h r^4 e^{-c_h L},\\
  & I(Y_Q;B\mid W)\le C_h r^8 e^{-c_h L}.                          \tag{2}
 \end{aligned}
$$
Here the first expectation equals conditional TV from the product, by disintegration. Thus a collar $L=C_{h,D}\log(2r)$ suffices for errors at most $r^{-D}$ at **any** prescribed $D>0$, even when the updated region occupies a positive fraction of the torus. In (C784) the inverse noise products charge an exponential in the size of $Q$. Here the size enters only polynomially and the proof uses the multilevel posterior of an entire separator.

## 2. No ambient-volume factor for a bounded region

For a nonempty proper list of sites let $\partial Q$ consist of the sites of $Q$ with a nearest neighbor outside $Q$. In (2) one can use, after changing constants,
$$
          C_h|\partial Q| e^{-c_h L}\quad\text{for TV},
 \qquad   C_h|\partial Q|^2 e^{-c_h L}\quad\text{for information}. \tag{3}
$$
For the first bound cover the level set by balls around $\partial Q$ of radius $L+4$. To see this, follow a shortest grid path from a closest grid point of $Q$ to a rounding of a point of the level set, using the four coordinate distances. One may choose a path contained in the coordinate box of the shortest displacements. It crosses the boundary and that crossing is within $L+4$ in maximum distance. Thus $b_\Sigma\le C|\partial Q|(1+L)^4$ and the extra polynomial can be absorbed.

For the second bound use the **signed** depth function on sites
$$
    z(x)=
    \begin{cases}
       d(x,Q^c)-1,&x\in Q,\\
       -d(x,Q),&x\notin Q.
    \end{cases}
$$
It is 1-Lipschitz for maximum grid distance. For a pair on opposite sides follow a shortest path of king moves (all nonempty increments in $\{-1,0,1\}^4$), and split at its first exit. The two distances to the opposite side sum to at most the path length plus one. Extend to the continuous torus with Lipschitz constant one by taking $\min_x\{z(x)+d(x,\cdot)\}$ over grid sites.

Reveal links of $Q$ in increasing order of depth, breaking ties arbitrarily. To estimate the contribution of one link at depth $s$ to $I(Y_Q;B\mid W)$, condition on $W$ and all earlier links. Use the separator $\{z=(s-L)/2\}$ with $w=(s+L)/4$. Every grid site within $w$ has depth strictly between $-L$ and $s$. All its links have therefore been revealed. The link in question and all of $B$ lie on opposite sides. Every grid site with $|z|\le t$ is within $t+2$ of $\partial Q$ by the same coordinate-box path argument. It follows that $b_\Sigma\le C|\partial Q|(1+s+L)^4$. Apply (1) with $M=2a$ to the individual link. At most $C|\partial Q|(1+s)^4$ links have depth $s$. Summing the resulting bounds over $s\ge0$ proves the second part of (3). One can attach further prescribed $Y$ pins on either side and omit them from the updated and remote lists. They do not interfere with the band of already revealed entries.

## 3. Marginal on spaced time bands

Retain $k\ge8$ disjoint time bands around the circle at level $h$, all complete in space and of half-width at least $w$. Write $Y_i$ for each band and $Y_J$ for a sublist. On conditioning on a sublist that contains both neighbors of band $i$, the joint law of band $i$ and all other unconditioned bands differs from the product of their conditional marginals in mean TV by at most
$$
                          \epsilon=C_h r^3 e^{-c_h w}.             \tag{4}
$$
Use the two central sections of its neighbors as $\Sigma$, with guard half-width reduced by a unit for rounding if needed. All unmeasured links between bands can be omitted. The result holds for adjacent bands with the corresponding full width as well.

For even $k$, condition on all even bands. The mean TV distance of the conditional odd law from the product of its individual conditional marginals is at most $(k/2-1)\epsilon$. Indeed split off the first odd band using (4), then the next from the remaining marginal, retaining the original even conditioning. The errors add by contraction of TV under multiplication by probability kernels. The same holds with the two parities exchanged. An information comparison follows either by a chain rule with (1) or directly from the bounded density ratios.

These are **conditional** estimates. No decay has been deduced for the correlation of the two parity records themselves. The [propagation estimate](WILSON_GUARD_PROPAGATION.md) will isolate the extra comparison needed between them.
