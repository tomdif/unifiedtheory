# Keeping the center record while repairing the ends

28 December 2026 · Conditional argument for review · [Cylinder](WILSON_STATIONARY_CYLINDER_INFORMATION.md) · [Cube comparison](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) · [Use in reflection](WILSON_STATIONARY_REFLECTION_FLOOR.md)

## 1. A product comparison with an unchanged observation

Use $\mu,Y_c,L,l,A$ from the [stationary cylinder](WILSON_STATIONARY_CYLINDER_INFORMATION.md). Assume the [single-cube history and local estimates](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs), with the same fine coefficient and ticks, uniform constants and schedules. They are additional hypotheses on the genuine side-$r$ cube. Write $X=(X_-,X_+)$ for both **complete** spatial cuts at $-l,l$ and $W$ for all links tangential to the two walls in $[-l,l]$, including time links. There is a probability $\omega$ on $(Y_c,X,W)$ with
$$
     \omega\le e^M\mu_{Y_c,X,W},\qquad
     \omega\le e^M\mu_{Y_c}\otimes\mu_{X,W},\qquad
                         M\le C A^{1.01}.                          \tag{1}
$$
Repeated coordinates of $X,W$ are understood to be identified. The measures in (1) need not have small relative entropy to each other.

Start with two fields $U_0,U_1$ sampled independently given the same $L$ of law $\mu_L$, from the true conditional probabilities. Set $Y=Y_c(U_0)$. The pair $(U_1,Y)$ has relative entropy exactly $I_\mu(Y_c;L)$ against $\mu\otimes\mu_{Y_c}$. Indeed its likelihood depends only on $(L(U_1),Y)$ and is the joint-to-product likelihood of these readings. By (3) of the cylinder note, its expected positive log likelihood is at most $CA+1/e$, since $-z\log z\le1/e$ on $[0,1]$. Discard the part above twice this last bound and normalize. Thus for some $m\le C' A$ we have
$$
       \mathcal L(U_0)\le e^m\mu,\qquad
       \mathcal L(U_1,Y)\le e^m\mu\otimes\mu_{Y_c}.                 \tag{2}
$$
The two fields agree on $L$. Keep $Y$ as a passive record only on branch 1. It remains the actual reading on branch 0 because every forthcoming operation on that branch is away from it.

## 2. Returning to the stationary law

Here is the localized stage used below. It accepts an arbitrary pair satisfying (2) at its current $m\ge1$, allowing any passive law in place of $\mu_{Y_c}$. Use the blocks in (4) of the cylinder note. Inside the blocks take physical centers separated by at least 2 on each reference cube and at least 2 from either nonperiodic face. The stage enforces equality within radius $0.60$ of its centers, changes no fields outside radius $0.92$, and preserves previous equality of all outgoing links on a set eroded by $0.0005$ in physical maximum distance, for sufficiently fine mesh. The new $m$ is at most
$$
                         C_\eta(m+A)^{1+\eta}                      \tag{3}
$$
for any fixed small $\eta>0$.

To verify this, the [collar lemma](WILSON_COLLAR_DECORATION.md) applies also on the infinite cylinder. Conditional on the complement of the finite block interiors the Wilson plaquettes meeting those interiors are the only variable factors. This follows by writing the stationary path measure on a larger finite interval with both endpoints outside, conditioning, then enlarging the interval. Equivalently the two Perron boundary weights cancel from each such conditional distribution. Consequently the block likelihood against independent cubes depends just on the collars. The entire exterior is a standard Borel record and has a conditional sampler depending just on those collars and an extra uniform.

Write $a=C A\ge A$ for the log constant in (4) of the cylinder note and cut both log likelihoods to absolute value $\le b=32(m+a)$. The loss is at most $2e^m(e^{-b}+e^{a-b/8})$. Lift to the complete reference cubes and recover the uniform by disintegration given the actual collar and exterior. Each marginal now has log bound $m+b$ against the product of the cube laws, its record law and uniform. The proof multiplies the reference on branch 1 by $\mu_{Y_c}$ throughout. One may give branch 0 an extra unused independent record of this law to keep identical reference spaces. None of the assertions conditions a tilted field on the companion field.

Apply [simultaneous cube repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) with exponent $\eta$ and parameter $X_0+m+b+j(1+r)^4$ for $j=O(1)$ cubes. Keep both passive variables on each branch. All modifications miss the collars, so the lower cutoff gives the return with additive log cost $b$ and the old exterior unchanged. Total discard is less than half including the repair loss. Normalization costs at most $\log 2$, giving (3). Agreement on old regions follows by taking as permissible disagreement everything except previously guaranteed sites with all their links in the block. Inside the modification region neighborhoods of radius $0.001$ fit in the common embedding. Outside it the fields are unchanged. This is the [inherited agreement argument](WILSON_REFLECTION_STRIP_REPAIR.md#3-exact-agreements-after-all-colors).

## 3. The two end bands

Use physical distances. At each of $-l,l$ in scaled time, use anchors at offsets $j r/8$ from each actual wall, $|j|\le25$, and color by $j\bmod 8$. These lists are local to the two walls. This permits a rounded longitudinal period. At each anchor take a block centered there and at the given time, of physical half-width $r/4$ in both directions. Each color has the required separation, even across the two wall lists since $s\ge64$.

Take all integer physical centers in $u,v$ and at integer physical offsets from that wall in $y$ within $r/8$ of the anchor, at the specified time. Split each color by the three parities of these integers. This gives at most 64 stages per end. Blocks have aligned endpoints since $16\mid r$. The supports stay far from the $x,y$ faces, and the periodic $u,v$ lengths are even. In particular the separation and embedding assumptions hold.

After these stages every site at either cut within $3r+3$ of a wall lies within $1/2$ of a used center. Indeed its nearest integer center has an anchor within $r/16$, with $3+1/2+r/16\le r/8$. The remaining sites are in the bulk agreement with at least unit physical margin at fine mesh. Since $128(0.0005)<0.10$, even the earliest repaired cores retain their required sites. The thick wall part of $L$ guarantees equality on $W$ after these erosions as well. All changes are away from $Y_c$. Choose $(1+\eta)^{192}<1.01$ and iterate (3) at most 128 times. Now the common $(Y,X,W)$ has (1) by taking the two images in (2) with the resulting bounds. The use of the passive record is essential for the product on the right of (1).

