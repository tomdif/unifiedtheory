# How far can weak single-link changes travel?

29 December 2026 (New York) · Deterministic argument for review · [Application to Wilson tests](WILSON_WEAK_FIBER_TESTS.md)

## 1. Statement

On a four-dimensional open lattice cube with its internal links, use unit quaternions and product round distance. The chord of a face is $|1-U_p|$. Call a face rough if its chord is **greater than** $\tau=1/100$. For an interior link $e$ with all its six plaquettes present let $\Sigma_e$ be the sum of the six unit staples from its starting point to its end. Call the link weak if $|\Sigma_e|\le1$. This condition omits the value of the link itself. A boundary link in this note means one with at least one missing plaquette.

Fix a nonnegative integer $m$. Allow paths using ordinary changes with cost the product round length and special jumps with zero cost. A special jump changes one link, either weak or on the boundary. Both the pre-jump and post-jump configurations must have at most $m$ rough faces in the cube. Take finite lists of jumps. Ordinary portions can be replaced by shortest paths between their endpoints. Write $d_m$ for the infimum cost. This is a pseudometric bounded by ordinary distance, in particular continuous in both entries by the triangle inequality.

For a sufficiently large cube, let $F$ be all links of its central half. If the starting configuration $W$ has no rough faces then
$$
 \boxed{\displaystyle
      \left(\sum_{e\in F}|U_e-W_e|^2\right)^{1/2}
                                  \le C_m d_m(U,W).}                \tag{1}
$$
The minimum cube side and the constant depend on $m$. No information on the endpoint $U$ or the number of jumps is used. In particular the distance from $U$ to any nonempty collection of such $W$ is constant along each allowed jump. We need both this invariance and the comparison (1) with ordinary distance.

## 2. A closed region with finitely many sources

The elementary fact used throughout is that a weak link needs **at least two** incident faces with chord greater than $1/10$. Indeed if five chords are at most $1/10$, their staples differ from the current link by at most $1/10$. The projection of the staple sum on that link is at least $5(1-1/200)-1>1$. This uses the real Euclidean scalar product of the quaternions. During a path of total paid length at most $\delta=1/1000$, the accumulated change of a face chord due to its paid portions is at most $4\delta$, by the telescoping product and the triangle inequality.

Here is a useful closure rule in the infinite lattice. Start with at most $m$ seed plaquettes. Put a lattice box around the four vertices of each. Merge any two boxes at maximum-norm distance at most ten by taking their axis-parallel bounding box. At the end all boxes have maximum diameter at most $11m$ in this norm, since each merge raises the sum of the two diameters by at most ten. Retain every link with **at least one endpoint in a final box**. The following rule cannot leave the retained set. A new link can be chosen if at least two incident faces are seeds or contain previously chosen links.

Indeed a nonretained link is on no seed face. It cannot have touched faces from two different boxes by their separation. Relative to one box, the two endpoints of the nonretained link are strictly outside a common coordinate slab of the box. To see this, if the endpoints differ in axis $\mu$, either one shared coordinate lies outside its interval, or both $\mu$ coordinates are outside on the same side since they differ by one. Only one incident face at most can have any vertex in the box, since that would require a transverse step towards the slab. This proves the rule also for a chain of updates of arbitrary finite length. It holds with zero sources as well.

Consequently in a part of the cube isolated from other jumps, if initially all chords except at the seeds are at most $\tau+4\delta$, every weak jump stays within maximum-norm distance $C(m)=20(m+1)$ of a seed. A face untouched by earlier jumps retains chord at most $\tau+8\delta<1/10$. It suffices for this argument that no face incident to one of the jumps under consideration contains a jump from the excluded part. Distances of links and faces below use their centers in the maximum norm.

## 3. Allowing repeated injections at an arbitrary boundary

Use the following stronger induction. List states before and after each jump, putting an ordinary change between successive jumps. Initial and terminal states can also be included. The sum of ordinary distances is at most $\delta$. Let $A$ be any closed set in ambient space containing the centers of boundary links. At each listed state at most $n$ rough faces have centers outside $A$. Initially all rough faces have centers in $A$. Jumps at link centers in $A$ are unrestricted and all other jumps must be weak. Then the distance to $A$ of every jump is at most a finite $R_n$ depending only on $n$.

For $n=0$ one can take $R_0=3$ by the incident-face requirement. For the induction let $g=4R_{n-1}+40$, $L=(n+2)(g+4)+20$. Write depth for maximum-norm distance to $A$, a 1-Lipschitz function. Suppose a jump has depth greater than $L+10+C(n)$. Its pre-state has a rough face of depth at least $L$. Go back through the listed states to the last one before this pre-state with no rough face at depth at least $L$. It exists by the initial condition. Call the very next listed state $s$. From $s$ through the target pre-state there is always at least one rough face at depth at least $L$.

At $s$ every face of depth greater than $L+5$ has chord at most $\tau+4\delta$. Indeed the single step leading to $s$ is either an ordinary change, or a jump at depth at most $L+1$ by the incident-face requirement at the preceding state. Among $n+1$ disjoint closed intervals of depth of width $g$ in $(2,L-2)$ choose one $[a,a+g]$ containing no rough center at $s$. There is room for those intervals with gaps of two by the choice of $L$.

For the part of the sequence from $s$ through the target pre-state take the new closed source region
$$
                 A'=\{x:\operatorname{depth}(x)\notin(a,a+g)\}.
$$
Initially no rough faces have centers outside $A'$. At all listed states in this part at most $n-1$ do, because the face at depth at least $L$ is still present somewhere. The earlier unrestricted jumps are in $A'$. The induction hypothesis gives a strip of width at least ten about the middle depth $a+g/2$ with **no jumps**. Indeed inside this strip the distance to $A'$ exceeds $R_{n-1}$ by the Lipschitz property. This applies also if the part contains no jumps. The target jump itself is farther in.

Apply the closed-region argument of §2 to the jumps on the deeper side of the strip, now including the target. Take as seeds the faces there of chord greater than $\tau+4\delta$ at $s$. There are at most $n$ and their depths are at most $L+5$. Faces incident to the deeper jumps cannot meet any shallower jump. This would put the target within $C(n)$ of a seed, a contradiction. Thus $R_n=L+10+C(n)$ suffices. The use of the last empty state prevents successive visits to the boundary from contributing a factor equal to the number of jumps.

## 4. Distance comparison

First consider a path of cost at most $\delta$ starting with no rough faces. Include all jump endpoints and omit the terminal ordinary segment for §3. Use $A$ equal to the set of boundary link centers and $n=m$. All jumps are within $R_m$ of the boundary. For a cube whose central half has greater clearance, the product chord displacement in $F$ is at most the paid length.

For a general length $l>\delta$ cut the path into at most $1+l/\delta$ parts of cost at most $\delta$, splitting ordinary changes and assigning each jump to one part. If a part contains jumps, start §3 at the pre-state of its first jump and end at the post-state of its last. Enlarge $A$ by the at most $m$ rough face centers in that pre-state. The links of $F$ receiving jumps during the part lie within $R_m$ of these centers, a set of at most $C'_m$ links. Their net chord displacement is at most $2\sqrt{C'_m}$, regardless of how many times any one was used. All other links of $F$ cost at most the paid length of the part in product chord distance. The triangle inequality now gives $l+2\sqrt{C'_m}(1+l/\delta)\le C_m l$. Taking infima proves (1).

This argument applies to the comparison distance. It imposes no restriction on the support of the Wilson probability or the values allowed in a true conditional resampling.

