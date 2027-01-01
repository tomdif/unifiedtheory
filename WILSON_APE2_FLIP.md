# What an APE2 competitor at penalty four would have to satisfy

24 December 2026 AST · Nonlinear estimate and integer certificate for review · [Route E search](mass_gap_swarm_20261221/route_e_redteam/AUDIT_OPENAI_SYM27_FLIP_AND_GLOBAL_APE2.md) · [Previous polar example](WILSON_SYM27_FLIP.md) · [Verification](scripts/wilson_ape2_flip.py) · [Record](data/wilson_ape2_flip.json)

## 1. A uniform bound away from polar zeros

Take coarse periods $L_i\ge2$ and fine periods $2L_i$. A positive coarse link corresponds to the straight fine double $S$ and six offset paths $O_j$, for signed transverse unit directions $j$. Each $O_j$ moves by $j$, advances by two longitudinal units and returns by $-j$. For APE2 with $w=1/4$ put
$$
           v=\tfrac16\sum_j O_j,\qquad M=\tfrac25 S+\tfrac35 v,
           \qquad m=|M|,\qquad B=M/m .
$$
All paths are unit quaternions. Write $E=\sum_p(1-\Re U_p)$, counting each fine square once. Then at **every** link
$$
 \boxed{\displaystyle
   E\ \ge\ (118/9-2\sqrt6)(1-m),\qquad 118/9-2\sqrt6>8.21.}         \tag{1}
$$
Only 84 nearby plaquettes are used. For one flipped target $V_e=-1$ with all others $+1$, the action at the identity for $\alpha=4$ is $8$. Thus every field with equal or lower action has
$$
             m\ge1-\frac{8}{118/9-2\sqrt6}>1/40                     \tag{2}
$$
simultaneously at all pins, regardless of the volume. This is a nonlinear exclusion even for configurations approaching the singular set. It removes the small-mean mechanism of the [sym27 patch](WILSON_SYM27_FLIP_ARRAY.md) at this penalty. The estimate alone leaves the possibility of a regular competing field.

## 2. Two sets of disjoint plaquettes

Let $X_p$ be the longitudinal double displaced by a sequence of transverse steps $p$, conjugated back along those steps to the original endpoints. Thus $X_\varnothing=S$, $X_j=O_j$. Appending one signed direction $k$ changes $X_p$ to $X_{pk}$ across two fine squares. Interchanging two transverse steps in distinct axes changes the two connectors by one fine square each. Every one-square move contributes at most $|1-U_p|$ in chord by isometry under surrounding transports. These are group products and require no commutation.

First use the 12 longitudinal squares between $S$ and the $O_j$. For two unit vectors $S,O$ connected through a unit intermediate path $Q$, their two-square cost is
$$
     2-\langle Q,S+O\rangle\ge2-|S+O|.
$$
Indeed the intermediate path is obtained after the first square move. Put $q=1-\langle S,M\rangle$. The average $\langle S,O_j\rangle$ is $1-5q/3$. By concavity of square root the cost of these 12 squares is at least
$$
                   12(1-\sqrt{1-5q/6}).                           \tag{3}
$$

For each unordered pair $j,k$ from different transverse axes use
$$
                        X_j,\ X_{jk},\ X_{kj},\ X_k .
$$
This takes six fine squares, including the two transverse squares at the ends. The 12 such pairs use 72 new squares without repetitions. For the longitudinal ones the direction of the strip and signed unit displacement on the other axis identify the pair. Each transverse square identifies the signed pair and the end. All lower-corner coordinates have diameter two, so no new identification occurs even at fine period four.

By Cauchy–Schwarz the cost for a given pair is at least $|O_j-O_k|^2/12$. The sum of squared differences over all 15 pairs is $6\sum_j|O_j-v|^2$. The three omitted pairs of opposite directions cost at most $2\sum_j|O_j-v|^2$ by the triangle inequality and squaring. Hence these additional squares cost at least
$$
             2(1-|v|^2)=\tfrac{50}{9}(1-m^2)-\tfrac{40}{9} q .     \tag{4}
$$
The two sets in (3)–(4) are disjoint at a single pin. One cannot sum their costs over all pins without accounting for overlap.

## 3. The radial bound

Add (3) and (4). The function $12(1-\sqrt{1-5q/6})-40q/9$ has derivative at least $5/9$ on $[0,6/5)$ and is continuous at the right endpoint. Thus it suffices to take $q=1-m=:x$, the smallest possible value. For $x>0$ put $y=\sqrt{1-5x/6}$. After division by $x$ the resulting right side is
$$
                     \frac{10}{1+y}+\frac{20}{3}y^2 .
$$
It is increasing for $1/\sqrt6\le y\le1$, since $4y(1+y)^2>3$ already at the left endpoint. Evaluation there proves (1), also trivial at $x=0$. A stronger form keeps the surplus at least $(5/9)m(1-\langle S,B\rangle)$ when $m>0$. All these bounds are uniform over the link variables.

## 4. Local stability on every rectangular torus

Let $D$ denote fine curl and $P$ the linearization of this seven-path map. In the notation of the [local sym27 proof](WILSON_SYM27_FLIP_LOCAL.md), for this different $P$ the single reversed pin has
$$
 \begin{aligned}
      H^{\rm flip}_4&\succeq0.0445939149\, H_4,\\
      H^{\rm flip}_\alpha&\succeq0.0004229526\, H_\alpha
                                      &&(0<\alpha\le4.88).         \tag{5}
 \end{aligned}
$$
The [integer witness](data/wilson_ape2_flip_witness.json.gz) consists of 8160 nonzero face coefficients $C$ and 135 coarse coefficients $Y$. With $N=10^{10}$ the replay verifies
$$
       D^* C=(10P)^*(N e-Y)
$$
on the unwrapped lattice. It uses weight four on the straight double and one on each of the six displaced paths. The supports have coordinate diameters at most six on the fine lattice and three on the coarse one. After folding first and then squaring,
$$
      2\left(\alpha\frac{\|C\|^2}{100 N^2}+
                    \frac{\|Y\|^2}{N^2}\right)
$$
is at most $0.9554060851$ for $\alpha=4$ and $0.9995770474$ for $\alpha=4.88$ over all $3^4$ period choices in $\{2,3,4\}^4$. Four represents all larger periods on that coordinate. Cauchy–Schwarz and monotonicity prove (5). As in the earlier proof the kernel on the right consists of gauge gradients with a potential constant on the retained vertices. This gives strict local minimality on a forest gauge slice.

Run `python3 -B scripts/wilson_ape2_flip.py` to check (5), the 84 distinct plaquettes, and the oriented fine-chain boundaries. The default replay uses integer and rational arithmetic. Optional `--generate --write` proposes a witness by a sparse solve and repairs it over the integers before the same checks. The explicit group moves in §2 are necessary for (1) beyond the oriented chain calculation.

## 5. Implication for a global search

At $\alpha=4$ a minimizing sequence can be taken with cost at most $8$, or the identity already attains the infimum. By (2) this problem has a minimizer in the ordinary smooth part of the graph at every fixed volume. A minimizer off the identity orbit lies outside an open neighborhood of it by (5) and obeys ordinary stationary equations. For example the pin currents $\operatorname{Im}(V_f^{-1} B_f)$ have zero oriented sum at every retained vertex by gauge variation, with $V_f=\pm1$ central. This follows by varying an outgoing or incoming endpoint and using cyclicity of the real quaternion product.

These statements corroborate local stability and restrict possible competitors. Inferring global uniqueness or an exact second-order transition from the local Hessian and a multistart search requires another argument.
