# Pinned Wilson response on the two-step box and beyond

[Scalar Lean file](UnifiedTheory/Audit/YangMillsL2NonperturbativeSaving.lean) · [Hessian Lean file](UnifiedTheory/Audit/YangMillsL2ExactStiffness.lean) · [Pinned-box script](scripts/wilson_4d_multiscale_stiffness.py) · [Ordinary rectangle pressure](WILSON_RECT_PRESSURE.md)

The two physical hypotheses called **hcond** and **hLTV** in the scalar file hold for the active-face integral used by the script. Below I derive them, sharpen the saving to an all-coupling bound with the correct limiting coefficient $39/80$, and give extensions at larger sizes. These are mathematical arguments outside Lean. The two pinned-box Lean files studied here state real inequalities and rational matrix identities. They do not yet identify the derivatives of the actual integrated Wilson law.

## 1. Which partition is differentiated

Use $[0,L]^4$ in integer ticks. A free positive $\mu$-link has all three transverse coordinates strictly interior. Boundary links are identity except the axis-1 links at $x_0=L$, $1\le x_2,x_3<L$, $0\le x_1<L$, where their value is $T_\phi=\exp(\phi e/2)$ for a unit imaginary quaternion $e$. Keep exactly the faces with a free link. Put
$$
 F(\phi)=-\log\int e^{-\beta\sum_{\rm active}(1-\operatorname{Re}P_f(\phi))}\,dU,
 \qquad H=F''(0),\qquad \beta_{\rm SF}=H/c_L.
$$
Haar has mass one. Every differentiation under these finite integrals follows from compactness and smoothness. Each twisted link occurs in one active face. The two-component expression for $H$ in the script follows by differentiating the log, with the minus variance term.

**Boundary normalization matters.** Including every completely pinned face adds
$4L(L-1)\beta(1-\cos(\phi/2))$ to $F$. Indeed, on the top face the $(1,2)$ and $(1,3)$ plaquettes each have two edge strips with just one twisted link. The raw stiffness and tree coefficient change by $\beta L(L-1)$ and $L(L-1)$ respectively. In particular $c_2=5/12$ becomes $29/12$. The original hLTV is false for that full raw derivative. Pinning the *entire* top plane in direction 1, including its rim, is another prescription.

## 2. Both twisted links and the radius-zero case

At $L=2$ orient the eight free links outward from the central vertex, by inversion on incoming links, writing $V_{\mu,\pm}$. Each active face joins two different axes, exactly once per signed pair, giving the 24 edges of $K_{2,2,2,2}$. Without the twist its real trace is their quaternion dot product. Write $V_0=V_{0,+}$, $V_\pm=V_{1,\pm}$, and let $S$ be the sum of $V_{0,-}$ and the four links on axes 2 and 3. Reading the two boundary-first oriented faces as in the script gives
$$
 \operatorname{Re}(T_\phi V_+^{-1}V_0)=V_+\cdot(V_0 T_\phi),\qquad
 \operatorname{Re}(T_\phi V_0^{-1}V_-)=V_-\cdot(V_0 T_{-\phi}).
$$
Thus conditional on the six remaining spins the two integrated factors are $Z_\beta(S+V_0 T_{\pm\phi})$, where
$$
 Z_\beta(w)=\int_{S^3} e^{\beta v\cdot w}dv
           =(2/\pi)\,{\rm s3Z}(\beta |w|).
$$
Their conditional **log scores cancel exactly** at zero, pointwise in the six spins.

Let $k=|S|\le5$, $a=V_0\cdot S$, $b=(V_0 e)\cdot S$, $r=|S+V_0|$. For $R_\pm(\phi)=|S+V_0T_{\pm\phi}|$ we have $R_\pm^2=1+k^2+2a\cos(\phi/2)\pm 2b\sin(\phi/2)$ and $a^2+b^2\le k^2$. At $r>0$,
$$
 R'_\pm(0)=\pm b/(2r),\quad -R_\pm''(0)=\frac{ar^2+b^2}{4r^3},
 \qquad
 H_\pm=\beta M(\beta r)\frac{ar^2+b^2}{4r^3}
        -\beta^2 M'(\beta r)\frac{b^2}{4r^2},
$$
where $H_\pm$ denotes the curvature of minus the single log factor and $M={\rm s3M}$. As $M'$ is the tilted cosine variance, this proves hcond. At $r=0$ differentiate in **vector** coordinates. The Hessian of $\log Z_\beta$ at zero is $\beta^2 I_4/4$ and the gradient vanishes, so $H_\pm=-\beta^2/16$. The formula involving $r^{-3}$ is unnecessary there.

The Lean scalar ceiling gives $H_\pm\le(5/24)\beta M(6\beta)$ at positive radius, and the same inequality holds at zero. Integrating against the actual six-spin marginal gives
$$
 H=\mathbb E(H_++H_-)\le(5/12)\beta M(6\beta).
$$
The external variance subtraction is zero by score cancellation. This proves hLTV. Also $H>0$ here. Expand the ferromagnetic graph exponential in edge powers and integrate each spin using its even moment tensors, positive multiples of sums over pairings, as follows by normalizing an isotropic Gaussian. Each closed contraction loop has trace $4\cos(j\phi/2)$ for an integer $j$, since the only transporter matrices are right multiplications by $T_{\pm\phi}$ or identity. Thus the second derivative of each contracted partition term at zero is nonpositive. A triangle with one twisted edge contributes strictly negatively. Termwise differentiation is legitimate by factorial domination, with at most a quadratic degree factor for the derivatives. The first derivative vanishes.

## 3. An all-coupling bound sharp through the first weak-coupling saving

Put $m=M(6\beta)$ and define
$$
 C(s)=\frac{2s^2+s\sqrt{6+10s^2}}6,\quad
 B(s)= C(s)-\frac{s}{45}(5-4C(s)-s^2).
$$
Then for every $\beta>0$
$$
 \boxed{\displaystyle
 \beta_{\rm SF}(2,\beta)\le\beta B(m)
       <\beta B\left(\frac{4\beta}{1+4\beta}\right).}              \tag{1}
$$
In particular $\beta-\beta_{\rm SF}>1/3$ for $\beta\ge1$. The saving in the last bound tends to $39/80$.

At zero twist write $c,d$ for the mean dot products of adjacent and opposite spins. Let $W=S+V_0$. Conditional on $W$, the two spins $V_\pm$ are independent with identical tilt $\beta W$. Thus $d=\mathbb E M(\beta|W|)^2\le m^2$ and
$$
 6c=\mathbb E |W| M(\beta |W|)
 \le m\sqrt{6+24c+6d}.
$$
The six neighbors have twelve adjacent and three opposite pairs. Solving the quadratic gives $0\le c\le C(m)$.

Make the Haar changes $V_\pm\mapsto V_\pm T_{\pm\phi/6}$. The two conditional fields become $V_0 T_{\pm 5\phi/6}+S T_{\mp\phi/6}$. Put $D=V_0-W/6$. Differentiating gives the **exact** identity
$$
 H=(5/12)\beta c-\frac{\beta^2}{4}
       \operatorname{Var}\big((V_+-V_-)\cdot (D e)\big).           \tag{2}
$$
The conditional mean of the current is zero. The transverse covariance eigenvalue of each tilted spin is $M(\beta r)/(\beta r)$ by the Ward identity, extended by $1/4$ at zero. It is at least $m/(6\beta)$. Indeed $M(t)/t=(1-{\rm s3C2}(t))/3$ decreases for $t>0$, since the law of absolute cosine $x$ is tilted by $\cosh(tx)$ and the covariance of $x^2$ with $x\tanh(tx)$ is nonnegative.

Average over three orthonormal choices of imaginary $e$. The left side and the first term of (2) are invariant by simultaneous conjugation. The three vectors $De$ are orthogonal of equal length, so at least $2/3$ of their average squared length is transverse to $W$. Moreover
$\mathbb E|D|^2=1-\mathbb E|W|^2/36=(5-4c-d)/6$
by transitivity on the six neighbors. Conditional independence therefore gives
$$
 \beta_{\rm SF}/\beta\le c-m(5-4c-d)/45\le B(m).
$$
$C$ and $B$ are increasing and convex on $[0,1]$ by differentiation, with $B(1)=1$, $B'(1)=39/20$. Use $m<4\beta/(1+4\beta)$ from the Lean Ward bound. For $s=4\beta/(1+4\beta)$ the lower saving $s(1-B(s))/(4(1-s))$ increases by convexity. At $s=4/5$, $B(s)<2/3$ by squaring the radical, proving the claims.

## 4. A finite bound for every pinned size

Let $N=L-1$. On the three-dimensional grid in coordinates $(x_0,x_2,x_3)$ let $h$ be discrete harmonic on $\{1,\ldots,N\}^3$ with boundary value 1 on the top contact set and zero at the other contacts. Keep nearest-neighbor edges having an interior endpoint and put $C_L=\sum_{\{u,v\}}(h_u-h_v)^2$. Then
$$
 c_L=L C_L/4.
$$
Indeed the linear Maxwell minimizer takes angle $h$ on all 1-links and zero elsewhere. Its derivative equations on direction 1 are harmonicity. On other free links they telescope in coordinate 1 since the profile is independent of that coordinate. The quadratic objective is convex.

Set $d_N=6+4(N-1)/(3N)$ and $J_N=N^2(1-1/d_N)$. I obtain
$$
 \boxed{\displaystyle
 H_L\le \frac{\beta m}{4}\big(2C_L+(L-2)J_N\big).}                \tag{3}
$$
On the two outer 1-link layers $x_1=0,L-1$, shift each free 1-link by $T_{\phi h_u}$ on its boundary endpoint (left on the first layer, right on the last). Since the transverse links at that endpoint are pinned, every active $(1,j)$ face there sees a single rotation of angle $(h_u-h_v)\phi$ up to sign and cyclic order. Each ordinary mean real trace is at most $m$, by conditioning on one free link with total tilt norm at most $6\beta$.

On an inner 1-link layer, shift just the $N^2$ links one step under the twisted contacts. Left multiply by $T_{\phi\lambda}$ conjugated by the outgoing 0-link to the corresponding top vertex. This is Haar preserving conditional on the other directions. The boundary-first top face now sees angle $(1-\lambda)\phi$ since the rotation cancels the corresponding fraction at its starting corner. Unshared remaining faces pay at most $\beta m\lambda^2/4$ per shifted link.

On a face shared by two shifted links, orient the two rotations oppositely and cyclically write the real trace as $\operatorname{Re}(T_{\lambda\phi} A T_{-\lambda\phi} B^{-1})$. Include the conjugating links in $A,B$. One shifted variable occurs once in just one of these two factors. With $A=(a,v), B=(b,w)$ the averaged negative second derivative over the three imaginary axes is $2\lambda^2 v\cdot w/3$. The two real traces $ab\pm v\cdot w$ each have absolute expectation at most $m$ by conditioning on that shifted variable. Hence this shared face costs at most $2\beta m\lambda^2/3$, an extra $2\lambda^2/3$ in units of $\beta m/4$ beyond the two separate charges. The original $H_L$ is invariant under axis conjugation and the variance subtraction only improves the upper estimate. There are $2N(N-1)$ shared pairs per inner layer, and no face contains 1-links from two layers. Total cost per inner layer in those units is bounded by
$N^2(1-2\lambda+d_N\lambda^2)$. Choose $\lambda=1/d_N$.

For $L=3,4$ the multipliers of $\beta m$ for the normalized response are $139/132$ and $50159/43555$. The Ward ceiling $m\le4\beta/(1+\sqrt{1+16\beta^2})$ therefore proves strict saving for $0<\beta<9174/1897$ at $L=3$ and $0<\beta<2184675245/1237774512$ at $L=4$. The estimate is insufficient by itself at arbitrary large $\beta$ there.

## 5. Exact large-$\beta$ coefficients for $L=2,3,4$

At each fixed $L$ the following expansion holds,
$$
 \beta_{\rm SF}(L,\beta)=\beta-s_L+O_L(\beta^{-1}).
$$

| $L$ | Free links after axial fixing | $c_L$ | $s_L$ |
|---|---:|---:|---:|
| 2 | 7 | $5/12$ | $39/80$ |
| 3 | 80 | $11/5$ | $88805819/139708800$ |
| 4 | 351 | $1405/238$ | $22668216000491362187/31320670465112555520$ |

In particular the positive $2\to4$ drop is $0.23624619\ldots+O(\beta^{-1})$. This proves its sign for sufficiently large $\beta$ at these fixed sizes. It supplies no explicit onset or estimate uniform in $L$.

**Stationary phase for the positive integral.** Fix the 0-links through height $L-2$ by successive internal gauge transformations from the bottom. This removes one Haar variable per interior vertex with unit Jacobian. At zero twist a flat field is pure gauge by elementary square moves on the box. The boundary is connected with identity links, so axial fixing makes the minimum unique. The identical linear path argument makes the reduced curl matrix $D$ injective. The Hessian at the minimum is therefore positive definite. Compactness and the implicit function theorem give a unique smooth minimum for small twists. Invariance by simultaneous conjugation about $e$ makes it abelian. Its link angle derivatives are $h=-(D^\top D)^{-1}D^\top b$, with $b$ the oriented twist column. The angles are odd by the symmetry taking $e$ to $-e$.

In right exponential coordinates based at the moving minimum, Haar density at zero is constant. The log integral has free energy
$\beta S_{\min}+(3n/2)\log\beta+\tfrac12\log\det H+\mathrm{const}+O_L(\beta^{-1})$
through two twist derivatives. Here $n$ is the number of remaining links and $H$ the action Hessian. For justification, near the minimum rewrite the recentered action exactly as $y^\top K(y,\phi)y/2$ by Taylor integration. The smooth positive square root gives local coordinates $K^{1/2}y$ with Hessian determinant Jacobian at zero. Integrate the resulting smooth density against the centered Gaussian, using Taylor through first order with bounded quadratic remainder for the density and both parameter derivatives. The complement is exponentially small with polynomial derivative factors by compactness. This proves the differentiated error estimate.

**Exact calculation.** Let $\delta=Dh+b$. Write the angular prefix $p_i$ at a free slot of sign $\sigma_i$ after a positive link, before a negative one. In the ordered plaquette product a right fluctuation $Y_i$ enters as $\sigma_i R_{\phi p_i}Y_i$ through the needed order, by conjugation about $e$. Multiplying quaternions gives the quadratic action on that face as $\cos(\phi\delta_f/2)|\sum_i u_i|^2/8+\sin(\phi\delta_f/2)\sum_{i<j} (u_i\times u_j)_3/4$, with $u_i=\sigma_i R_{\phi p_i}Y_i$. Consequently four times the longitudinal Hessian has entries contributed by $\sigma_i\sigma_j\cos(\phi\delta_f/2)$. Four times the complex transverse Hessian has this same diagonal and for earlier slot $i$ than $j$ the entry $\sigma_i\sigma_j\exp(i\phi(p_j-p_i-\delta_f/2))$ to second order. The opposite entry is conjugate.

Put $R=(D^\top D)^{-1}$ and let $B$ denote the second longitudinal derivative of this scaled Hessian, $iA,K$ the first and second transverse derivatives. The determinant formula is
$$
 -c_Ls_L=\tfrac12\operatorname{tr}(RB)+\operatorname{tr}(RK)
                    +\operatorname{tr}(RARA).
$$
The last term is nonpositive since $A$ is real skew. The two transverse summands separately depend on the moving frame. Their sum at $L=2$ agrees with the Lean rational total.

The following exact rational computation reproduces the table. I ran it independently of the [finite-difference script](scripts/wilson_4d_1loop_su2_vs_u1.py).

```python
from flint import fmpq_mat as Mat, fmpq as Q
from itertools import product, combinations
def trial(L):
    x1 = [(x,i) for i in range(4) for x in product(*(range(L) if j==i else range(1,L) for j in range(4))) if i or x[0]==L-1]
    n=len(x1)
    keys={e:i for i,e in enumerate(x1)}
    def step(x,i):
        return tuple(x[j]+int(j==i) for j in range(4))
    F=[]
    for i,j in combinations(range(4),2):
        for x in product(*(range(L) if k in (i,j) else range(1,L) for k in range(4))):
            e=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            F.append([(keys.get(q),s,int(q[0][0]==L and q[1]==1 and all(1<=q[0][k]<L for k in (2,3)))) for q,s in zip(e,[1,1,-1,-1])])
    D=Mat(n,n)
    z=Mat(n,1)
    for f in F:
        for i,s,_ in f:
            if i is None: continue
            for j,t,u in f:
                if j is not None:D[i,j]+=s*t
                z[i,0]+=s*t*u
    R=D.inv()
    h= -R*z
    A,B,K=[Mat(n,n) for i in range(3)]
    c=Q(0)
    for f in F:
        sl=[]
        v=Q(0)
        for i,s,u in f:
            q=h[i,0] if i is not None else Q(u)
            if i is not None:sl.append((i,s,v+(q if s>0 else 0)))
            v+=s*q
        d=v/2
        c+=d*d
        for a,(i,s,r) in enumerate(sl):
            for j,t,p in sl:
                B[i,j]-=s*t*d*d
            K[i,i]-=d*d
            for j,t,p in sl[a+1:]:
                phase=p-r-d
                A[i,j]+=s*t*phase; A[j,i]-=s*t*phase
                K[i,j]-=s*t*phase*phase; K[j,i]-=s*t*phase*phase
    tr=lambda V:sum(V[i,i] for i in range(n))
    trR=lambda V:sum(R[i,j]*V[j,i] for i in range(n) for j in range(n))
    Z=R*A
    a,b,e=trR(B)/2,trR(K),sum(Z[i,j]*Z[j,i] for i in range(n) for j in range(n))
    print(L,n,len(F),c, a,b,e, -a/c,-(b+e)/c,-(a+b+e)/c, flush=True)
for L in [2,3,4]:trial(L)
```

## 6. What the experiments can test

The [nonperturbative sweep](scripts/wilson_4d_l2_nonperturbative_check.py) uses quadrature for the one-spin mean and a Monte Carlo confidence allowance. The [finite-twist script](scripts/wilson_4d_sf_first_deriv_precision.py) uses $F'(\phi)$ divided by the derivative of the classical response at a nonzero angle. That ratio can differ from $F''(0)/c_L$ even after tree-level normalization. The [cylinder script](scripts/wilson_4d_cylinder_fourier_1loop.py) with abelian data at both ends and $\eta=\pi/4$ has periodic spatial directions and a different normalization again. None of these finite-size computations establishes a universal running coefficient. With the convention $\beta=4/g^2$, the quoted perturbative shift $11\log 2/(3\pi^2)$ is a comparison, not an inference from the pinned cube.

For ordinary periodic rectangle pressure, an interior conditional partition on a subbox must be integrated over fluctuating boundary links including all joining plaquettes. In particular, multiplying the pinned partition by a factor independent of the twist changes neither (1) nor its underlying response, and can change its absolute finite-volume contribution arbitrarily. There is no freedom to insert such factors into the prescribed Haar integral. This observation identifies the information missing from a curvature-only comparison. Even a bound for all $L$ here would need a gluing estimate on the actual boundary law and control of the finite scalar to bound $2\log Z(t)-\log Z(2t)$ at fixed spatial periods. No ordinary rectangle pressure threshold or physical mass gap follows from this audit.

## 7. Uniform saving with fluctuating exterior links and a periodic comparison

The following estimates use the ordinary $SU(2)$ Wilson action with half-trace and $\beta>0$. Retain **all eight** links incident to an interior vertex, and condition on every other link, with no small-field restriction. Call the 24 faces meeting those eight links the active faces. Allow arbitrary fixed transports on the outsides of these faces. In either or both of the two faces singled out in §2, let the outside transport run along a geodesic with quaternion speed $|v_\sigma|/2$, $\sigma=\pm$. The axes and signs can be different. Only these active-face interactions are varied. Denote the second derivative of the minus log integral of the active faces by $H_{\rm star}$.

Put
$$
 a_\beta=\sqrt{1+(7/(16\beta))^2}-7/(16\beta),\qquad
 g_\beta=a_\beta-\frac{[1-(40/3)(1-a_\beta)]_+^2}{20\beta}.
$$
Then, uniformly in the exterior and at every position on the geodesics,
$$
 \boxed{\displaystyle H_{\rm star}
      \le \frac{5\beta}{24}g_\beta (v_+^2+v_-^2).}                \tag{4}
$$
In particular $\beta(1-g_\beta)>1/3$ for $\beta\ge1$ and $\beta(1-g_\beta)\to 39/80$. For the two matching twists the limiting saving is sharp by §5. The first inequality follows already from $a_\beta$, since $\beta(1-a_\beta)=7/16+\beta-\sqrt{\beta^2+(7/16)^2}$ increases and exceeds $1/3$ at 1. The limit adds $1/20$ to $7/16$.

This is an upper bound only. For example, the active free energy of §2 is smooth and $4\pi$-periodic, with strictly positive second derivative at zero. Its second derivative is strictly negative somewhere, since its integral over one period vanishes. Those background twists give legitimate fixed exteriors. By continuity this also holds on an open set of exteriors of positive probability in the ordinary finite Wilson law. Thus positive stiffness does not hold for every exterior.

### 7.1. Two integration-by-parts bounds

In outward variables the density is proportional to
$\exp(\mathcal J)$, where $\mathcal J=\beta\sum_{ij}T_{ij}$, $T_{ij}=(V_i A_{ij})\cdot V_j$ with fixed unit quaternions $A_{ij}$, one term per edge of $K_{2,2,2,2}$. This follows by reading each plaquette from the central vertex. Write $c_{ij}=\mathbb E T_{ij}$ and $a_*=\max |c_{ij}|$. Conditioning on a single spin gives $a_*\le m=M(6\beta)$ as before.

For real heights $\lambda_i$ and unit imaginary $u$, vary $V_i$ by left multiplication by $\exp(s\lambda_i u)$ and denote the derivative by $D$. Haar invariance gives
$$
 \mathbb E (D\mathcal J)^2=-\mathbb E D^2\mathcal J
   =\beta\sum_{ij}(\lambda_i-\lambda_j)^2 c_{ij}
   \le\beta a_*\mathcal E(\lambda),\qquad
 \mathcal E(\lambda)=\sum_{ij}(\lambda_i-\lambda_j)^2.
$$
Also $(\mathbb E Df)^2\le\mathbb E f^2\,\mathbb E(D\mathcal J)^2$. Take $f=(V_i A_{ij})\cdot(uV_j)$, sum the three bounds over orthonormal imaginary $u$, and use $Df=(\lambda_i-\lambda_j)T_{ij}$. This gives
$$
 3(\lambda_i-\lambda_j)^2 c_{ij}^2
 \le (1-c_{ij}^2)\beta a_*\mathcal E(\lambda).
$$
The supremum of $(\lambda_i-\lambda_j)^2/\mathcal E$ for an adjacent pair is $7/24$. Indeed, in incidence matrix notation these ratios are maximized by projecting the corresponding unit coordinate onto the gradient space and taking its squared length. The 24 diagonal entries of that projection coincide by symmetry and sum to its rank 7. Apply this to an edge maximizing $|c_{ij}|$ to get $a_*^2+7a_*/(8\beta)\le1$, also trivial at $a_*=0$. Thus $a_*\le a_\beta$.

For the second bound, fix one of the spins $V=V_{1,\sigma}$ and call its six neighbors transported into its frame $X_j=V_j A_{jV}$, numbering the varying one first. Write
$$
 W=\sum_{j=1}^6 X_j,\quad Y=W/6,\quad D_0=X_1-Y,\qquad
 d=1-\frac{25c_1+\sum_{j=2}^6 c_j}{30},\quad c_j=\mathbb E(V\cdot X_j).
$$
Here $d\ge1-a_\beta$. For any fixed unit imaginary $e$ we have
$$
 \mathbb E |P_{W^\perp}(D_0 e)|^2
 \ \ge\ \frac{[1-(40/3)d]_+^2}{4\beta m}.                         \tag{5}
$$
At $W=0$ the projection is the identity. To prove (5), let $u,v$ be orthonormal imaginary axes perpendicular to $e$, and put $f_u=Y\cdot(X_1 u)$ and likewise $f_v$. Their sum of squares is bounded by the squared projection on the left. Indeed these are, up to signs and interchange, the components of $D_0 e$ tested against $Yu,Yv$, orthogonal to each other and to $W$, of length at most one.

Use the preceding variation with axis $X_1uX_1^{-1}$. Set height zero at vertex 1, $1/6$ at its opposite, $7/48$ at the other four neighbors of $V$, and $1/8$ at $V$ and its opposite. The axis is fixed along this flow, which preserves product Haar conditionally on $X_1$. Its energy is $1/8$, by direct summation or by noting the graph Laplacian is $1/6$ at the other five neighbors, $-5/6$ at 1 and zero at the last two vertices. The derivative satisfies
$$
 \mathbb E Df_u=\frac16\sum_{j=2}^6\lambda_j \mathbb E(X_j\cdot X_1)
 \ge\frac18-\frac14(1-c_1)-\frac1{18}\sum_{j=2}^6(1-c_j)
 \ge\frac18-\frac53d.
$$
For the first inequality use $|X_j-X_1|^2\le 2|X_j-V|^2+2|V-X_1|^2$. Applying Cauchy with Fisher upper bound $\beta m/8$ to each of $f_u,f_v$ proves (5).

### 7.2. Derivation of (4)

Within each sign write the varying field as $X_1\exp(v_\sigma\phi e/2)$ about its current position, with the exterior-dependent axis held fixed. In the integral substitute $V\exp(v_\sigma\phi e/12)$ for $V$. The six fields then have relative speeds $5v_\sigma/12$ and $-v_\sigma/12$ in round quaternion units. Their expected direct second derivative of the Wilson action including its coefficient is $(5\beta/24)v_\sigma^2(1-d)$. The score in the exponent is $(\beta v_\sigma/2)V\cdot(D_0e)$.

Condition on the six other spins. The two varied spins remain independent, even though the fields and axes can differ. Thus the total score variance is at least the sum of the two expected conditional variances. By the transverse covariance lower bound of §3 and (5), the contribution for this sign is bounded above by
$$
 \frac{5\beta}{24}v_\sigma^2
 \left(1-d-\frac{[1-(40/3)d]_+^2}{20\beta}\right).
$$
The bracket is nonincreasing for $d\ge1-a_\beta$. This follows by differentiation for $\beta\ge4/3$. For smaller $\beta$, $1-a_\beta>3/40$ already. Substituting the lower bound for $d$ and summing proves (4). No cancellation of the two conditional means was used.

The weaker ceiling with $m$ in place of $g_\beta$ also follows directly from §2. Use a separate transported sum $S_\sigma$ of five unit neighbors for each sign. Each radius has the form there, with its own $a,b,r$, including the vector treatment of $r=0$. The residual variance always subtracts. This explains why the scalar hcond argument continues to work at arbitrary exterior even without its special score cancellation.

### 7.3. A bound for the complete ordinary rectangular partition ratio

Here is one way to retain the normalization in an actual periodic comparison. Use a spatial three-torus of $V$ vertices, all spatial periods at least four, and $t\ge 2$ time ticks. Write $S(A)$ for the spatial sum of $1-\operatorname{Re}P$ on a slice. Let $K_t(A,B)$ be the open slab integral with both end slices fixed, **omitting their spatial terms**, integrating all time links and internal spatial links. Use probability Haar throughout. Then
$$
 Z_t=\int e^{-\beta S(A)}K_t(A,A)\,dA,\qquad
 Z_{2t}=\int e^{-\beta S(A)-\beta S(B)}K_t(A,B)^2\,dA\,dB.
$$
Time reversal gives the square. Hold every end link fixed except one spatial link in $B$. It occurs in exactly one face in $K_t$, a temporal plaquette. At its neighboring interior vertex one tick inward, all eight incident links are integrated. Conditional on the rest, the dependence on this end link occurs only in the active star integral of (4), with a single speed. Consequently along a **round unit-speed** geodesic of that end link
$$
 \frac{d^2}{ds^2}[-\log K_t(A,B)]\le h_\beta,\qquad h_\beta=\frac56\beta g_\beta.
$$
The speed parameter of (4) is 2. The variance from subsequently mixing the exterior again subtracts. This applies separately to every end link with the others arbitrary, including at unequal $A,B$.

Put $\theta(U)=\arccos\operatorname{Re}U$ and
$$
 I_\beta=\int \exp[-h_\beta\theta(U)^2-4\beta(1-\cos\theta(U))]\,dU,
 \qquad z(s)=\int e^{-s(1-\operatorname{Re}U)}\,dU.
$$
Let $\pi(A)=Z_t^{-1} e^{-\beta S(A)}K_t(A,A)$ be the density of the cut. For the **ordinary** loss $L=2\log Z_t-\log Z_{2t}$,
$$
 \boxed{\displaystyle
 L+\log\int\pi^2\,dA \ \le\ -(2V+1)\log I_\beta.}                  \tag{6}
$$
To see this, gauge fix a spanning tree independently on the two end slices. This is allowed by invariance of $K_t$ in each argument separately, and leaves $2V+1$ links per slice with product Haar. Explicitly, conditioning on the tree links, the changes of frame taking them to identity are fixed left and right rotations on each remaining link. Starting at any value of a single remaining $B$ link, move it through angle $\theta$ about a uniform imaginary axis. The expected loss in $2\log K_t$ is at most $h_\beta\theta^2$, since the linear term averages to zero. The expected increase of $\beta S(B)$ is at most $4\beta(1-\cos\theta)$ because each of its four affected traces averages to its initial value times $\cos\theta$. Jensen on the exponential and Haar integration over the angle show that the one-link integral of the positive integrand for $Z_{2t}$ dominates $I_\beta$ times its value at any specified link. Repeat, setting each integrated link to its counterpart in $A$. This yields $Z_{2t}\ge I_\beta^{2V+1} Z_t^2\int\pi^2\,dA$.

One entirely explicit consequence, for every $\alpha>0$, is
$$
\begin{aligned}
 L\le{}&-(2V+1)\log I_\beta+(2V-2)\log z(\alpha\beta)\\
 &+\frac{2\alpha}{t}\left[(3Vt-3)\log z(\beta/2)-(3Vt+1)\log z(6\beta)\right].
\end{aligned}                                                       \tag{7}
$$
Indeed, Jensen and entropy relative to the spatial Wilson law at coefficient $\alpha\beta$ give
$\log\int\pi^2\ge\int\pi\log\pi\ge-\alpha\beta\mathbb E_\pi S-\log Z_{\rm spatial}(\alpha\beta)$. By time translation and nonnegativity, $\beta\mathbb E_\pi S\le 2\log[Z_t(\beta/2)/Z_t(\beta)]/t$, using Jensen in the full law.

For completeness, on a $d$-torus with $M$ sites and lengths at least two, $d=3,4$, the bounds used here are
$$
 z(2(d-1)s)^{(d-1)M+1}\le Z(s)\le z(s)^{(d-1)(M-1)}.
$$
For the lower bound use the gauge-fixed product trial law of independent Haar links tilted by $2(d-1)s$ towards identity. Each remaining link occurs $2(d-1)$ times. A face containing $k$ free variables has expected price $1-c^k\le k(1-c)$ with $c$ the tilted mean real part. Jensen after dividing by the trial density proves the result. For the upper bound gauge fix every nonwrapping link in direction one and a spanning tree on the first transverse plane. If each plane has $m$ sites, the mixed faces over nonwrapping steps introduce all $(d-1)(M-m)$ transverse links on the subsequent planes in order. Mixed wrapping faces over the transverse tree introduce $m-1$ wrapping links starting with one freely chosen root link. Recurse within the first plane for $(d-2)(m-1)$ further face variables, with zero faces in dimension one. Order the first-plane variables before the mixed ones. Each chosen face introduces a new Haar variable by fixed rotations or inversion given its predecessors. Discarding all other nonnegative prices proves the upper bound. This proves (7).

The extensive loss in this last operation remains serious. By radial integration $I_\beta$ and $z(c\beta)$ for fixed $c>0$ are both of order $\beta^{-3/2}$ at large $\beta$. Thus the right hand side of (7) is $O_\alpha(V+\log(2+\beta))$, with the extensive $\log\beta$ terms canceled. Neither (6) nor (7) proves the order-one smallness demanded by [the rectangle test](WILSON_RECT_PRESSURE.md). In particular one cannot iterate (4) as a scalar update to the bare coupling. After integrating a star its exterior interaction generally contains functions of several links, and is no longer the input Wilson action in that argument.
