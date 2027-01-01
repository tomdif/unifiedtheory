# Bounded ordinary traces can coexist with a vanishing reflected trace

29 December 2026 · Finite construction for review · [Earlier five-symbol test](WILSON_REFLECTED_TRACE_COUNTEREXAMPLE.md) · [Wilson split](WILSON_REFLECTION_MATRICES.md) · [Moving labels](WILSON_REFLECTED_ROTOR.md) · [Checks](scripts/wilson_affine_arm_checks.py)

## 1. The obstruction

Consider the following particular transfer assumptions. A finite real symmetric matrix $T$ acting on two equal arms is positive semidefinite, has strictly positive entries and has Perron root one. Write $R$ for exchange of the arms. In addition suppose
$$
                 T=\sum_\gamma L_\gamma\otimes L_\gamma,\qquad
                             (L_\gamma)_{ik}\ge0 .                  \tag{1}
$$
Equivalently the step acts on matrices by nonnegative congruences $A\mapsto\sum L_\gamma A L_\gamma^t$. This includes a consequential piece of the geometry of a split transfer. In (1) the factors need not be symmetric. There need be no wall state.

There is a sequence of such matrices with **rank two** for which
$$
         1\le\operatorname{Tr} T^u\le 2\quad (u>0),\qquad
             \operatorname{Tr}(R T^m)\to0 \quad(m>0\text{ fixed}).
                                                                    \tag{2}
$$
In fact both limits $2,0$ can hold simultaneously along every sequence of mesh clocks $m_D/D\to t\in(0,\infty)$, with $D$ ticks per unit. There is no strictly positive lower bound from (1) and upper bounds on the earlier thermal traces alone, even if such upper bounds are given at **all positive clocks**. The [variant with translations](WILSON_REFLECTED_ROTOR.md) avoids leaving a second slow state in momentum zero.

## 2. Two rank-one summands from increasing lines

Index the intervals $I_i=[i,i+1)$, $0\le i<N$, $N\ge2$. In real Euclidean space on pairs put
$$
       g_{ij}=\int_{I_i\times I_j}
                \frac{\mathbf1_{x>y}}{\sqrt{x-y}}\,dx\,dy,\qquad
        Rg=g^t,\qquad F=g g^{\mathsf T}+(Rg)(Rg)^{\mathsf T}.
$$
The integrand is taken to be zero for $x\le y$. Here $g^t$ interchanges the two indices and $\mathsf T$ on the flattened vector is its Euclidean transpose. Put $a=\|g\|^2$ and $b=\langle g,Rg\rangle$. Every entry below the diagonal is positive, the diagonal is $4/3$, and entries above it vanish. Thus $a>b=16N/9>0$. More explicitly for $k=i-j$,
$$
       g_{ij}=\frac43\big((k+1)_+^{3/2}
                  -2 k_+^{3/2}+(k-1)_+^{3/2}\big).
$$

For a slope $s>0$ and intercept $h\in\mathbb R$ use the nonnegative matrix
$$
                L_{ik}(s,h)=\int_{I_i}\mathbf1_{I_k}(sx+h)\,dx .
$$
Then the exact identity is
$$
          F_{ij,kl}=\int_0^\infty\int_{\mathbb R}
                L_{ik}(s,h)L_{jl}(s,h)\,dh\,\frac{ds}{\sqrt s}.     \tag{3}
$$
Indeed, fix $x\in I_i,y\in I_j$, ignoring the null set of equality. Take $z=sx+h,w=sy+h$. The Jacobian has absolute value $|x-y|$ and the image is $(z-w)(x-y)>0$. The transformed density is $1/\sqrt{|x-y||z-w|}$. Its positive and negative order regions give the two terms of $F$. Tonelli applies and every entry is finite. Negative slopes integrated with $ds/\sqrt{|s|}$ instead give
$$
              (F R)_{ij,kl}=g_{ij}(Rg)_{kl}+(Rg)_{ij}g_{kl}.       \tag{4}
$$
The integral decompositions can be taken finite. Discard zero factors and weight the measure by $\|L\|_2^2$ with the Frobenius norm. The total mass is the sum of entries indexed by $(ii,kk)$ in (3) or (4). Divide the factors by $\|L\|_2$ and use the compact convex hull of the images $L\otimes L$ of the nonnegative unit sphere in finite dimension. This argument permits factors outside the support of the original slope parametrization. Products of maps of form (1) have the same form by multiplying corresponding factors.

## 3. Strict positivity, powers and a mesh limit

The matrix $F$ has nonzero eigenvalues $a+b,a-b$ on $g+Rg,g-Rg$ respectively. Its square has strictly positive entries since every row connects to every diagonal pair. Take
$$
            T=F^2/(a+b)^2,\qquad
            \lambda=\left(\frac{a-b}{a+b}\right)^2 .
$$
It meets (1) and has a simple even Perron root and a simple odd root $\lambda$. For $u>0$ the two traces are $1+\lambda^u$ and $1-\lambda^u$. For $1\le k\le N/2$ a nonzero entry at difference $k$ is at least $(k+1)^{-1/2}$, so
$$
       a\ge\frac N2 \sum_{k=1}^{\lfloor N/2\rfloor}\frac1{k+1},
       \qquad
       1-\lambda=\frac{4ab}{(a+b)^2}\le \frac{4b}{a}
                              =O(1/\log N).
$$
Consequently $1-\lambda^m=O(m/\log N)$ for every positive integer $m$. Taking $\log N_D\ge D^2$ gives the assertions for refining clocks. If a positive definite transfer is desired, add $\epsilon_D I$ to $T$ and divide by $1+\epsilon_D$, for example $\epsilon_D=N_D^{-4}$. The extra eigenvalues contribute $o(1)$ at every clock bounded below by one tick, including all the stated mesh limits. The strict rank-two assertion and the upper bound at arbitrarily short noninteger powers in (2) refer to the unperturbed matrices.

This gives no counterexample to a Wilson mass gap. In particular these matrices do not implement all longitudinal translations, a transverse plaquette action or a second transfer obtained by exchanging the long axis with the clock. The example also does not address a bound including an independently controlled information cost after the common wall variables have been supplied. It shows why the distinction in the [wall information estimate](WILSON_FINITE_WALL_INFORMATION.md) matters.
