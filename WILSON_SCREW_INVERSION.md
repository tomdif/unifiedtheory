# Inversion on a spatial torus with a shifted seam

28 December 2026 · Finite identity for review · [Triple reflection](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md) · [Application to the square of the trace](WILSON_SCREW_SQUARES.md)

## 1. Geometry and statement

Take isotropic $SU(2)$ Wilson weights at a common coefficient. In this section lengths count ticks. The clock $x$ has length $t$, the longitudinal spatial axis $y$ has even length $s$ and the transverse coordinates $z=(u,v)$ have periods $N,N$ with $N$ even. Work with periods at least four. For $a\in G=(\mathbb Z/N)^2$ take the spatial identification
$$
                        (y,z)\sim(y+s,z+2a).
$$
The seam is a screw boundary condition, meaning a translation on going once around the long direction. Close time by the inversion
$$
              I(y,z)=(-y,\mathbf1-z),\qquad \mathbf1=(1,1).
$$
This descends since inversion negates the period vectors. Reflections act on oriented links, using inversion of the group element when orientation reverses. The transverse reflections have centers on links. Write $L(t,s;a)$ for the trace with this closing and the projection onto the invariant space of all electric center flips on the spatial quotient. Scalar subtractions linear in four-volume may be made in every reading. Before subtraction $L$ is a positive Wilson integral averaged over seam bits.

The following three facts hold.

* Only translation characters $\chi$ of the spatial quotient with $\chi^2=1$ enter the time trace. Each surviving eigenvalue has a sign from the inversion. The ordinary Perron term on that quotient occurs with sign $+1$.
* As a function of $a$, $L$ has nonnegative Fourier coefficients. On varying $s$ with $a,t,N$ fixed, each coefficient is a positive sum of exponentials in $s$. The slopes are half the ordinary transfer log eigenvalues on the **rectangular** doubled cut $(N,N,2t)$ with the corresponding subtraction. The states are neutral, have zero momentum along the doubled direction, and have the specified transverse momentum up to the Fourier convention.
* Its Fourier average uses only zero momentum, neutral states even under each of the three coordinate site reflections on that doubled cut. No symmetry under interchange of $u,v$ is required.

For the first assertion conjugation by $I$ inverts translations and preserves the center projection on physical states. Non-self-inverse characters have zero diagonal block. The Perron claim follows from the positive transfer kernel and the symmetries. This observation also explains why on a finite mesh the exact test may include characters of order two.

## 2. The two different walls

Write $w\in[0,s/2]$ for the folded coordinate. Use the two strips with coordinates
$$
       (x,w,z),\qquad (x,-w,\mathbf1-z)
                  \quad(0\le x<t)
$$
in order round a new $x$ circle of length $2t$. In the absence of electric bits, the time joins are ordinary in these coordinates because both crossings apply $I$. The two copies of each end plane are the same physical links. At $w=0$ the pairing of the doubled wall is
$$
    J_0(x,z)=(x+t,\mathbf1-z),
$$
whereas at $w=s/2$ it is
$$
    J_a(x,z)=(x+t,\mathbf1+2a-z)=U_a J_0 U_{-a}(x,z).
$$
Here $U_a$ translates $z$ by $a$. The shift follows from $(-s/2,\mathbf1-z)\sim(s/2,\mathbf1-z+2a)$. The end laws thus use one independent Haar variable per pair of links of the wall, with the indicated orientation. This includes the links across the joins of the $x$ strips. Other tangential and normal links occur once. Plaquettes of a fixed plane are counted twice at half weight and all other plaquettes once, with Wilson trace unchanged by reversing orientation. This is an ordinary doubled transfer with two end measures related by translation, with no twist on its interior spatial periods.

## 3. The center labels

Here is an explicit way to choose the center representatives. A flat sign cochain has plaquette product $+1$ and is unchanged on physical states by a vertex sign coboundary. On the transverse torus at $w=0$, choose for each selected transverse bit the sign $-1$ on the links of that direction based at coordinate zero, extending across the other coordinate. Write $\eta_0$ for the product. These stacks are fixed by $z\mapsto\mathbf1-z$, including reversal of the indicated links. At the other end choose $\eta_a=U_a\eta_0$, fixed by $z\mapsto\mathbf1+2a-z$.

The two representatives have identical holonomies around the transverse cycles. Extend them to a flat cochain on the first half of the spatial cylinder. Explicitly pull back $\eta_0$ and multiply by a coboundary which is trivial at the first end and effects the change $\eta_0\mapsto\eta_a$ at the second. The vertex signs at the second end can be obtained by taking the product of signs on the bands between the two parallel stacks. Extend to the other half by $I$-reflection. The two boundary values agree on the overlaps by construction, so this produces an $I$-invariant flat cochain $\eta$ on the screw torus. The two transverse bits so represented, together with a flip on the $y$ cycle, span the three electric bits. A possible choice of the remaining holonomy of $\eta$ only permutes this last average.

Use $\Omega_\eta I$ for the time closing before averaging the $y$ bit. Removing the signs on the second sheet amounts to using the image by this involution there. It is an involution on the arrays since $\eta$ is $I$-invariant. Flatness leaves all interior plaquette prices unchanged. The time links are mapped by the geometric reflection alone, so time-normal plaquettes in a strip use the same sign on both parallel spatial links. At the joins the identified time-end spatial data already have this image. Thus the end constraints on the doubled wall are precisely
$$
       V(J_b e)=\eta_b(e)V(e),\qquad b=0,a,
$$
with signs extended independently of $x$ and $+1$ on $x$ links. These are consistent in both directions, with the same independent Haar law per pair.

The last bit can be placed on one $y$ bond layer on the second sheet next to $w=0$. At the time seam it changes the prices of the $xy$ plaquettes meeting that layer. On folding, these signs are implemented by a flip of the endpoint $x$ links at one join. Tangential prices are unaffected because the flip is flat on the wall. This is the operator $\Omega_x$ of the [neutral fold](WILSON_KLEIN_TUBES.md#31-the-two-readings). Averaging the bit projects by $(1+\Omega_x)/2$ at both ends since the projection commutes with the ordinary positive transfer $S$ in $w$. Translation of the end law by $a$ commutes with this projection.

Write $C_\eta$ for the projected first endpoint. With unnormalized transfers and the common scalar split accordingly the result is
$$
       L(t,s;a)=\tfrac14\sum_{\eta_0}
               \langle C_\eta,S^{s/2}U_a C_\eta\rangle.            \tag{1}
$$
An endpoint is a measure. One transfer on each side of the middle pairing first gives square-integrable functions, which justifies the formula for the spectral sums. Zero eigenvalues can be discarded at positive powers. Alternatively one may start at $s>4$ and only use (1) with that restriction.

## 4. Fourier restrictions

Each $C_\eta$ is invariant under the transverse center flips. Choose the same fixed link-centered representatives as for $\eta_0$ and flip the two partners together. It is invariant under all $x$ translations and the $x$ site reflection, which preserve $\eta_0$ and commute with $J_0$ modulo the circumference. Each transverse link reflection about the chosen center also preserves the stacks and commutes with the pairing. The $x$ projection respects these symmetries on physical states. Averaging $U_a$ over $G$ now gives invariance under the transverse translations as well, so at transverse momentum zero the link reflections equal the site reflections.

For an orthonormal simultaneous eigenbasis of $S$ and translations, the coefficients of the characters in (1) are sums of squared absolute endpoint projections times nonnegative powers. This proves the assertions. In particular
$$
        |\widehat L_p(t,s)|^2
       \le\widehat L_p(t,s-d)\widehat L_p(t,s+d)                    \tag{2}
$$
for even compatible differences by Cauchy–Schwarz. Although (1) uses a half displacement $a$, the left side of (1) only depends on $2a$ modulo the periods. Changing $a$ by a half-period therefore gives the same pairing. Odd Fourier indices in either transverse component vanish. None of these assertions requires an energy estimate on a skew spatial quotient.

