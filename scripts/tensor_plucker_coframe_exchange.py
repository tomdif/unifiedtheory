"""Finite-matrix tests of a Plücker exchange and a coframe kinetic susceptibility."""

from itertools import combinations
from functools import reduce

import numpy as np
from scipy.linalg import expm


triples = list(combinations(range(6), 3))


def slater(graph):
    frame = np.vstack((np.eye(3), graph))
    return np.array([np.linalg.det(frame[list(i)]) for i in triples])


def compound_three(orbital):
    return np.array([[np.linalg.det(orbital[np.ix_(i, j)]) for j in triples] for i in triples])


def destruction_maps():
    pairs = list(combinations(range(6), 2))
    maps = np.zeros((6, len(pairs), len(triples)))
    for col, tri in enumerate(triples):
        for pos, orbital in enumerate(tri):
            pair = tri[:pos] + tri[pos+1:]
            maps[orbital, pairs.index(pair), col] = (-1)**pos
    return maps


def check_slater():
    orbital = np.block([[np.zeros((3,3)), np.eye(3)], [np.eye(3), np.zeros((3,3))]])
    swap = compound_three(orbital)
    s = np.diag([2., 3., 1/6])
    tangent = np.array([[.1,.3,-.1],[.3,.4,.2],[-.1,.2,-.5]])
    sqrt_s = np.sqrt(s)
    u = slater(s)
    u /= np.linalg.norm(u)
    overlap0 = u@swap@u
    for step in (.032,.016,.008):
        t = sqrt_s@expm(step*tangent)@sqrt_s
        v = slater(t)
        v /= np.linalg.norm(v)
        overlap1 = v@swap@v
        overlap = u@swap@v
        raw = slater(s)@swap@slater(t)
        assert abs(raw-np.linalg.det(s+t)) < 5e-13
        log_metric = 8*np.log(overlap/np.sqrt(overlap0*overlap1))/step**2
        assert abs(log_metric-np.trace(tangent@tangent)) < .001
        # The signed two-copy operator (P times P)(F-I) acts by inspection.
        matrix_element = np.kron(u@swap,v@swap)@(np.kron(v,u)-np.kron(u,v))
        assert abs(matrix_element-(overlap**2-overlap0*overlap1)) < 1e-13
    remove = destruction_maps()
    def slater_defect(x):
        v = remove@x
        gamma = v.conj()@v.T
        return 3-np.trace(gamma@gamma).real
    assert abs(slater_defect(u)) < 1e-13
    escaped = expm(-.3j*swap)@u
    defect = slater_defect(escaped)
    assert defect > .1
    print(f"Slater orbit: metric {log_metric:.7f} vs {np.trace(tangent@tangent):.7f}, "
          f"orbital-swap Hamiltonian finite-time defect {defect:.7f}")


def spin_operators():
    pauli = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
    ops = []
    for site in range(4):
        ops.append([reduce(np.kron, [p/2 if i==site else np.eye(2) for i in range(4)]) for p in pauli])
    return np.array(ops)


def check_coframe():
    rng = np.random.default_rng(2917)
    spin = spin_operators()
    singlet = np.array([0,1,-1,0])/np.sqrt(2)
    eta = np.kron(singlet,singlet)
    a,b = spin[0]+spin[1],spin[2]+spin[3]
    d,e = spin[0]-spin[1],spin[2]-spin[3]
    h0 = -sum(ai@bi for ai,bi in zip(a,b))
    tensor = np.array([di@ej@eta for di in d for ej in e]).T
    assert np.linalg.norm(tensor.conj().T@tensor-np.eye(9)) < 3e-14
    even = np.column_stack((eta,tensor))
    h = even.conj().T@h0@even
    assert np.allclose(np.linalg.eigvalsh(h), [-1]*5+[0]+[1]*3+[2])
    worst = 0.
    for _ in range(20):
        rods = np.eye(3)+.35*rng.normal(size=(3,3))
        if np.linalg.det(rods)<0:
            rods[:,0] *= -1
        metric = rods@rods.T
        pi = rng.normal(size=(3,3))
        pi = (pi+pi.T)/2
        p = 2*pi@rods
        body = rods.T@p
        assert np.linalg.norm(body-body.T)<1e-13
        drive = sum(body[i,j]*(d[i]@e[j]) for i in range(3) for j in range(3))
        coupling = even.conj().T@drive@even
        adm = 4*(np.trace((metric@pi)@(metric@pi))-.5*np.trace(metric@pi)**2)
        wave = tensor.conj().T@drive@eta
        susceptibility = -np.vdot(wave,np.linalg.solve(h[1:,1:],wave)).real
        err = abs(adm-susceptibility)
        assert err < 1e-11
        worst = max(err,worst)
    # The unique interacting root near the bare eta level is evaluated
    # on the even block, avoiding the exact odd-sector zero eigenvalues.
    shifts = []
    for epsilon in (.004,.002,.001):
        eig = np.linalg.eigvalsh(h+epsilon*coupling)
        shifts.append(eig[np.argmin(abs(eig))]/epsilon**2)
    assert abs(shifts[-1]-adm) < .07*abs(shifts[0]-adm)+1e-7
    assert abs(shifts[-1]-adm) < .01*max(1,abs(adm))
    # The minus sign and factor of two survive independent trace and shear probes.
    for mode,target in ((np.eye(3)/np.sqrt(3),-.5),(np.diag([1.,-1.,0])/np.sqrt(2),1.)):
        vec = mode.ravel()
        val = -np.vdot(vec,np.linalg.solve(h[1:,1:],vec)).real
        assert abs(val-target)<1e-13
    print(f"Coframe: worst exact susceptibility error {worst:.3g}, true "
          f"eta eigenfrequency/epsilon^2 {shifts[-1]:.7f}, limit {adm:.7f}")


def wedge_one(vector, grade):
    old = list(combinations(range(3), grade))
    new = list(combinations(range(3), grade+1))
    op = np.zeros((len(new),len(old)))
    for j, occ in enumerate(old):
        for i in range(3):
            if i not in occ:
                target = tuple(sorted((i,)+occ))
                op[new.index(target),j] = (-1)**target.index(i)*vector[i]
    return op


def check_volume_resolvent():
    # Payload basis labels both dimer triplets in their Cartesian bases.
    spin = spin_operators()
    singlet = np.array([0,1,-1,0])/np.sqrt(2)
    eta = np.kron(singlet,singlet)
    a,b = spin[0]+spin[1],spin[2]+spin[3]
    da,db = spin[0]-spin[1],spin[2]-spin[3]
    tensors = np.array([di@dj@eta for di in da for dj in db]).T
    cross = tensors.conj().T@(-sum(ai@bi for ai,bi in zip(a,b)))@tensors
    # Source arm. The single B-triplets form the three components of each
    # input leg; exciting d_A by rod row E_a transfers them into TT.
    single = np.array([operator@eta for operator in db]).T
    rng = np.random.default_rng(54679)
    vol_errors, freq_errors = [], []
    for repeat in range(4):
        rods = np.eye(3)+.2*rng.normal(size=(3,3))
        volume = np.linalg.det(rods)
        assert volume > 0
        pi = rng.normal(size=(3,3)); pi = (pi+pi.T)/2
        p = 2*pi@rods
        q=rods@rods.T
        w1,w2,w3 = [wedge_one(row,k) for k,row in enumerate(rods)]
        # The order w3 w2 w1 is -det E for left wedge insertion.
        assert abs((w3@w2@w1)[0,0]+volume)<1e-14
        m = np.zeros((8*9,8*9),complex)
        m[:27,:9]=np.kron(w1,np.eye(9)); m[:27,9:36]=np.eye(27)
        m[27:54,9:36]=np.kron(w2,np.eye(9)); m[27:54,36:63]=np.eye(27)
        m[54:63,36:63]=np.kron(w3,np.eye(9)); m[54:63,63:72]=np.eye(9)
        m[63:,63:]=cross
        zero = np.zeros_like(m)
        fast = np.block([[zero,m.conj().T],[m,zero]])
        start = np.eye(144)[:,:9]
        finish = np.eye(144)[:,-9:]
        port = (start+finish)/np.sqrt(2)
        end_inverse = port.conj().T@np.linalg.solve(fast,port)
        vol_errors.append(np.linalg.norm(end_inverse-np.linalg.inv(cross)/volume))
        assert vol_errors[-1] < 1e-12
        # One dimer pair covering the three rows and the three B-triplets.
        transfer = np.hstack([tensors.conj().T@sum(row[i]*da[i] for i in range(3))@single
                              for row in rods])
        arm = port@transfer
        fast = np.block([[fast,np.zeros((144,9)),arm],
                         [np.zeros((9,144)),np.zeros((9,9)),np.eye(9)],
                         [arm.conj().T,np.eye(9),np.zeros((9,9))]])
        source = np.concatenate((np.zeros(144),p.ravel(),np.zeros(9)))
        physical = -np.vdot(source,np.linalg.solve(fast,source)).real
        desired = 4*(np.trace((q@pi)@(q@pi))-.5*np.trace(q@pi)**2)/volume
        assert abs(physical-desired)<1e-11
        if repeat==0:
            errors=[]
            for epsilon in (.004,.002,.001):
                full = np.block([[np.zeros((1,1)),epsilon*source.conj()[None,:]],
                                 [epsilon*source[:,None],fast]])
                levels = np.linalg.eigvalsh(full)
                observed = levels[np.argmin(abs(levels))]/epsilon**2
                errors.append(abs(observed-desired))
            assert errors[-1] < .08*errors[0]+1e-7
            freq_errors=errors
    print(f"Exterior-volume plus source arms: exact max endpoint error {max(vol_errors):.2g}; "
          f"physical-lapse eigenfrequency coefficient errors "
          f"{freq_errors[0]:.4g}, {freq_errors[1]:.4g}, {freq_errors[2]:.4g}")


def check_smoothed_curvature():
    from tensor_coframe_curvature_response import derivative, diagnostic, EPS
    axis = np.arange(42)*2*np.pi/42
    x,y=np.meshgrid(axis,axis,indexing="ij")
    frames = np.broadcast_to(np.eye(3),x.shape+(3,3)).copy()
    frames[...,0,1]=.12*np.sin(x-y)
    frames[...,1,2]=.23*np.cos(2*x+y)
    scale=np.exp(.14*np.cos(x)+.17*np.sin(y))
    frames*=scale[...,None,None]
    lapse=1+.32*np.cos(x)+.11*np.cos(x-y)
    scalar,b=diagnostic(frames,return_fields=True)
    v=np.linalg.det(frames)
    der=np.stack([derivative(lapse[...,None,None]**2*frames,i) for i in range(3)],axis=-3)
    curl=np.einsum("kij,...iaj->...ak",EPS,der)
    right=(curl@frames.swapaxes(-1,-2))/(v*lapse)[...,None,None]
    spin=spin_operators()
    a,bb=spin[0]+spin[1],spin[2]+spin[3]
    d,e=spin[0]-spin[1],spin[2]-spin[3]
    singlet=np.array([0,1,-1,0])/np.sqrt(2)
    eta=np.kron(singlet,singlet)
    basis=np.array([di@ej@eta for di in d for ej in e]).T
    levels=basis.conj().T@(-sum(ai@bi for ai,bi in zip(a,bb)))@basis
    left9,right9=b.reshape(x.shape+(9,)),right.reshape(x.shape+(9,))
    bilinear=-np.einsum("...i,ij,...j->...",left9,np.linalg.inv(levels),right9).real
    seen=np.mean(v*bilinear); curvature=-np.mean(v*lapse*scalar)
    unsmeared_gradient=-np.mean(v*lapse*np.einsum("...i,ij,...j->...",left9,
                                                   np.linalg.inv(levels),left9).real)
    assert abs(seen-curvature)<1e-12 and abs(seen-unsmeared_gradient)>.05
    print(f"Arbitrary-lapse signed curvature {seen:.9f}, Levi-Civita {curvature:.9f}, "
          f"missing the lapse derivative gives {unsmeared_gradient:.9f}")


def check_frame_ward():
    from tensor_coframe_curvature_response import diagnostic, EPS
    axis=2*np.pi*np.arange(32)/32
    x,y=np.meshgrid(axis,axis,indexing="ij")
    rx=np.broadcast_to(np.eye(3),x.shape+(3,3)).copy()
    ry=rx.copy()
    rx[...,1,1]=rx[...,2,2]=np.cos(x)
    rx[...,2,1],rx[...,1,2]=np.sin(x),-np.sin(x)
    ry[...,0,0]=ry[...,2,2]=np.cos(y)
    ry[...,0,2],ry[...,2,0]=np.sin(y),-np.sin(y)
    frame=rx@ry
    r,b=diagnostic(frame,return_fields=True)
    assert np.max(abs(r))<1e-10
    vf=-np.einsum("iad,...ad->...i",EPS,b)
    v=np.einsum("...ia,...a->...i",np.linalg.inv(frame),vf)
    assert np.max(abs(v[...,1]+np.sin(y)))<2e-13
    lapse=1+.2*np.cos(y)
    sym=(b+b.swapaxes(-2,-1))/2
    tr=np.trace(b,axis1=-1,axis2=-2)
    torsion=np.sum(sym**2-(b-sym)**2,axis=(-2,-1))-.5*tr**2
    uncorrected=np.mean(lapse*torsion)
    correction=np.mean(-.2*np.sin(y)*v[...,1])
    assert abs(correction-.1)<1e-13 and abs(uncorrected+2*correction)<1e-13
    print(f"Flat rotating coframe: unique lapse-gradient Ward coefficient "
          f"{-uncorrected/correction:.9f}")


def check_clifford_clock():
    # The orthonormal exterior basis uses each b<c component only once.
    pairs=list(combinations(range(4),2))
    triples4=list(combinations(range(4),3))
    contraction=np.zeros((4,24))
    wedge=np.zeros((4,24))
    for a in range(4):
        for pos,(b,c) in enumerate(pairs):
            k=6*a+pos
            if a==b:
                contraction[c,k]=1
            elif a==c:
                contraction[b,k]=-1
            else:
                target=tuple(sorted((a,b,c)))
                wedge[triples4.index(target),k]=(-1)**target.index(a)
    assert np.array_equal(contraction@contraction.T,3*np.eye(4))
    assert np.array_equal(wedge@wedge.T,3*np.eye(4))
    assert np.linalg.norm(contraction@wedge.T) == 0
    schur=.5*np.eye(24)-.5*contraction.T@contraction-.25*wedge.T@wedge
    assert np.allclose(np.linalg.eigvalsh(schur),[-1]*4+[-.25]*4+[.5]*16)
    fast=np.diag([-2.]*24+[2.]*4+[4.]*4)
    rng=np.random.default_rng(5419)
    worst=0.
    for _ in range(8):
        compact=rng.normal(size=(4,6))
        t=np.zeros((4,4,4))
        for k,(b,c) in enumerate(pairs):
            t[:,b,c],t[:,c,b]=compact[:,k],-compact[:,k]
        trace=np.einsum("aab->b",t)
        invariant=.25*np.sum(t*t)+.5*np.einsum("abc,cba",t,t)-trace@trace
        x=compact.ravel()
        # Twice the exterior-Hilbert quadratic equals tensor convention
        # summing both (b,c) and (c,b).
        worst=max(worst,abs(2*x@schur@x-invariant))
        assert worst<3e-13
    # Static clock test: t_{0a0}=w_a with spatial trace V_i=sum_j t_jji.
    # Then total torsion shifts by +2 w.V, with no w^2.
    spatial=rng.normal(size=(3,3))
    from tensor_coframe_curvature_response import EPS
    full=np.zeros((4,4,4))
    full[1:,1:,1:]=np.einsum("bcd,ad->abc",EPS,spatial)
    vector=np.einsum("aab->b",full)[1:]
    w=rng.normal(size=3)
    def ports(t):
        x=np.array([[t[a,b,c] for b,c in pairs] for a in range(4)]).ravel()
        return np.concatenate((x,contraction@x,wedge@x))
    source0=ports(full)
    full[0,1:,0]=w; full[0,0,1:]=-w
    source=ports(full)
    baseline=-2*source0@np.linalg.solve(fast,source0)
    detected=-2*source@np.linalg.solve(fast,source)
    assert abs(detected-baseline-2*w@vector)<2e-13
    levels=[]
    for eps in (.004,.002,.001):
        coupled=np.block([[np.zeros((1,1)),eps*source[None,:]],
                          [eps*source[:,None],fast]])
        eig=np.linalg.eigvalsh(coupled)
        levels.append(2*eig[np.argmin(abs(eig))]/eps**2-baseline)
    assert abs(levels[-1]-2*w@vector)<.07*abs(levels[0]-2*w@vector)+1e-6
    # At zero source this second realization has a unique true ground at 0.
    # A rotated positive pin supplies the isotropic second-order contact term.
    def ground_energy(payload,epsilon):
        direct=payload[:24]
        z=np.concatenate(([1.],epsilon*direct))
        z/=np.linalg.norm(z)
        ref=np.eye(25)[:,0]
        pins=2*np.eye(25)-np.outer(ref,ref)-np.outer(z,z)
        reg=np.diag([2.]*4+[4.]*4)
        off=epsilon*np.outer(ref,payload[24:])
        full_h=np.block([[pins,off],[off.T,reg]])
        return np.linalg.eigvalsh(full_h)[0]
    ge=[]
    for eps in (.004,.002,.001):
        signal=2*(ground_energy(source,eps)-ground_energy(source0,eps))/eps**2
        ge.append(signal/(w@vector))
    assert abs(ge[-1]-2)<.07*abs(ge[0]-2)+1e-6
    assert abs(ge[-1]-2)<1e-4
    print(f"Unique ground Clifford clock: finite-source gain {ge[-1]:.8f}; bare gap 2")
    print(f"Clifford clock: 4D torsion Schur error {worst:.2g}, exact gain "
          f"{(detected-baseline)/(w@vector):.9f}, finite-source gain "
          f"{levels[-1]/(w@vector):.8f}")


def check_gaussian_contact():
    from scipy.linalg import eigh
    from scipy.special import eval_hermite, gammaln
    from numpy.polynomial.hermite import hermgauss
    # Check the exact overlap by direct quadrature in oscillator eigenfunctions.
    q=np.array([[1.4,.2,-.3],[.2,1.1,.1],[-.3,.1,.8]])
    vals=np.linalg.eigvalsh(q)
    volume=np.sqrt(np.linalg.det(q))
    width=.28
    def one_dimensional_overlaps(variance):
        coeff=.5*(1/variance+1/width**2)
        nodes,weights=hermgauss(24)
        answer=[]
        for n in range(5):
            pref=np.pi**(-.5)*variance**(-.25)/np.sqrt(width*coeff)
            pref*=np.exp(-.5*(n*np.log(2)+gammaln(n+1)))
            answer.append(pref*np.dot(weights,eval_hermite(n,nodes/np.sqrt(coeff*variance))))
        return np.array(answer)
    coeffs=[one_dimensional_overlaps(v) for v in vals]
    contact=np.kron(np.kron(coeffs[0],coeffs[1]),coeffs[2])
    c0=contact[0]
    predicted=1/(volume*np.linalg.det(np.eye(3)+width**2*np.linalg.inv(q)))
    assert abs(c0**2/(8*width**3)-predicted)<2e-14
    # The projection onto finitely many oscillator levels keeps the exact
    # ground overlap. Complete its contact norm with one extra gapped level.
    contact=np.append(contact,np.sqrt(1-contact@contact))
    levels=np.array([2*(i*vals[0]+j*vals[1]+k*vals[2])
                     for i in range(5) for j in range(5) for k in range(5)]+[20.])
    t_norm,an,bn=1.4,.7,1.1
    measure=.5*t_norm**2-.5*an**2-.25*bn**2
    n=len(levels)
    # The contact pin's analytic two-by-two blocks avoid allocating a redundant
    # Clifford-tensor fiber. Its virtual denominators are 2,2,4.
    gaps=np.diag([2.,2.,4.])
    vals_at=[]
    for eps in (.02,.01,.005):
        rotation=eps*t_norm
        base=np.diag(levels)+rotation**2/(1+rotation**2)*np.outer(contact,contact)
        det=gaps.copy(); det[0,0]-=rotation**2/(1+rotation**2)
        hop=np.outer(contact,[-rotation/(1+rotation**2),eps*an,eps*bn])
        matrix=np.block([[base,hop],[hop.T,det]])
        g=eigh(matrix,subset_by_index=[0,0],eigvals_only=True)[0]
        vals_at.append(g/(eps**2*8*width**3*measure))
    assert abs(vals_at[-1]-predicted)<.07*abs(vals_at[0]-predicted)+1e-7
    assert max(abs(np.array(vals_at)-predicted))<.01
    exact_narrow=1/(volume*np.linalg.det(np.eye(3)+.01**2*np.linalg.inv(q)))
    assert abs(exact_narrow-1/volume)<.0004
    print(f"True Gaussian contact ground: eigenfrequency factor {vals_at[-1]:.8f} "
          f"vs exact {predicted:.8f}; narrow limit {1/volume:.8f}")


def check_five_replicas():
    from scipy.special import ndtri
    from scipy.stats import qmc
    rng=np.random.default_rng(6471)
    x=rng.normal(size=(3,5))
    q=x@x.T/5
    pi=rng.normal(size=(3,3)); pi=(pi+pi.T)/2
    p=2*pi@x/5
    k=x@p.T
    sym=(k+k.T)/2
    antisym=(k-k.T)/2
    signed=np.sum(sym**2)-np.sum(antisym**2)-.5*np.trace(k)**2
    target=4*(np.trace(q@pi@q@pi)-.5*np.trace(q@pi)**2)
    assert np.linalg.norm(antisym)>.01 and abs(signed-target)<2e-13
    assert np.linalg.norm(x.T@p-p.T@x)<2e-13
    g=rng.normal(size=3)
    flux=sum((g@np.cross(x[:,a],x[:,b]))**2 for a,b in combinations(range(5),2))/25
    assert abs(flux-g@(np.linalg.det(q)*np.linalg.inv(q))@g)<1e-13
    # Direct Haar orbit sampling. The five-coordinate vector u is the
    # first column of a Haar orthogonal matrix. Re-use its samples at
    # several bounded contact radii, using a strongly sheared Gram metric.
    gaussian=ndtri(qmc.Sobol(5,scramble=True,seed=746).random_base2(18))
    sphere=gaussian/np.linalg.norm(gaussian,axis=1)[:,None]
    pos=sphere@x.T
    ellipsoid=np.einsum('ni,ij,nj->n',pos,np.linalg.inv(q),pos)/5
    # In five total coordinates the projected length squared is Beta(3/2,1).
    assert max(abs(np.mean(ellipsoid<t)-t**1.5) for t in (.1,.4,.8))<.002
    v=np.sqrt(np.linalg.det(q))
    c=3/(4*np.pi*5**1.5)
    ratios=[]
    max_r=np.sqrt(5*np.min(np.linalg.eigvalsh(q)))
    for a in (.65*max_r,.92*max_r):
        probability=np.mean(np.sum(pos**2,axis=1)<a*a)
        estimated=probability/(4*np.pi*a**3/3)
        ratios.append(estimated*v/c)
    assert max(abs(np.array(ratios)-1))<.012
    print(f"Five-replica Gram code: two finite-contact density ratios "
          f"{ratios[0]:.5f}, {ratios[1]:.5f}; scalar cofactor error {abs(flux-g@(np.linalg.det(q)*np.linalg.inv(q))@g):.2g}")


def check_spectral_curvature():
    # Homogeneous round S^3 permits an exact independent spectral sum.
    radius=1.7
    vol=2*np.pi**2*radius**3
    ricci=6/radius**2
    errors=[]
    for mass in (5.,10.,20.):
        b=np.sqrt((mass*radius)**2-1)
        trace=np.pi*radius**4/4*(1/(b*np.tanh(np.pi*b))-np.pi/np.sinh(np.pi*b)**2)
        normalized=(trace-vol/(8*np.pi*mass))*96*np.pi*mass**3/(vol*ricci)
        errors.append(abs(normalized-1))
    assert errors[-1]<.001 and errors[-1]<.07*errors[0]
    # Mobile and immobile fermion pair. Paired BdG single-particle matrix
    # [P-delta, g*C; g*C, -delta] has ground energy shift given by the sum of
    # its negative eigenvalues minus the g=0 value. N need not commute with A.
    rng=np.random.default_rng(5541)
    lap=rng.normal(size=(9,9)); lap=lap.T@lap/9
    lapse=.5+rng.random(9)
    p=(np.eye(9)+lap)@(np.eye(9)+lap)
    delta=.35
    check=-np.trace(np.diag(lapse)@np.linalg.inv(p))
    diff=[]
    for g in (.08,.04,.02):
        hop=g*np.diag(np.sqrt(lapse))
        h=np.block([[p-delta*np.eye(9),hop],[hop,-delta*np.eye(9)]])
        vals=np.linalg.eigvalsh(h)
        vac=(np.sum(vals[vals<0])+9*delta)/g**2
        diff.append(abs(vac-check))
    assert diff[-1]<.07*diff[0]
    print(f"Spectral-curvature fermion vacuum: finite matrix coefficient error "
          f"{diff[0]:.3g} -> {diff[-1]:.3g}; S^3 curvature ratio {normalized:.8f}")


def check_native_quintet_contact():
    from microscopic_spin_two_audit import exact_cell
    cell,_=exact_cell()
    ident=np.eye(16)
    omega=cell['omega']
    states=cell['states']
    p0,p2,p1,bad=cell['projectors']
    annih=cell['annih']
    rng=np.random.default_rng(318)
    unit,_=np.linalg.qr(rng.normal(size=(5,5))+1j*rng.normal(size=(5,5)))
    u=ident-p2+states@unit@states.conj().T
    onsite=.2*p2+1.1*p1+1.6*bad
    assert np.linalg.norm(u@onsite-onsite@u)<3e-13
    bond=np.kron(p2,ident)+np.kron(ident,p2)
    for b in annih:
        bond-=np.kron(b.T.conj(),b)+np.kron(b,b.T.conj())
    u2=np.kron(u,u)
    assert np.linalg.norm(bond@u2-u2@bond)<1e-12
    high=p1+bad
    neutral=bond+np.kron(high,ident)+np.kron(ident,high)
    neutral_dim=np.count_nonzero(abs(np.linalg.eigvalsh(neutral))<1e-10)
    assert neutral_dim==6
    # Two independently located coordinate samples are enough to check a
    # Gram element and all ten one-particle form factors exactly up to roundoff.
    vac=np.kron(omega,omega)
    one=np.column_stack([np.kron(omega,s) for s in states.T]+
                        [np.kron(s,omega) for s in states.T])
    fields=[op+op.conj().T for op in annih]
    gram=sum(np.kron(f,f) for f in fields)/5
    parity=np.kron(ident-2*p2,ident-2*p2)
    assert np.linalg.norm(gram@parity-parity@gram)<1e-13
    assert np.linalg.norm(parity@one+one)<1e-13
    assert np.linalg.norm(parity@vac-vac)<1e-13
    leak=np.linalg.norm(one.conj().T@gram@vac)
    assert leak<1e-13 and np.linalg.norm(gram@vac)>.1
    direction=rng.normal(size=5)
    d=np.linalg.norm(direction)
    local=sum(w*f for w,f in zip(direction,fields))
    widths=(20,80,320)
    errors=[]
    for n in widths:
        c=np.vdot(omega,expm(1j*local/np.sqrt(n))@omega)
        assert abs(c-np.cos(d/np.sqrt(n)))<1e-13
        errors.append(abs(c**n-np.exp(-d*d/2)))
    assert errors[-1]<.1*errors[0]
    print(f"Native four-spin quintet: U(5) bond commutator "
          f"{np.linalg.norm(bond@u2-u2@bond):.2g}, one-particle Gram amplitude "
          f"{leak:.2g}, quadrature characteristic errors "
          f"{errors[0]:.3g} -> {errors[-1]:.3g}")


def check_native_clock_bracket():
    g=.7
    def energy(p):
        return 2*g*np.sum(1-np.cos(p))
    def link(mu,p,q):
        return g*np.sum((1-mu+mu*np.exp(1j*q))*
                        (1-np.exp(-1j*(p+q)))*(1-np.exp(1j*p)))
    p=np.array([.41,.26,-.17])
    direction=np.array([.7,-.21,.27])
    target=energy(p)*2*g*np.dot(np.sin(p),direction)
    for gain in (-1.,0.,.5,1.,2.):
        q=1e-6*direction
        measured=(energy(p+q)-energy(p))*link(gain,p,q)/1e-6
        assert abs(measured-target)<1e-6
    # Check the underlying one-dimensional finite lattice matrix.
    n=47
    pos=np.arange(n)
    d=np.eye(n)-np.roll(np.eye(n),-1,axis=0)
    p0=2*np.pi*5/n; q0=2*np.pi/n
    phase=np.exp(1j*q0*pos)
    f=(phase+np.roll(phase,-1))/2
    h=g*d.T@d; hf=g*d.T@np.diag(f)@d
    # Rolling rows by -1 implements the +1 endpoint, as does f above.
    bra=np.exp(-1j*(p0+q0)*pos)/np.sqrt(n)
    ket=np.exp(1j*p0*pos)/np.sqrt(n)
    value=bra@(h@hf-hf@h)@ket
    expected=(energy(p0+q0)-energy(p0))*link(.5,p0,q0)
    assert abs(value-expected)<1e-13
    velocity_ratios=[energy(t)*2*g*np.sin(t)/t for t in (.4,.2,.1,.05)]
    assert .24<velocity_ratios[-1]/velocity_ratios[-2]<.26
    print(f"Native two-clock commutator: exact link error {abs(value-expected):.1g}; "
          f"infrared apparent cone gain {velocity_ratios[0]:.6f} -> "
          f"{velocity_ratios[-1]:.6f}")


def check_projected_clock_locality():
    # The single-z-index spin-two shear projects as a transverse 2D vector.
    # Restrict y to its first harmonic and keep a high-resolution grid in x.
    n=1024
    x=np.arange(n)*2*np.pi/n
    step=2*np.pi/n
    frequency=np.fft.fftfreq(n,1/n)
    def dx(f):
        return np.fft.ifft(1j*frequency*np.fft.fft(f)).real
    def smooth_bump(center,width):
        distance=np.angle(np.exp(1j*(x-center)))
        compact=np.zeros(n)
        inside=abs(distance)<width
        compact[inside]=np.exp(-1/(1-(distance[inside]/width)**2))
        return compact/(step*sum(compact))
    def projected_p_x(lapse):
        # p=(cos x cos y,sin x sin y), so div(lapse*p) has cos y coefficient
        # (lapse*cos x)' + lapse*sin x.
        div=dx(lapse*np.cos(x))+lapse*np.sin(x)
        potential=np.fft.ifft(-np.fft.fft(div)/(1+frequency**2)).real
        return lapse*np.cos(x)-dx(potential)
    limit=-1/(2*np.sinh(np.pi))
    values=[]
    for width in (.6,.31,.16):
        f=smooth_bump(0,width)
        g=smooth_bump(np.pi,width)
        assert not np.any((f!=0)&(g!=0))
        # Derivative of H_f in h points along f*cos y. Average y and integrate x.
        measured=step*np.dot(f,projected_p_x(g))/2-step*np.dot(g,projected_p_x(f))/2
        # Independent real-space integration by parts, after moving both
        # derivatives off the compact bumps; support stays away from the pole.
        i=np.flatnonzero(f); j=np.flatnonzero(g)
        u=x[i,None]; v=x[None,j]
        d=np.angle(np.exp(1j*(u-v)))
        green=-np.cosh(np.pi-abs(d))/(2*np.sinh(np.pi))
        deriv=np.sign(d)*np.sinh(np.pi-abs(d))/(2*np.sinh(np.pi))
        ker=-green*(np.cos(v)-np.cos(u))-deriv*(np.sin(v)+np.sin(u))
        direct=step**2*np.sum(f[i,None]*g[None,j]*ker)/2
        assert abs(direct-measured)<4e-10
        values.append(measured)
    assert abs(values[-1]-limit)<.001 and abs(values[-1]-limit)<.1*abs(values[0]-limit)
    print(f"Disjoint projected TT clocks: bracket {values[-1]:.8f}, analytic "
          f"narrow limit {limit:.8f}, undeformed local right-hand side 0")


if __name__ == '__main__':
    check_slater()
    check_coframe()
    check_volume_resolvent()
    check_smoothed_curvature()
    check_frame_ward()
    check_clifford_clock()
    check_gaussian_contact()
    check_five_replicas()
    check_spectral_curvature()
    check_native_quintet_contact()
    check_native_clock_bracket()
    check_projected_clock_locality()
