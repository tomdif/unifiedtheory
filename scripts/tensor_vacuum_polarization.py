"""Project two commuting quantum labels to one canonical pair in a magnetic vacuum."""
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp


def quadratures(n,eps):
    low=sp.diags(np.sqrt(np.arange(1,n)),1,shape=(n,n),format='csr')
    return (low+low.T)*np.sqrt(eps/2),(low-low.T)*(-1j*np.sqrt(eps/2))


def main():
    n,eps=14,.21
    one=sp.eye(n,format='csr')
    identity=sp.eye(n*n,format='csr')
    a,b=quadratures(n,eps)
    gcq,gcp=sp.kron(one,a),sp.kron(one,b)
    iq,ip=sp.kron(a,one),-sp.kron(b,one)
    q,p=gcq+ip,gcp-iq
    # q,p commute on the interior of the double occupation chart.
    inds=np.arange(6)
    def small(m): return m.tocsr()[inds,:][:,inds].toarray()
    np.testing.assert_allclose(small(q@p-p@q),0,atol=2e-15)
    qg=q.tocsr()[:n,:n]
    pg=p.tocsr()[:n,:n]
    np.testing.assert_allclose((qg@pg-pg@qg).toarray()[:6,:6],1j*eps*np.eye(6),atol=2e-15)

    # A nonlinear scalar energy and two independent signed transport readings.
    sym=lambda x:(x+x.conj().T)/2
    h=sym(.2*q@q+.3*p@p+.17*q@p@p+.025*q@q@p@p)
    vq=sym(.6*p+.34*q@p+.08*q@q@p)
    vp=sym(-.4*q-.17*p@p-.05*q@p@p)
    correction=eps*(-.4*identity-.05*p@p-.6*identity-.34*q-.08*q@q)/2
    ext=h+sym(iq@vq)+sym(ip@vp)
    difference=la.norm(small(ext-h-correction))
    assert difference<3e-15
    # With a finite number cutoff the guiding-centre top levels are
    # boundary states; the gap test compares the entire *finite* band.
    pin=np.repeat(np.arange(n),n)
    projected=ext.tocsr()[:n,:n].toarray()
    times=np.linspace(.02,.55,11)
    targets=[]
    for t in times:
        target=np.zeros((n*n,len(inds)),dtype=complex)
        target[:n]=la.expm(-1j*t*projected)[:,inds]
        targets.append(target)
    errors=[]
    for strength in (12,48,192):
        vals,vec=la.eigh(ext.toarray()+np.diag(strength*pin))
        runs=[vec@(np.exp(-1j*t*vals[:,None])*vec.conj().T[:,inds]) for t in times]
        errors.append(max(la.norm(w-target,2) for w,target in zip(runs,targets)))
    print(f'canonical commutator and nonlinear projection verified; residual {difference:.3g}, '
          f'closed-system projection errors {errors}')
    assert errors[-1]<errors[0]/9


if __name__=='__main__':
    main()
