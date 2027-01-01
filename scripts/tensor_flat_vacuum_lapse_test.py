"""Check moving matter, the flat lapse Hessian, and its singular positive limit."""
import numpy as np
import sympy as sp


def matter_charge():
    n=25
    ident=np.eye(n)
    d=(np.roll(ident,-1,axis=0)-np.roll(ident,1,axis=0))/2
    theta=2*np.pi*np.arange(n)/n
    q=3*2*np.pi/n
    x=np.arange(n)
    a=np.cos(q*x)[:,None]*d
    b=np.sin(q*x)[:,None]*d
    basis=np.exp(1j*np.outer(x,theta))/np.sqrt(n)
    tau=.5*np.sin(theta)*(np.sin(theta+q)-np.sin(theta-q))
    comm=basis.conj().T@(a@b-b@a)@basis
    np.testing.assert_allclose(comm,1j*np.diag(tau),atol=8e-15)
    print(f"25-site scalar momentum commutator on the second mode: {tau[2]:.7f}")
    assert tau[2]>.1


def rigid_patch():
    n=19
    y,x=np.mgrid[:n,:n]-n//2
    interior=np.maximum(abs(x),abs(y))<7
    def dx(v):
        return (np.roll(v,-1,axis=1)-np.roll(v,1,axis=1))/2
    def dy(v):
        return (np.roll(v,-1,axis=0)-np.roll(v,1,axis=0))/2
    f=interior.astype(float)
    hx=-y*f
    hy=x*f
    idx=n//2
    assert max(abs(g[idx,idx]) for g in (dx(f),dy(f),dx(hx),dy(hy),dx(hy)+dy(hx)))==0
    def derivative(h1,h2,v):
        return h1*dx(v)+h2*dy(v)
    signals=np.eye(n*n).reshape(n*n,n,n)
    actual=[]
    predicted=[]
    for v in signals:
        comm=derivative(f,0,derivative(hx,hy,v))-derivative(hx,hy,derivative(f,0,v))
        target=dx(x*dy(v))-x*dx(dy(v))
        actual.append(comm[idx,idx])
        predicted.append(target[idx,idx])
    np.testing.assert_array_equal(actual,predicted)
    assert np.linalg.norm(actual)==.5
    print("Rigid translation/rotation, interior action norm 0.5, zero symmetric gradients")


def lapse_test():
    k,w=sp.symbols("k w",positive=True)
    kinetic=sp.Matrix([[1+w*k*k,-sp.sqrt(2)],[-sp.sqrt(2),0]])
    assert sp.simplify(kinetic.det())==-2
    momentum=sp.Matrix([0,1])
    assert (momentum.T*kinetic*momentum)[0]==0 and kinetic*momentum!=sp.zeros(2,1)
    ep=sp.symbols("epsilon",positive=True)
    stiff=sp.Matrix([[ep,1],[1,1/ep]])
    assert stiff.det()==0 and stiff.trace().is_positive
    v=sp.Matrix([1,0])
    dual=sp.Matrix([0,1])
    assert stiff*v==sp.Matrix([ep,1])
    assert (v.T*stiff*dual)[0]**2==(v.T*stiff*v)[0]*(dual.T*stiff*dual)[0]
    print("Nonzero-k DeWitt block determinant -2 at every finite penalty.")
    print("Positive regulator saturates the stiffness lower bound 1/epsilon.")


if __name__=="__main__":
    matter_charge()
    rigid_patch()
    lapse_test()
