"""Obtain the six triangle intervals from impulse propagation of two spin flavors and a clock."""
from itertools import combinations

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.linalg import expm
from scipy.optimize import least_squares

from tensor_triangle_observers import observers, triangle_angles
from tensor_triangle_vacuum import calibration, turning_calibration, turning_cost, vacuum


PAULI = np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
LATTICE_WAVE = 2*np.pi/5


def impulse_hamiltonian(t,k,p,clock_power):
    """Exact one-excitation Hamiltonian of number-conserving directed spin hopping."""
    basis = expm(-.31j*np.sin(t)*PAULI[1])@expm(.24j*t*PAULI[2])
    spin = np.einsum('j,jab->ab',np.sin(k)*t**(-p),PAULI)
    h = 20*np.eye(4,dtype=complex)
    h[:2,:2] += basis@spin@basis.conj().T
    h[2:,2:] += np.diag([.4,.4+t**clock_power])
    return h


def impulse_slope(time,k,p,clock_power):
    # Forward and backward vacuum impulse amplitudes. A midpoint unitary
    # has O(dt^3) local error for the smooth time-dependent microscopic coefficients.
    step = 1e-5
    def overlap(dt):
        return expm(-1j*dt*impulse_hamiltonian(time+dt/2,k,p,clock_power))
    derivative = 1j*(overlap(step)-overlap(-step))/(2*step)
    return (derivative+derivative.conj().T)/2


def reconstruct(p,clock_power):
    times = np.linspace(.55,1.5,81)
    readings = []
    for t in times:
        baseline = impulse_slope(t,np.zeros(3),p,clock_power)
        lapse = (baseline[3,3]-baseline[2,2]).real
        velocity = np.array([(impulse_slope(t,LATTICE_WAVE*k,p,clock_power)[:2,:2]
                              -baseline[:2,:2])/np.sin(LATTICE_WAVE) for k in np.eye(3)])
        trace = np.trace(velocity,axis1=1,axis2=2)/2
        assert max(abs(trace)) < 1e-8
        traceless = velocity-trace[:,None,None]*np.eye(2)
        cone = np.einsum('iab,jba->ij',traceless,traceless).real/2
        metric = lapse**2*np.linalg.inv(cone)
        assert np.max(abs(metric-np.diag(np.diag(metric))))<2e-9
        readings.append(np.r_[lapse,np.sqrt(np.diag(metric))])
    spline = CubicSpline(times,np.log(readings),axis=0)
    def geometry(time):
        values = np.exp(spline(time.ravel()))
        rates = spline(time.ravel(),1)
        return values[:,:1],rates[:,:1],values[:,1:],rates[:,1:]
    return geometry


def run(p,clock_power):
    geometry = reconstruct(np.array(p),clock_power)
    origin = np.ones((1,1))
    lapse,_,scale,_ = geometry(origin)
    basis = np.diag(np.r_[1/lapse.ravel(),1/scale.ravel()])
    first,second = [],[]
    for a,b in combinations(basis[:,1:].T,2):
        for sign in (1,-1):
            first.append(sign*a)
            second.append(sign*(a/2+np.sqrt(3)*b/2))
    blank,_,slope = calibration(.5)
    target = sum(a*b for a,b in combinations(np.array(p)+clock_power,2))
    for h in (.15,.075,.0375):
        _,angles = triangle_angles(np.array(first),np.array(second),h,geometry)
        area = .75*np.sqrt(3)*h*h/4
        signed = np.array([vacuum(row,.5)-blank for row in angles]).reshape(3,2)
        estimate = signed.mean(axis=1).sum()/(slope*area)
        turns = (angles.sum(axis=1)-np.pi).reshape(3,2).sum(axis=0)
        cost = np.mean([turning_cost(turn) for turn in turns])/(turning_calibration()*area**2)
    assert abs(estimate-target) < .012 and abs(cost-target**2) < .08
    print(f"Hopping exponents {p}, clock exponent {clock_power}: "
          f"signed {estimate:.8f} vs {target:.6f}, squared {cost:.8f} vs {target**2:.6f}")


def select_accelerations():
    rate = np.array([-1/3,2/3,2/3])
    frames,_ = observers()
    first,second = [],[]
    for basis in frames[[0,1,3,5]]:
        for a,b in combinations(basis[:,1:].T,2):
            for sign in (1,-1):
                first.append(sign*a)
                second.append(sign*(a/2+np.sqrt(3)*b/2))
    first,second = np.array(first),np.array(second)
    # Free coefficients are curvatures of log hopping speed in coordinate
    # time. Construct each candidate geometry from the Pauli Gram readings.
    times = np.linspace(.48,1.52,33)
    def registers(d):
        time = times-1
        bonds = np.exp(-time[:,None]*rate-time[:,None]**2*d/2)
        colors = bonds[:,:,None,None]*PAULI[None]
        gram = np.einsum('tiab,tjba->tij',colors,colors).real/2
        metric = np.linalg.inv(gram)
        interpolation = CubicSpline(times,np.log(np.diagonal(metric,axis1=1,axis2=2))/2,axis=0)
        def geometry(t):
            return np.ones_like(t),np.zeros_like(t),np.exp(interpolation(t.ravel())),interpolation(t.ravel(),1)
        return geometry
    errors = []
    for h in (.12,.06,.03):
        norm = np.sqrt(turning_calibration())*.75*np.sqrt(3)*h*h/4
        def residual(d):
            angles = triangle_angles(first,second,h,registers(d))[1]
            excess = (angles.sum(axis=1)-np.pi).reshape(4,3,2).sum(axis=1).ravel()
            # Squaring each residual gives exactly the measured excess ground energy.
            return np.array([np.sign(x)*np.sqrt(turning_cost(x))/norm for x in excess])
        result = least_squares(residual,np.zeros(3),jac="3-point",diff_step=1e-4,
                               ftol=3e-8,xtol=2e-8,gtol=2e-7,max_nfev=20)
        assert result.success
        errors.append(np.max(abs(result.x+rate)))
        print(f"h={h:.3f}, minimum-energy acceleration {result.x}, max error {errors[-1]:.6g}",
              flush=True)
    assert max(np.array(errors[1:])/errors[:-1]) < .35


class MatrixCollar:
    """A trial spatial metric with the six independent accelerations as registers."""
    def __init__(self,metric,rate,acceleration):
        self.base = metric
        self.rate = rate
        self.second = acceleration

    def metric(self,t):
        u = (t-1)[:,None,None]
        return self.base+2*u*self.rate+u**2*self.second

    def inner_product(self,t,v,w):
        return np.einsum('ni,nij,nj->n',v[:,1:],self.metric(t),w[:,1:])-v[:,0]*w[:,0]

    def acceleration(self,t,v):
        derivative = 2*(self.rate+(t-1)[:,None,None]*self.second)
        change = np.einsum('nij,nj->ni',derivative,v[:,1:])
        coordinate = np.linalg.solve(self.metric(t),change[:,:,None])[:,:,0]
        return np.column_stack((-.5*np.sum(v[:,1:]*change,axis=1),-coordinate*v[:,:1]))


def six_component_minimum():
    # A rotated Kasner slice. The forward test uses arbitrary symmetric
    # trial matrices, including ones that do not commute with the initial rate.
    frames,_ = observers()
    first,second = [],[]
    for frame in frames:
        for a,b in combinations(frame[:,1:].T,2):
            for sign in (1,-1):
                first.append(sign*a)
                second.append(sign*(a/2+np.sqrt(3)*b/2))
    first,second = np.array(first),np.array(second)
    axis = np.array([2,-1,2])/3
    start = 2*np.eye(3)/3-np.outer(axis,axis)
    slots = np.triu_indices(3)
    def matrix(x):
        m = np.zeros((3,3))
        m[slots] = x
        m[(slots[1],slots[0])] = x
        return m
    errors = []
    for h in (.08,.04,.02):
        norm = 2*np.sqrt(turning_calibration())*.75*np.sqrt(3)*h*h/4
        def sensor(x):
            trial = MatrixCollar(np.eye(3),start,matrix(x))
            _,angles = triangle_angles(first,second,h,trial)
            # Compose both triangle orientations on each bond.
            turns = (angles.sum(axis=1)-np.pi).reshape(10,6).sum(axis=1)
            return np.array([np.sign(t)*np.sqrt(turning_cost(t))/norm for t in turns])
        x = np.zeros(6)
        # Reuse a measured Jacobian; four corrections suffice in this regular neighborhood.
        y = sensor(x)
        jacobian = np.column_stack([(sensor(.1*e)-y)/.1 for e in np.eye(6)])
        assert np.linalg.matrix_rank(jacobian)==6
        for _ in range(4):
            x -= np.linalg.lstsq(jacobian,sensor(x),rcond=None)[0]
        analytic = 2*start@start-np.trace(start)*start
        errors.append(np.max(abs(matrix(x)-analytic)))
        print(f"Six-component fit h={h:.3f}: {x}, max error {errors[-1]:.6g}",flush=True)
    assert max(np.array(errors[1:])/errors[:-1]) < .30


if __name__=="__main__":
    run((0.,0.,0.),0.)
    run((0.,0.,0.),1.)
    run((-1/3,2/3,2/3),0.)
    select_accelerations()
    six_component_minimum()
