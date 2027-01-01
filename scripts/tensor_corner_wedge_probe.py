"""Thermal calibration of a finite-width boost packet in a fermionic Rindler channel."""

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import expit

from tensor_corner_modular import area
from tensor_corner_regge import GAMMA


WIDTH = GAMMA/8
REFERENCE = .30


def bump(x):
    if abs(x)>WIDTH:
        return 0.
    return np.cos(.5*np.pi*x/WIDTH)**2/WIDTH


def odds(center):
    # The measured probabilities of an empty and an occupied CAR mode use
    # the same normalized test function. A common normalization cancels.
    def weighted(x,hole):
        k = center+x
        occupancy = expit(2*np.pi*k if hole else -2*np.pi*k)
        return bump(x)*2*np.cosh(np.pi*k)*occupancy
    particles = quad(lambda x:weighted(x,False),-WIDTH,WIDTH)[0]
    holes = quad(lambda x:weighted(x,True),-WIDTH,WIDTH)[0]
    return particles/holes


def calibrate(n):
    log_ratio = -area(n)
    return brentq(lambda c: np.log(odds(c)/odds(REFERENCE))-log_ratio,REFERENCE-.05,15.)


def annihilators(modes):
    size = 2**modes
    operators = []
    for i in range(modes):
        c = np.zeros((size,size))
        for col in range(size):
            if col & (1<<i):
                c[col^(1<<i),col] = (-1)**bin(col % (1<<i)).count('1')
        operators.append(c)
    return operators


def finite_car():
    # Three frequencies in each of two packets. Use the full Fock matrices,
    # thermal density matrix and modular midpoint independently of Wick's rule.
    n = 3
    centers = np.array([REFERENCE,calibrate(n)])
    offsets = WIDTH*np.array([-.8,0,.8])
    q = np.array([.2,.6,.2])
    k = (centers[:,None]+offsets).ravel()
    energies = np.arange(2**len(k))[:,None]>>np.arange(len(k)) & 1
    energy = energies@k
    prob = np.exp(-2*np.pi*energy)
    prob /= prob.sum()
    elementary = np.array(annihilators(len(k)))
    modes = []
    for j,center in enumerate(centers):
        f = np.sqrt(2*np.cosh(np.pi*(center+offsets))*q)
        modes.append(np.tensordot(f/np.linalg.norm(f),elementary[3*j:3*j+3],axes=1))
    move = modes[1].T @ modes[0]
    n0,n1 = [c.T@c for c in modes]
    eye = np.eye(len(energy))
    p10 = prob @ np.diag(n0@(eye-n1))
    p01 = prob @ np.diag((eye-n0)@n1)
    np.testing.assert_allclose(np.log(p10/p01),area(n),atol=2e-13)
    root = prob**.25
    midpoint = root[:,None]*move*root
    weight = midpoint**2
    weight /= weight.sum()
    gaps = energy[:,None]-energy
    for eta in (-2.7,.61,9.,21.):
        observed = np.sum(weight*np.exp(1j*eta*gaps))
        envelope = abs(q@np.exp(1j*eta*offsets))**2
        predicted = np.exp(1j*eta*area(n)/(2*np.pi))*envelope
        np.testing.assert_allclose(observed,predicted,atol=2e-13)
    print(f'  {len(energy)}-state CAR check, log occupation ratio {np.log(p10/p01):.9f}, '
          f'last midpoint return magnitude {abs(observed):.9f}')


def continuum():
    centers = np.array([calibrate(n) for n in range(50)])
    np.testing.assert_allclose(centers-centers[0],area(np.arange(50))/(2*np.pi),atol=3e-13)
    assert np.min(np.diff(centers))>2*WIDTH
    var = quad(lambda x:x*x*bump(x),-WIDTH,WIDTH)[0]
    coefficient = np.array([-.9,-.4,.3,.7])
    for side in (2,4,8,16):
        # Stable evaluation even when one return is extremely close to one.
        loss = np.array([quad(lambda x:2*np.sin(.5*x*v/side**2)**2*bump(x),-WIDTH,WIDTH)[0]
                         for v in coefficient])
        log_return = 2*side**4*sum(np.log1p(-loss))
        ratio = -log_return/(var*sum(coefficient**2))
        assert abs(ratio-1)<1e-5
    print(f'  50 independently calibrated spin labels; packet variance {var:.9g}; '
          f'product of finite-width returns on {len(coefficient)*side**4} hinges {np.exp(log_return):.9f}')


def profile_ambiguity():
    # Occupation is an arithmetic mean. Fixing it does not fix the first
    # spectral moment or the real-time signal of an uncalibrated instrument.
    k1,k2,kstar = .1,1.4,.6
    occupancy = lambda k: expit(-2*np.pi*k)
    mix = (occupancy(kstar)-occupancy(k2))/(occupancy(k1)-occupancy(k2))
    pop = mix*occupancy(k1)+(1-mix)*occupancy(k2)
    mid = np.array([mix,1-mix])/ (2*np.cosh(np.pi*np.array([k1,k2])))
    mid /= mid.sum()
    assert abs(pop-occupancy(kstar))<1e-15
    shift = mid @ [k1,k2]-kstar
    assert abs(shift)>.1
    print(f'  identical occupation {pop:.8f} admits asymmetric midpoint frequency offset {shift:+.7f}')


def strip_average():
    # An asymmetric transition measure, with no fixed midpoint frequency.
    # Make an even CAR transition into a target packet from a reference mode.
    k = np.array([.18,.34,1.27,2.43])
    prob_mode = np.array([.05,.2,.75])
    ops = annihilators(len(k))
    target = np.tensordot(np.sqrt(prob_mode),np.array(ops[1:]),axes=1)
    transition = target.T@ops[0]
    occupations = np.arange(2**len(k))[:,None]>>np.arange(len(k)) & 1
    energy = occupations@k
    p = np.exp(-2*np.pi*energy)
    p /= p.sum()
    x,y = np.nonzero(transition)
    nu = p[y]*abs(transition[x,y])**2
    gaps = energy[x]-energy[y]
    reverse_mass = np.sum(p[x]*abs(transition[x,y])**2)
    charge = np.log(sum(nu)/reverse_mass)/(2*np.pi)
    def tilted(s):
        weights = nu*np.exp(-2*np.pi*s*gaps)
        return weights/weights.sum()
    measured = quad(lambda s:tilted(s)@gaps,0,1)[0]
    np.testing.assert_allclose(measured,charge,atol=1e-14)
    assert abs(tilted(.5)@gaps-charge)>.25
    distribution = np.array([quad(lambda s:tilted(s)[i],0,1)[0] for i in range(len(x))])
    eta = 2.3
    errors = []
    for m in (1,8,64,512):
        echo = (distribution @ np.exp(1j*eta*gaps/m))**m
        error = abs(echo-np.exp(1j*eta*charge))
        bound = eta**2*np.ptp(gaps)**2/(8*m)
        assert error <= bound
        errors.append(error)
    print(f'  asymmetric even transition: strip charge {charge:.9f}, '
          f'midpoint bias {tilted(.5)@gaps-charge:+.7f}, subdivision errors {np.array(errors)}')


def ordinary_boost():
    # A translated, asymmetric raw packet. Only populations calibrate the
    # centres. No modular tilts or model area phases enter the measurement.
    x = WIDTH*np.array([-.99,-.18,.94])
    q = np.array([.16,.11,.73])
    beta = 2*np.pi
    boltzmann = np.exp(-beta*x)
    def log_odds(c):
        holes = 1/(1+np.exp(-beta*c)*boltzmann)
        return -beta*c+np.log((q@(boltzmann*holes))/(q@holes))
    r = log_odds(REFERENCE)
    reference_law = q*expit(-beta*(REFERENCE+x))
    reference_law /= reference_law.sum()
    offset = (np.log(q@boltzmann)-r)/beta-REFERENCE
    eta = 2.1
    phase = np.exp(1j*eta*x)
    common = np.exp(1j*eta*offset)*(q@phase)*(reference_law@phase).conjugate()
    errors = []
    for n in (1,4,8,12,20):
        s = area(n)
        c = brentq(lambda z:log_odds(z)-r+s,REFERENCE+s/beta-2*WIDTH,
                   REFERENCE+s/beta+2*WIDTH,xtol=1e-14)
        addition_law = q*expit(beta*(c+x))
        addition_law /= addition_law.sum()
        measured = np.exp(1j*eta*(c-REFERENCE-s/beta))*(addition_law@phase)*(reference_law@phase).conjugate()
        errors.append(abs(measured-common))
    print('  one ordinary boost, common-response errors at five spins:',np.array(errors))
    scaled = errors*np.exp(area(np.array([1,4,8,12,20])))
    first = q@boltzmann
    coefficient = (1j*eta/beta*(first-(q@(boltzmann**2))/first)
                   +first-(q@(boltzmann*phase))/(q@phase))
    asymptotic = abs(common*coefficient)*np.exp(r)/first
    np.testing.assert_allclose(scaled[-2:],asymptotic,rtol=.004)


def hidden_thermal_tail():
    # Each of two boost bands is a finite-width continuum packet. A tiny
    # low-frequency part can determine the reverse rate of an otherwise
    # high-frequency transition. All state probabilities stay calibrated.
    from scipy.special import logsumexp
    x,weight = np.polynomial.legendre.leggauss(32)
    offsets = WIDTH*x
    q = weight*np.cos(np.pi*x/2)**2
    q /= q.sum()
    beta = 2*np.pi
    reference_p = q@expit(-beta*(REFERENCE+offsets))
    ref_law = q*expit(-beta*(REFERENCE+offsets))/reference_p
    ref_mean = ref_law@(REFERENCE+offsets)
    ref_var = ref_law@((REFERENCE+offsets-ref_mean)**2)
    odds_ref = reference_p/(1-reference_p)
    scale = 2.25
    for n in (10,40,100):
        s = area(n)
        b = s/beta
        bands = REFERENCE+np.array([.5*b,scale*b])[:,None]+offsets
        population = expit(-beta*bands)@q
        p_goal = expit(np.log(odds_ref)-s)
        low = (p_goal-population[1])/(population[0]-population[1])
        assert 0<low<1
        law = np.array([low,1-low])[:,None]*q
        p = np.sum(law*expit(-beta*bands))
        np.testing.assert_allclose(np.log(p/(1-p)/odds_ref),-s,atol=8e-13)
        particles = law*expit(beta*bands)/(1-p)
        gaps = (bands[:,:,None]-REFERENCE-offsets).ravel()
        forward = (particles[:,:,None]*ref_law).ravel()
        mean = forward@gaps
        log_reverse = np.log(forward)-beta*gaps+s
        np.testing.assert_allclose(logsumexp(log_reverse),0.,atol=1e-13)
        divergence = forward@(np.log(forward)-log_reverse)
        np.testing.assert_allclose(divergence,beta*mean-s,atol=1e-13)
        var = forward@((gaps-mean)**2)
        print(f'  spin {n}/2, log odds gap {s:.5f}, raw boost/target {mean/b:.7f}, '
              f'forward/reverse relative entropy/area {divergence/s:.7f}, variance {var:.7g}')
    assert abs(mean/b-scale)<.001 and abs(divergence/s-(scale-1))<.001
    np.testing.assert_allclose(var,ref_var+q@(offsets**2),rtol=1e-9)


if __name__=='__main__':
    finite_car()
    continuum()
    profile_ambiguity()
    strip_average()
    ordinary_boost()
    hidden_thermal_tail()
