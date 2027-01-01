#!/usr/bin/env python3
"""Moving augmented-chart boundary diagnostics and square-root density sources.

The matrix-free operator keeps all mean-zero gauge and nine constant
coordinates. Numerical horizons are diagnostics, not interval certificates
or physical excitations. The one-dimensional endpoint model is independent.
"""
import json
import math

import numpy as np
from scipy import integrate, linalg, optimize
from scipy.sparse.linalg import LinearOperator, eigsh
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_flat_quotient_geometry import constant_symbols, flat_angles, hard_project
from probe_yang_mills_swarm_nonflat_measure import model, augmented


class AugmentedOperator:
    def __init__(self, n, alpha):
        self.n = n; self.N = n**3
        self.data = constant_symbols(n, flat_angles(n, alpha))
        self.invroot = np.zeros((self.N, 3, 3), complex)
        for k in range(1, self.N):
            D = self.data['D'][k]; ev, U = linalg.eigh(D.conj().T@D)
            self.invroot[k] = (U/np.sqrt(ev))@U.conj().T
        self.O = self.data['O']
        self.dimension = 3*self.N+9

    def inverse_root(self, x):
        modes = np.fft.fftn(x.reshape(self.n, self.n, self.n, 3), axes=(0, 1, 2), norm='ortho').reshape(self.N, 3)
        transformed = np.einsum('nij,nj->ni', self.invroot, modes)
        result = np.fft.ifftn(transformed.reshape(self.n, self.n, self.n, 3), axes=(0, 1, 2), norm='ortho')
        assert np.max(abs(result.imag)) < 1e-10
        return result.real

    def maps(self, gauge):
        phi = self.inverse_root(gauge)
        D = np.empty((self.n, self.n, self.n, 3, 3)); H = D.copy()
        for mu in range(3):
            source = np.einsum('ab,...b->...a', self.O[mu], phi)
            target = np.roll(phi, -1, axis=mu)
            D[..., mu, :] = source-target; H[..., mu, :] = source+target
        return D, H

    def adjoint(self, edges, plus=False):
        result = np.zeros((self.n, self.n, self.n, 3))
        for mu in range(3):
            part = edges[..., mu, :]
            result += np.einsum('ab,...b->...a', self.O[mu].T, part)
            result += (1 if plus else -1)*np.roll(part, 1, axis=mu)
        return self.inverse_root(result)

    def operator(self, field):
        A = field.reshape(self.n, self.n, self.n, 3, 3)
        radii = np.linalg.norm(A, axis=-1)
        coefficients = np.full_like(radii, 1/3)
        keep = radii > 1e-4
        coefficients[keep] = (1-radii[keep]/np.tan(radii[keep]))/radii[keep]**2
        coefficients[~keep] += radii[~keep]**2/45+2*radii[~keep]**4/945
        def matvec(raw):
            gauge = raw[:3*self.N].reshape(self.n, self.n, self.n, 3)
            constant = raw[3*self.N:].reshape(3, 3)/math.sqrt(self.N)
            T, J = self.maps(gauge)
            V = T+constant
            bV = V+coefficients[..., None]*np.cross(A, np.cross(A, V))
            CJ = np.cross(A, J)
            g = self.adjoint(bV-CJ)+self.adjoint(np.cross(A, constant), plus=True)
            # The three constant gauge input coordinates are an artificial
            # identity block. They never supply a near-zero eigenvalue.
            g += np.mean(gauge, axis=(0, 1, 2))
            z = np.sum(bV-CJ, axis=(0, 1, 2))/math.sqrt(self.N)
            return np.concatenate((g.ravel(), z.ravel()))
        return LinearOperator((self.dimension, self.dimension), matvec=matvec, dtype=float)

    def spectrum(self, field, count=4, seed=None):
        op = self.operator(field)
        if seed is None:
            seed = np.random.default_rng(2026111649+self.n).normal(size=self.dimension)
        values, vectors = eigsh(op, k=count, which='SA', tol=2e-11, v0=seed)
        residual = max(float(np.linalg.norm(op@vectors[:,j]-values[j]*vectors[:,j])) for j in range(count))
        assert residual < 2e-8
        return values, vectors, residual


def operator_checks():
    rows=[];rng=np.random.default_rng(2026111650)
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2]):
            data=model(n,alpha); fast=AugmentedOperator(n,alpha)
            A=hard_project(data,rng.normal(size=(n**3,3,3)))
            A*=.3/np.max(np.linalg.norm(A,axis=-1))
            M=augmented(data,A)['M'];op=fast.operator(A)
            coordinates=rng.normal(size=M.shape[0])
            gauge=data['W']@coordinates[:-9]
            x=np.concatenate((gauge,coordinates[-9:]))
            result=op@x
            reduced=np.concatenate((data['W'].T@result[:-9],result[-9:]))
            error=float(np.max(abs(reduced-M@coordinates)))
            test=rng.normal(size=len(x));symmetry=abs(float(test@(op@x)-x@(op@test)))
            assert error<3e-11 and symmetry<3e-11
            rows.append(dict(side=n,holonomy=alpha,dense_operator_error=error,symmetry_error=symmetry))
    return rows


def search_horizon(n=8, noise_strength=.4):
    rng=np.random.default_rng(2026111651+n)
    data=constant_symbols(n,np.zeros((3,3)))
    points=np.indices((n,n,n)); field=np.zeros((n,n,n,3,3))
    field[...,0,2]=np.cos(2*math.pi*points[1]/n)
    # Break both color and translation symmetries so a real eigenvalue
    # need not stay paired. This is a diagnostic, not a genericity proof.
    noise=hard_project(data,rng.normal(size=(n**3,3,3))).reshape(field.shape)
    noise/=np.max(np.linalg.norm(noise,axis=-1))
    field+=noise_strength*noise
    field=hard_project(data,field).reshape(n**3,3,3)
    field/=np.max(np.linalg.norm(field,axis=-1))
    op=AugmentedOperator(n,[0.,0.,0.])
    evaluations=[]
    for t in (.25,.5,.75,.95):
        values,_,residual=op.spectrum(t*field)
        evaluations.append(dict(amplitude=t,eigenvalues=values.tolist(),residual=residual))
    crossing=next((row for row in evaluations if row['eigenvalues'][0]<0),None)
    if crossing is None:
        return dict(side=n,noise_strength=noise_strength,found=False,evaluations=evaluations)
    def lowest(t):
        return op.spectrum(t*field,count=1)[0][0]
    root=optimize.brentq(lowest,0.,crossing['amplitude'],xtol=2e-10)
    values,vectors,residual=op.spectrum(root*field)
    eigenvector=vectors[:,0]
    step=2e-5
    radial=float(eigenvector@((op.operator((root+step)*field)@eigenvector-
                              op.operator((root-step)*field)@eigenvector)/(2*step)))
    speeds=[];physical_speeds=[]
    for mu in range(3):
        direction=np.eye(3)[mu]
        plus=AugmentedOperator(n,step*direction);minus=AugmentedOperator(n,-step*direction)
        Ap=hard_project(plus.data,root*field);Am=hard_project(minus.data,root*field)
        derivative=(plus.operator(Ap)@eigenvector-minus.operator(Am)@eigenvector)/(2*step)
        speeds.append(float(eigenvector@derivative))
        # At the center Cartan paths are rooted-horizontal. Their actual
        # normal transport adds -P_H C(T)A to the Kato field derivative.
        T=flat_angles(n,direction)
        rotation=np.cross(T[None],root*field)
        physical_plus=hard_project(plus.data,root*field-step*rotation)
        physical_minus=hard_project(minus.data,root*field+step*rotation)
        physical_derivative=(plus.operator(physical_plus)@eigenvector-
                             minus.operator(physical_minus)@eigenvector)/(2*step)
        physical_speeds.append(float(eigenvector@physical_derivative))
    return dict(side=n,noise_strength=noise_strength,found=True,evaluations=evaluations,boundary_amplitude=root,
        lowest_eigenvalues=values.tolist(),eigen_residual=residual,
        radial_eigenvalue_derivative=radial,Cartan_eigenvalue_derivatives=speeds,
        actual_normal_transport_Cartan_derivatives=physical_speeds,
        regular_simple_boundary_numerically_observed=values[1]>1e-6 and abs(radial)>1e-4,
        holonomy_motion_numerically_observed=max(abs(s) for s in physical_speeds)>1e-6,
        interval_certificate=False)


def endpoint_model():
    """Exact rho_t(x)=2(t-x)_+/t^2, 0<x<t, extended by zero."""
    # At t=1 the interior log derivative is -2+1/(1-x).
    # Its centered density score is already mean zero. The Fisher integral
    # cut epsilon from the boundary is -2log epsilon-4+8epsilon-4epsilon^2.
    rows=[]
    for epsilon in (1e-2,1e-4,1e-6):
        fisher,err=integrate.quad(lambda x:2*(1-x)*(-2+1/(1-x))**2,0,1-epsilon,
                                 epsabs=2e-9,epsrel=2e-9)
        exact=-2*math.log(epsilon)-4+8*epsilon-4*epsilon**2
        assert abs(fisher-exact)<2e-7
        rows.append(dict(cutoff=epsilon,Fisher_integral=fisher,exact=exact,quadrature_error=err))
    # For L=-(rho f')'/rho, solve Lu=score: rho*u'=-int_0^x rho*score.
    # At t=1, u'=x and inverse-generator energy int rho*x^2=1/6.
    energy,error=integrate.quad(lambda x:2*(1-x)*x*x,0,1)
    assert abs(energy-1/6)<1e-14
    return dict(cutoff_cases=rows,score_resolvent_energy=energy,
                square_root_derivative_resolvent_energy=energy/4,
                Hilbert_space_parameter_derivative_exists=False,
                weak_inverse_generator_energy_finite=True)


def main():
    with threadpool_limits(limits=1):
        operators=operator_checks();horizon=search_horizon();endpoint=endpoint_model()
    out=dict(status='PASS',matrix_free_operator_checks=operators,
        augmented_chart_horizon=horizon,endpoint_model=endpoint,
        actual_chart_regular_boundary_analytically_certified=False,
        physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-moving-chart-source-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),horizon=horizon)))


if __name__=='__main__':
    main()
