"""High-precision holdout of the order-u³ insertion response at a true 4D saddle."""

from itertools import combinations

import mpmath as mp


def distance_squared(i, j, shift):
    if i == j:
        return 0
    if i < 3 and j < 3:
        return 3
    if i >= 3 and j >= 3:
        return 6
    return 3+shift


def hinge_angle(hinge, opposite, radii, shift):
    """Direct Euclidean opening between rays perpendicular to the hinge."""
    i, j = hinge
    k, l = opposite

    def gram(a, b):
        return (radii[a]+radii[b]-distance_squared(a,b,shift))/2

    aa, bb, ab = gram(i,i), gram(j,j), gram(i,j)
    det = aa*bb-ab*ab

    def perpendicular(s, t):
        first, second = gram(s,i), gram(s,j)
        projected = (first*bb-second*ab)*gram(i,t) + (second*aa-first*ab)*gram(j,t)
        return gram(s,t)-projected/det

    return mp.acos(perpendicular(k,l)/mp.sqrt(perpendicular(k,k)*perpendicular(l,l)))


def area(i, j, radii, shift):
    a, b, d = radii[i], radii[j], distance_squared(i,j,shift)
    return mp.sqrt(4*a*b-(a+b-d)**2)/4


def symmetric_saddle(shift):
    def gradient(a, b):
        r = (a,a,a,b,b,b)
        deficit_a = 2*mp.pi-3*hinge_angle((0,1),(3,4),r,shift)
        deficit_b = 2*mp.pi-3*hinge_angle((3,4),(0,1),r,shift)
        mixed = 2*mp.pi-4*hinge_angle((0,3),(1,4),r,shift)
        mixed_area = area(0,3,r,shift)
        d = 3+shift
        ga = 9*deficit_a/(8*area(0,1,r,shift)) + 9*mixed*(b+d-a)/(16*mixed_area)
        gb = 18*deficit_b/(8*area(3,4,r,shift)) + 9*mixed*(a+d-b)/(16*mixed_area)
        return ga, gb

    a, b = mp.findroot(gradient, (1,2), tol=mp.mpf("1e-65"))
    assert max(abs(x) for x in gradient(a,b)) < mp.mpf("1e-62")
    return [a,a,a,b,b,b]


def radial_directional_gradient(radii, tangent, shift):
    hinges = list(combinations(range(6), 2))
    deficits = {pair: 2*mp.pi for pair in hinges}
    for aa in combinations(range(3), 2):
        for bb in combinations(range(3,6), 2):
            vertices = aa+bb
            for pair in combinations(vertices, 2):
                opposite = tuple(i for i in vertices if i not in pair)
                deficits[pair] -= hinge_angle(pair, opposite, radii, shift)
    value = 0
    for i, j in hinges:
        a, b, d = radii[i], radii[j], distance_squared(i,j,shift)
        da = (b+d-a)*tangent[i] + (a+d-b)*tangent[j]
        value += deficits[i,j] * da/(16*area(i,j,radii,shift))
    return value


def insertion_hessians(shift):
    radii = symmetric_saddle(shift)
    step = mp.mpf("1e-32")
    curvatures = []
    for plane, speed_squared in ((0,1),(1,2)):
        tangent = [0]*6
        tangent[3*plane:3*plane+3] = [-2*speed_squared, speed_squared, speed_squared]
        complex_radii = [r+1j*step*v for r,v in zip(radii,tangent)]
        curvature = mp.im(radial_directional_gradient(complex_radii,tangent,shift))/step
        curvatures.append(curvature/speed_squared)
    return curvatures


def jets(step):
    plus, minus = insertion_hessians(step), insertion_hessians(-step)
    quadratic = [(v+w)/(2*step**2) for v,w in zip(plus,minus)]
    cubic = [(v-w)/(2*step**3) for v,w in zip(plus,minus)]
    return quadratic, cubic


if __name__ == "__main__":
    with mp.workdps(85):
        previous = None
        for width in ("1e-5","1e-8","1e-11"):
            quadratic, cubic = jets(mp.mpf(width))
            print("u radius",width, "quadratic",*[mp.nstr(n,16) for n in quadratic],
                  "cubic",*[mp.nstr(n,24) for n in cubic])
            npred = [-mp.mpf(81)/98, -mp.mpf(162)/49]
            assert max(abs(x-y) for x,y in zip(quadratic,npred)) < 2e-8
            if previous and width == "1e-11":
                assert max(abs(x-y) for x,y in zip(cubic,previous)) < mp.mpf("1e-13")
            previous = cubic
        exact = [mp.mpf(891)/4802, mp.mpf(10854)/2401]
        assert max(abs(x-y) for x,y in zip(cubic,exact)) < mp.mpf("1e-20")
        print("Matched the independent formal-series coefficients 891/4802 and 10854/2401.")
