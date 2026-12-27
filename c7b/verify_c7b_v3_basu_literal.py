#!/usr/bin/env python3
"""Independent replay of PR 1598. Requires gmpy2 (MPFR).
Run with -B -I -O and the path to witness_c7b.json.
Use actual integer cells, dimensional rates and directed scalar bounds.
External inputs are the analytic theorems at gamma-measure 8ffad04.
No imports from either submitted verifier or from the prior certificate.
"""
import hashlib
import json
import sys
from math import isqrt, prod
from pathlib import Path
from fractions import Fraction
import gmpy2 as g
from gmpy2 import mpfr as R, sqrt, log, asin

PIN = '68174e84dd271f2cdca03c9403c407556c53c690975f6909ed74d371d7bced34'
H = 1_000_000
def check(p, what):
    if not p:
        raise ValueError(what)

def context(r):
    return g.context(precision=160, round=r, trap_invalid=True, trap_divzero=True,
                     trap_overflow=True, trap_underflow=True)

down, up = context(g.RoundDown), context(g.RoundUp)
g.set_context(down)
piL, piU = down.const_pi(), up.const_pi()
check(3 < piL < piU < 4 and 4*piU/3 < 6, 'period envelope')

def fixed(z, ceil=False):
    a,b = z.as_integer_ratio()
    v = (int(a)*10**15 + (int(b)-1 if ceil else 0)) // int(b)
    return ('-' if v < 0 else '') + '%d.%015d' % divmod(abs(v),10**15)

def show(key,lo,hi):
    check(lo <= hi, key)
    print(f'{key} [{fixed(lo)}, {fixed(hi,True)}]')

def prefix(ds):
    # Exact product for the logarithm, rational reciprocal squares.
    product = prod(ds)
    total = sum(Fraction(1,j) for j in ds)
    def evaluate(ctx):
        with ctx:
            return (log(R(product))/2, sum(sqrt(R(1)/j) for j in ds),
                    R(total.numerator)/R(total.denominator))
    # Both exact rational operands fit in the working significand.
    check(max(total.numerator.bit_length(), total.denominator.bit_length()) <= 160,
          'rational operands')
    return evaluate(down),evaluate(up)

def lattice(k):
    # Enumerate by squared radius, retaining signs and order of coordinates.
    ds = []
    j = 0
    while len(ds) < k:
        j += 1
        for a in range(-isqrt(j),isqrt(j)+1):
            b = isqrt(j-a*a)
            if a*a+b*b == j:
                for y in {-b,b}:
                    ds.append(a*a+y*y)
    short = [q for q in ds if q <= 64]
    before = len(ds)-ds.count(j)
    check((k,j,before,len(ds),len(short)) == (500,160,496,504,196),'shell')
    print(f'prefix {k-1} points; squared radius {j}; {before} below, {k-1-before}/{len(ds)-before} tied')
    p,P = prefix(ds[:k-1])
    for name,a,b in zip(('Lp','S1p','S2p'),p,P):
        show(name,a,b)
    # k+1 disjoint unit squares including the origin. For j>=k,
    # eta_j decreases, log(1-eta_j) >= -eta_j/(1-eta_k).
    # Right sums of log x dominate its integral over [k,n+1].
    # Right sums of x^(-1/2), x^(-1) are bounded by the integrals.
    # Drop the lower endpoints of the latter and use F(n+1)>=F(n)
    # for F(x)=x(log x-1). These signs require k>=1 and eta_k<1.
    check(2*(k+1)==1002 and k>1,'tail base')
    with down:
        eL = sqrt(piL/(2*k+2))
        fL = k*(log(k)-1)
        lL = (k-1)*log(piL)
    with up:
        eU = sqrt(piU/(2*k+2))
        fU = k*(log(k)-1)
        lU = (k-1)*log(piU)
        denU = 1-eL
    with down:
        denL = 1-eU
        check(0 < eL <= eU < 1 and denL>0,'packing')
        low = sqrt(2*piL)/denU, (fL-lU)/2-P[0], 2*sqrt(piL)/denU, piL/up.mul(denU,denU)
    with up:
        high = sqrt(2*piU)/denL, (fU-lL)/2-p[0], 2*sqrt(piU)/denL, piU/down.mul(denL,denL)
    show('eta',eL,eU)
    for name,a,b in zip(('CL','BL','C1','C2'),low,high):
        show(name,a,b)
    check(high[1]<0,'BL sign')
    return (P,high), prefix(short)

# Lean GammaNeighborSums:137-146 and GammaTailIntegral:17-20.
# The integral starts at mid = pi*(8+c)^2-1; u(mid)=8.
with down:
    cL = R(9)/10
    midL = piL*(8+cL)**2-1
with up:
    cU = R(9)/10
    midU = piU*(8+cU)**2-1
    sU = sqrt(2)/2
    l3,l4,l8,l64 = map(log,(3,4,8,64))
    lx,l87 = log(R(5)/4),log(R(8)/7)
    rs = R(103883)/100000
check(196<midL<=midU<500,'Lean cut')
def primitiveL(u,c):
    v = log(u)
    return u*u*(v/2-R(1)/4)+c*u*(v-1)

def basu_constants(pair):
    a,b = pair
    with down:
        baseL = a[0]+(midL-196)*log(8)
        p1 = 8+cL*log(8)
        p2 = log(8)-up.div(cU,8)
    with up:
        base1 = b[1]+(midU-196)/8
        base2 = b[2]+(midU-196)/64
        F8 = primitiveL(R(8),cU)
    return baseL,F8,base1,base2,p1,p2

def lean_tail(N,constants):
    baseL,F8,base1,base2,p1,p2 = constants
    with down:
        u = sqrt(R(N)/piU)-cU
        diff = primitiveL(u,cL)-F8
        check(u>8 and diff>0,'positive tail')
        L = baseL+2*piL*diff
    with up:
        U = sqrt(R(N)/piL)-cL
        S = base1+2*piU*(U+cU*log(U)-p1)
        T = base2+2*piU*(log(U)-down.div(cL,U)-p2)
    return L,S,T

def pin_tail(N,params):
    P,(CL,BL,C1,C2) = params
    n = N-1
    with up:
        deficit = CL*sqrt(N)+BL
        S = P[1]+C1*sqrt(N)
        T = P[2]+C2*log(N)
    with down:
        L = R(n)/2*(log(R(n)/piU)-1)-deficit
    return L,S,T

def test_gap(M,W,short,params):
    # Exact card of the actual square chart for the first cell.
    N = sum(2*((isqrt(W*W-4*y*y)+1)//2) for y in range(-(M//2),M//2+1))
    with down:
        F8_lower = primitiveL(R(8),cL)
    with up:
        U = sqrt(R(N)/piL)-cL
        upper = short[1][0]+(midU-196)*l8+2*piU*(primitiveL(U,cU)-F8_lower)
    lo,hi,_ = geometry(M,W)
    check(lo<=N<=hi,'exact first count')
    gap = down.sub(pin_tail(N,params)[0],upper)
    check(gap>0,'expected mismatch')
    print(f't=55 actual N={N}; Pin L lower minus Lean L >= {fixed(gap)}')

# Ablation: prior k=20 estimates (Tir v2 README lines 42-45),
# on the new schedule. Trivial bounds Lp>=0, S1p,S2p<=19.
def prior_tail_params():
    with down:
        den = 1-up.sqrt(up.div(piU,42))
        check(den>0,'prior eta')
    with up:
        return ((0,19,19),(sqrt(2*piU)/den,10*(log(20)-1),
                           2*sqrt(piU)/den,piU/down.mul(den,den)))

prior_params = prior_tail_params()

def geometry(M,W):
    # In period units. Chord form eliminates both sines.
    # The outer radius has strictly positive extra padding 1/1024.
    r,h = R(W)/2, R(M)/2
    with down:
        a = r-sU
        b = h-R(1)/2
        check(0<b<a and a+sU<=r,'inner clip')
        lo = int(g.ceil(2*(a*a*asin(b/a)+b*sqrt(a*a-b*b))))
    with up:
        z = r+sU+R(1)/1024
        check(z>r+sU and 0<h<z,'outer clip')
        v = asin(h/z)
        chord = h*sqrt(z*z-h*h)
        hi = int(g.floor(2*(z*z*v+chord)))
        moment = z**4*v+chord*(z*z+2*h*h)/3
        # GammaUniformArea:270, discard the positive N/6 tile term.
        B = moment/lo
    check(501<=M<=lo<=hi and hi.bit_length()<80,'count')
    return lo,hi,B

def rates(t,M,W,b,tau,sl,params,constants):
    # No t-interval or scale normalization until the final comparison.
    # N=card I, n=N-1. Radii and mean square B in units of omega.
    lo,hi,B = geometry(M,W)
    x = R(H*tau)
    rad = R(W)/2
    r = rad+1
    with down:
        outL = r*18/5
        dim = log(R(9)*M*x/5+2*(b+1))
        herm = log(2*lo*x*x)
        check(dim>1 and herm>2 and outL>r>rad>0,'size')
    with up:
        out = r*18/5
        A = R(9)*M/(5*(b+1))+1/x
        V = (4*A*b+3*b/x)/M+1/x
        Q = R(5)/4
        def height(u):
            return u*(l4+rs*(1+log(b)))+A*lx+R(b)/tau+b*log(3*(M+4))/x
        init = l4+A*lx+b*log(4*(M+4))/x
        cost = t*t*(height(V)+Q*height(1))+Q*init+(1+Q)*(t*t+1)*log((A*x+1)*(b+1))/(2*x)
        budget = cost+l3/x
        def sigma(w):
            return (2*A+b/x)*(l8+piU*(w+R(1)/2)**2/2)
        growth = sigma(out)+A*l3+b*log(1+12*out)/x
        common = sigma(r)+A*lx+(l87+log(b)+b*log(4*(M+4)))/x
        v = r/down.mul(outL,outL)
        check(v*rad<1,'gain denominator')
        penalty = v*v*B/(2*down.sub(1,v*rad))
        root = sqrt(r*r+B)
    with down:
        gain = lo*(log(outL/root)-penalty)
        check(gain>0,'gain sign')
        margin = (gain-budget-growth)/(t*t)
        check(piL*r*r>hi,'X monotonicity')
    # X(w) <= n/2 log(w^2+B) - L(n) + 1/2 + log(6(w+rad)).
    # n log(1+1/n)<=1. Evaluate at n=hi-1 because both L derivatives
    # are <= log(sqrt(hi/pi)) < log(r). Both reciprocal bounds increase.
    with up:
        def card(w):
            return R(hi-1)/2*log(w*w+B)+R(1)/2+log(6*(w+rad))
        front = max(card(r),card(out)-gain)+log(2*hi*x*x)/x
    def separation(tail):
        L,S,T = tail
        with up:
            interp = front-L+S/2+T/4
            rhs = (budget+max(interp+l64,V*l64)+common)*(tau+R(1)/H)
        return down.div(down.sub(sl,rhs),t**3)
    return (dim-1,herm-2,margin,separation(pin_tail(hi,params)),
            separation(lean_tail(hi,constants)),separation(pin_tail(hi,prior_params)))

def main(path):
    data = Path(path).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    check(digest==PIN,'SHA-256 mismatch')
    print('SHA-256',digest)
    w = json.loads(data)
    s = w['schedule']
    D,K,U,c,m,J = (w['conversion'][f] for f in ('D','K','U','c','m','J'))
    check(D==197646**2 and D+1<=2**40 and m>=10**9 and c==4 and 0<K<=U,'conversion inputs')
    gap = H*(U-K)-10*K-100
    strict = 208*D*m-625*J
    check(gap>=0 and strict>0 and J==U*D+c*K*m+1,'conversion')
    prior = w['prior_record_bound']
    check(J<381*10**18<prior==381151996067599438053,'baseline')
    print(f'D={D} 2^40-D-1={2**40-D-1} m-10^9={m-10**9} height_gap={gap} 208Dm-625J={strict}')
    print(f'J={J} Tir-J={prior-J}')
    params,short = lattice(s['lattice_k0'])
    constants = basu_constants(short)
    low,top = s['t_min'],isqrt(D)
    box = w['t_partition']
    check(box[0]==low==55 and box[-1]==top and all(a<b for a,b in zip(box,box[1:])),'partition')
    check((s['rank_tenths'],s['outer_tenths'])==(18,36),'rank and outer')
    den = s['param_den']
    sn,sd = s['slope_num'],s['slope_den']
    cap = top+s['slope_offset']
    check(cap==197649 and sd*K>=cap*sn,'cap')
    minima = {}
    prev = 0
    for t in range(low,top+1):
        left,right = prev+1,t*t
        check(0<left<=right<=D and all(max(low,isqrt(d-1)+1)==t for d in (left,right)),t)
        prev = right
        a,z,b,tau = (t*s[f+'_num'] for f in ('Mc','Wc','bs','T'))
        # Set the low bit of floor(a/den), i.e. 2*floor(a/(2*den))+1.
        M,W = (a//den | 1),(z//den | 1)
        check(den>0 and sd>0,'scales')
        raw_b,raw_tau = b,tau
        b,tau = b//den,tau//den
        sl = -((-sn*t**3)//sd)
        check(b*den<=raw_b<(b+1)*den and tau*den<=raw_tau<(tau+1)*den,t)
        check((M-1)*den<=a<(M+1)*den and (W-1)*den<=z<(W+1)*den,t)
        check(3<=M<=W<=200000000 and M<=b and W%2==M%2==1 and 0<tau and sl>0,t)
        # (1,0) and (-1,0) have energy 9 each. All energies >=9.
        check(1+M*M<=W*W and M-1>=500 and 9<=9*W*W,t)
        check((sl-1)*sd < sn*t**3 <= sl*sd and sl<=K*left and t**3<=cap*left,t)
        if t==low:
            test_gap(M,W,short,params)
        vals = (cap*left-t**3,K*left-sl,*rates(t,M,W,b,tau,sl,params,constants))
        for key,v in zip(('cap*d-t^3','Kd-ceil','smallDimension','smallHermite','contraction/t^2',
                          'separation Pin/t^3','separation Lean/t^3',
                          'separation Tir-tail/new-schedule/t^3'),vals,strict=True):
            check(v>0,(key,t,v))
            if key not in minima or minima[key][0]>v:
                minima[key] = (v,t)
    check(prev==D,'degree cover')
    print(f't={low}..{top} ({top-low+1} cells), d=1..{prev}, K*den-num*cap={K*sd-sn*cap}')
    for key,(v,t) in minima.items():
        print(f'{key} >= {v if type(v) is int else fixed(v)} (worst lower bound t={t})')
    print('PASS both numerical routes and ablation, conditional on Basu analytic theorems')

if __name__ == '__main__':
    main(sys.argv[1])
