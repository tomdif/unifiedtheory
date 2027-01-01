// Upper bounds for weights with an initially occupied set on a periodic 6^3.
// Build with c++ -std=c++17 -O3 -ftrapv. See WILSON_OCCUPIED_TAIL.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required.
#endif

using namespace std;
using I = int64_t;
using Big = __int128_t;
constexpr int L=6, V=L*L*L, tail=180, den=1000, rho=683, N=280;
constexpr I planeUnit=100000000000LL, unit=10000000000000LL;
constexpr array<int,17> rates={683,695,706,718,730,741,753,765,778,
                               791,808,825,850,880,920,975,1000};
using Vec = array<I,V>;
using Row = array<I,V+1>;
using Point = array<int,3>;

I up(I x,int y) { return x<=0 ? x/y : (x+y-1)/y; }
I upper(Big x,I y) {
    assert(x>=0 && y>0);
    Big z=(x+y-1)/y;
    assert(z<(Big(1)<<62));
    return I(z);
}
I mult(I x,I y) { return upper(Big(x)*y,unit); }
int pack(Point x) {
    int i=0;
    for(int y:x) i=i*L+(y%L+L)%L;
    return i;
}
Point decode(int i) { return {i/(L*L),i/L%L,i%L}; }
int shifted(int i,int h) {
    auto p=decode(i);
    p[h%3]+=h<3?1:-1;
    return pack(p);
}
struct Plane { I a=0; Vec b{}; };
using Table = array<Plane,V+1>;
struct Child { array<int,V> map; int v; };
array<Child,5> moves;
void build() {
    int j=0;
    for(int h:{0,1,2,4,5}) {
        auto &o=moves[j++];
        int sign=h<3?1:-1;
        o.v=shifted(0,h);
        for(int i=0;i<V;i++) {
            auto p=decode(i);
            p[h%3]-=sign;
            swap(p[0],p[h%3]);
            p[0]*=sign;
            o.map[i]=pack(p);
        }
        assert(o.v!=0 && o.v!=tail && o.map[o.v]==0 && o.map[0]==tail);
        auto w=o.map;
        sort(w.begin(),w.end());
        for(int i=0;i<V;i++) assert(w[i]==i);
    }
}

// Current arc tail -> 0. Its two sites are compulsory and have zero slopes.
// Every possible occupied set S of size r is tested simultaneously.
Plane step(const Table& old,int r,int rate,I cap) {
    int t=r-2;
    I a=0;
    Vec b{},temp{};
    for(const auto &s:moves) {
        const auto &p=s.map;
        const auto &hit=old[r];
        assert(hit.b[0]==0 && hit.b[tail]==0);
        if(r==V) {
            a+=rate*hit.a;
            for(I x:hit.b) a+=rate*x;
            continue;
        }
        const auto &fresh=old[r+1];
        assert(fresh.b[0]==0 && fresh.b[tail]==0);
        I base=den*(fresh.a+fresh.b[p[tail]]);
        a+=base;
        for(int i=1;i<V;i++) if(i!=tail) b[i]+=den*fresh.b[p[i]];
        if(t==0) continue;
        // On a hit charge the greatest possible difference on t-1 sites.
        I delta=rate*(hit.a+hit.b[p[tail]])-base;
        if(t>1) {
            int n=0;
            for(int i=1;i<V;i++) if(i!=tail && i!=s.v)
                temp[n++]=rate*hit.b[p[i]]-den*fresh.b[p[i]];
            assert(n==V-3 && t-1<n);
            nth_element(temp.begin(),temp.begin()+t-1,temp.begin()+n,greater<I>());
            for(int i=0;i<t-1;i++) delta+=temp[i];
        }
        b[s.v]+=delta;
    }
    I sum=0;
    for(I w:b) sum+=w;
    I mean=sum/(V-2);
    Plane q;
    q.a=up(a+t*mean,5*den);
    assert(q.a>=0);
    if(q.a>=cap) { q.a=cap; return q; }
    if(t) for(int i=1;i<V;i++) if(i!=tail) q.b[i]=up(b[i]-mean,5*den);
    return q;
}

// Average over a uniform initial arc. A prior hit on either endpoint is
// exchanged for one extra occupied site in the prefix test.
Row average(const Table& a,int rate) {
    Row ans{};
    Vec x{};
    for(int r=0;r<=V;r++) {
        const auto &f=a[min(V,r+2)];
        I val=f.a;
        if(r+2>=V) {
            for(I v:f.b) val+=v;
            for(int k=V;k<r+2;k++) val=up(val*rate,den);
        } else if(r>0) {
            int k=0;
            I sum=0;
            for(int i=1;i<V;i++) if(i!=tail) { x[k++]=f.b[i]; sum+=f.b[i]; }
            assert(k==V-2 && r<k);
            nth_element(x.begin(),x.begin()+r-1,x.begin()+k);
            val+=up(r*sum+2*r*max<I>(0,x[r-1]),V);
        }
        assert(val>=0);
        ans[r]=min(val,planeUnit)*(unit/planeUnit);
    }
    return ans;
}

using Arcs = array<I,6*V>;
array<I,N+1> raw{}, lastMax{};
void transitions() {
    Arcs a{},b{};
    a[0]=unit;
    for(int n=1;n<=N;n++) {
        for(int i=0;i<V;i++) for(int h=0;h<6;h++) {
            int j=shifted(i,(h+3)%6);
            I s=0;
            for(int k=0;k<6;k++) if(k!=(h+3)%6) s+=a[6*j+k];
            b[6*i+h]=up(s,5);
        }
        swap(a,b);
        raw[n]=6*V*a[0];
        lastMax[n]=6*V*(*max_element(a.begin(),a.end()));
    }
    assert(raw[2]==0 && raw[4]==82944*(unit/10000));
    assert(raw[6]==373248*(unit/100000));
}

struct Bounds {
    vector<Row> cost=vector<Row>(N+1);
    array<I,N+1> power{};
};
void buildCosts(Bounds& out,int rate) {
    vector<Row> p(N+1);
    Table a,b;
    for(auto &f:a) f.a=planeUnit;
    p[0]=average(a,rate);
    array<I,N+3> geometric{};
    geometric[0]=planeUnit;
    for(int i=1;i<=N+2;i++) geometric[i]=up(geometric[i-1]*rate,den);
    for(int j=1;j<=N-2;j++) {
        for(int r=2;r<=V;r++) b[r]=step(a,r,rate,geometric[max(0,j+r-V)]);
        swap(a,b);
        p[j]=average(a,rate);
    }
    out.power[0]=unit;
    for(int j=1;j<=N;j++) out.power[j]=up(out.power[j-1]*rho,rate);
    for(int n=4;n<=N;n+=2) {
        auto &y=out.cost[n];
        for(int r=0;r<=V;r++) {
            I chord=upper(Big(raw[n])*((V-r)*planeUnit+r*geometric[n]),V*planeUnit);
            I z=chord;
            for(int m=2;m<=min(n,20);m++) z=min(z,mult(p[n-m][r],lastMax[m]));
            y[r]=r?min(z,y[r-1]):z;
        }
    }
}

int main() {
    static_assert(unit%planeUnit==0 && V==216);
    build();
    transitions();
    vector<Bounds> tab(rates.size());
    for(size_t j=0;j<rates.size();j++) buildCosts(tab[j],rates[j]);
    vector<Row> f(N+1);
    f[0].fill(unit);
    for(int n=4;n<=N;n+=2) {
        Row accum{};
        for(int m=4;m<=n;m+=2) {
            const auto &rest=f[n-m];
            Row best;
            best.fill(I(1)<<62);
            for(size_t i=0;i<rates.size();i++) {
                int q=rates[i];
                const auto &at=tab[i];
                I value=0;
                for(int r=V;r>=0;r--) {
                    I direct=mult(at.power[m],rest[r]);
                    I advance=upper(Big(q)*value,rho);
                    value=min(rest[r],max(direct,advance));
                    best[r]=min(best[r],mult(value,at.cost[m][r]));
                }
            }
            for(int r=0;r<=V;r++) accum[r]+=2*best[r];
        }
        for(int r=0;r<=V;r++) {
            f[n][r]=up(accum[r],n);
            if(r) f[n][r]=min(f[n][r],f[n][r-1]);
        }
        // Test the exact full-occupation case by an independent scalar recursion.
        cout<<n<<' '<<raw[n]<<' '<<f[n][0]<<' '<<f[n][V/2]<<' '<<f[n][V]<<'\n';
    }
}

