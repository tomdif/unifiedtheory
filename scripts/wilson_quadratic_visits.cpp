// Integer quadratic majorants for two marked arcs. See WILSON_QUADRATIC_VISITS.md.
// Each output row is in units of 10^-15. Compile with assertions and signed
// integer overflow checks. No coefficient is ever rounded down on storage.
#include "wilson_visit_graph.hpp"
#include <climits>
#include <functional>

#ifdef NDEBUG
#error "Keep assertions enabled in the count verifier"
#endif

struct Work {
    Int a=0;
    Values x{};
    array<Values,V> q{};
};

// A symmetric matrix with zero diagonal. Store the triangle, using a
// grid determined by its largest entry. Only q needs to be compressed.
struct Bound {
    Int a=0,unit=1;
    Values x{};
    array<int32_t,V*(V-1)/2> triangle{};
    static int pos(int i,int j) {
        if (i<j) swap(i,j);
        return i*(i-1)/2+j;
    }
    Int q(int i,int j) const {
        return i==j ? 0 : unit*triangle[pos(i,j)];
    }
    void constant(Int c) {
        a=c; x.fill(0); triangle.fill(0); unit=1;
    }
    void store(const Work& w, int m) {
        a=w.a; x=w.x;
        if (m<2) {
            triangle.fill(0); unit=1; return;
        }
        Int peak=0;
        for(int i=0;i<V;i++) for(int j=0;j<i;j++) {
            Int v=w.q[i][j];
            assert(v==w.q[j][i]);
            peak=max(peak,max(v,-v));
        }
        unit=max<Int>(1,up(peak,INT32_MAX));
        assert(unit<=INT_MAX);
        for(int i=0;i<V;i++) for(int j=0;j<i;j++) {
            Int v=up(w.q[i][j],int(unit));
            assert(-INT32_MAX<=v && v<=INT32_MAX);
            triangle[pos(i,j)]=int32_t(v);
        }
    }
};
using Row=vector<Bound>;
using Book=vector<Row>;
int serial[size_arcs],pop[2];
int parity(const Node& g) {
    auto x=unpack(g.arc/6,tor);
    return (x[0]+x[1]+x[2])%2;
}

// r counts all seen sites, m the ones outside g.must. The transformed
// child contains the new vertex in its mandatory set, with zero row.
void assemble(const Book& z,const Node& g,Work& out,int r) {
    int m=r-int(g.must.size()),G=int(g.free.size());
    Int a=0;
    Work u{};
    for(auto s:g.steps) {
        int d=serial[s.to],v=s.vertex;
        const auto& p=maps[s.transform];
        bool fixed=g.fixed[v];
        const auto& hit=z[r][d];
        const auto& fresh=z[fixed?r:r+1][d];
        int base=fixed?num:den;
        auto constant=[&](const Bound& b) {
            Int w=b.a;
            for(int i:g.must) {
                w+=b.x[p[i]];
                for(int j:g.must) if(i<j) w+=b.q(p[i],p[j]);
            }
            return w;
        };
        Int b=base*constant(fresh);
        a+=b;
        if(!m) continue;
        auto linear=[&](const Bound& f,int i) {
            Int t=f.x[p[i]];
            for(int j:g.must) t+=f.q(p[i],p[j]);
            return t;
        };
        for(int i:g.free) u.x[i]+=base*linear(fresh,i);
        if(!fixed) u.x[v]+=num*constant(hit)-b;
        if(m==1) continue;
        if(fixed) {
            for(int i:g.free) for(int j:g.free) u.q[i][j]+=base*fresh.q(p[i],p[j]);
            continue;
        }
        Values x{};
        for(int i:g.free) if(i!=v) {
            int l=0;
            Int adj=0;
            for(int j:g.free) {
                if(i==j||j==v) continue;
                Int q=base*fresh.q(p[i],p[j]);
                u.q[i][j]+=q;
                if(m>2) x[l++]=num*hit.q(p[i],p[j])-q;
            }
            // With i,v present exactly m-2 other optional sites remain.
            // Upper-bound each row sum by its largest m-2 entries.
            if(m>2) {
                assert(m-2<l);
                nth_element(x.begin(),x.begin()+m-2,x.begin()+l,greater<Int>());
                for(int j=0;j<m-2;j++) adj+=x[j];
            }
            Int corr=num*linear(hit,i)-den*linear(fresh,i)+up(adj,2);
            u.q[i][v]+=corr; u.q[v][i]+=corr;
        }
    }
    // These two changes of basis are exact on the m-subsets.
    if(m>=2) {
        Int tot=0;
        Values x{};
        for(int i:g.free) {
            for(int j:g.free) x[i]+=u.q[i][j];
            tot+=x[i];
        }
        Int ofs=tot/(2*(G-1));
        for(int i:g.free) {
            x[i]=(x[i]-ofs)/(G-2);
            u.x[i]+=(m-1)*x[i];
        }
        for(int i:g.free) for(int j:g.free) if(i!=j) u.q[i][j]-=x[i]+x[j];
    }
    Int mean=0;
    for(int i:g.free) mean+=u.x[i];
    mean/=G;
    out.a=up(a+m*mean,5*den);
    if(m) for(int i:g.free) out.x[i]=up(u.x[i]-mean,5*den);
    if(m>=2) for(int i:g.free) for(int j:g.free) out.q[i][j]=up(u.q[i][j],5*den);
}

int main(int argc,char** argv) {
    assert(argc==3);
    int length=stoi(argv[1]),last=stoi(argv[2]);
    assert(2<=last && last<=length && length<=118);
    build();
    int K=int(graph.size());
    for(int j=0;j<K;j++) serial[j]=pop[parity(graph[j])]++;
    int sz=max(pop[0],pop[1]);
    for(const auto& g:graph) for(auto t:g.steps) {
        const auto& h=graph[t.to];
        assert(parity(g)!=parity(h));
        assert(h.fixed[maps[t.transform][t.vertex]]);
    }
    // A nonzero transition to the target has prescribed parity.
    // Process r in increasing order, reading only old layers r,r+1.
    Book z(length+5-last);
    for(int r=2;r<=length+4-last;r++) z[r].resize(sz);
    Row temp(sz);
    vector<Int> raw(K),next(K);
    raw[id[0]]=scale;
    for(int n=1;n<=length;n++) {
        for(int j=0;j<K;j++) {
            Int a=0;
            for(auto s:graph[j].steps) a+=raw[s.to];
            next[j]=up(a,5);
        }
        swap(next,raw);
        vector<Int> caps=raw;
        if(n>=last) for(int r=2;r<=length+4-n;r++) {
            for(int j=0;j<K;j++) {
                const auto& g=graph[j];
                if(parity(g)!=(n&1)) {
                    assert(raw[j]==0); continue;
                }
                Bound& a=temp[serial[j]];
                int l=int(g.must.size());
                if(r<l || n==last || !caps[j]) {
                    a.constant(r<l?0:caps[j]);
                    continue;
                }
                Work w{};
                assemble(z,g,w,r);
                if(w.a>=caps[j]) a.constant(caps[j]);
                else a.store(w,r-l);
                if(r==l) {
                    assert(a.a>=0);
                    caps[j]=a.a;
                }
            }
            temp.swap(z[r]);
        }
        if(n<3) continue;
        for(int k=0;k<size_arcs;k++) cout<<caps[id[k]]<<(k==size_arcs-1?'\n':' ');
        cout<<flush;
    }
}
