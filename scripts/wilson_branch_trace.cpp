// Connected non-simple supports on the side-six torus, with all strand routings.
// Root only at a site visited at least twice. The caller removes the resulting
// orientation, labelling and multiple Euler-tour counts by exact division.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using I = uint64_t;

static int step(int x, int d, int L) {
    int s = d < 2 ? 1 : (d < 4 ? L : L*L);
    int a = x / s % L;
    return x+s*((a+(d%2 ? L-1 : 1))%L-a);
}
namespace census {
constexpr int M=18;
struct Move { int next, edge, wind; };
Move moves[216][6];
int dist0[216], faces[648][4], nf[648];
int hits[648], path[M], dirs[M], deg[648], posv[M];
int limit;

void prepare() {
    for(int x=0;x<216;++x) {
        for(int d=0;d<6;++d) {
            int y=step(x,d,6), source=d%2 ? y : x;
            int wind=abs(y-x)==5*(d<2?1:(d<4?6:36)) ? (1<<(d/2)) : 0;
            moves[x][d]={y,3*source+d/2,wind};
        }
        for(int t=1;t<=36;t*=6)dist0[x]+=min(x/t%6,6-x/t%6);
    }
    int num=0;
    for(int x=0;x<216;++x) for(int a=0;a<6;a+=2) for(int b=a+2;b<6;b+=2) {
        for(int e:{moves[x][a].edge,moves[x][b].edge,
                   moves[moves[x][a].next][b].edge,moves[moves[x][b].next][a].edge}) {
            assert(nf[e]<4);
            faces[e][nf[e]++]=num;
        }
        ++num;
    }
    assert(num==648);
    for(int e=0;e<648;++e)assert(nf[e]==4);
}


constexpr int K=4;
struct Key {
    // n, flux, n2, n3, n4, k2, k3, k4, m2, m3, m4, is66, E, sizes base 32
#ifdef WILSON_EDGE_REMOVALS
    array<int,28> a{};
#else
    array<int,14> a{};
#endif
    bool operator<(const Key&b)const{return a<b.a;}
} key;
map<Key,I> terms;
array<I, M+1> raw{};
int endAt[216][8], lens[216], mate[2*M], vert[2*M];
int n, E;

vector<int> codes;
bool pair66;
// Each circuit contributes one plus its number of singly traversed links
// to the base-32 code. Track single tours for the multiplicity correction.
void trace() {
    unsigned mask=0;
    array<int,K> c{};
    int nn=0;
    for (int i=0;i<n;++i) if(!(mask>>i&1)) {
        int s=0,x=2*i;
        do {
            mask|=1u<<(x>>1);
            s+=deg[path[x>>1]]==1;
            x=mate[x^1];
        }while(x!=2*i);
        assert(nn<K);
        c[nn++]=1+s;
    }
    if(nn==1) {
        assert(E<INT32_MAX);
        ++E;
    }
    if(nn==2 && n==12 && c[0]==7 && c[1]==7)pair66=true;
    sort(c.begin(),c.begin()+nn);
    int code=0;
    for(int i=0;i<nn;++i)code=code*32+c[i];
    codes.push_back(code);
}
// Ends of traversal j have indices 2j, 2j+1. Mate the first available end
// to each available end at its site, excluding those of its own bond.
void pairup(int i){
    while(i<2*n && mate[i]>=0)++i;
    if(i==2*n){trace();return;}
    const int p=vert[i];
    for(int l=0;l<lens[p];++l){
        const int j=endAt[p][l];
        if(mate[j]>=0||path[i>>1]==path[j>>1])continue;
        mate[i]=j;mate[j]=i;
        pairup(i+1);
        mate[i]=mate[j]=-1;
    }
}
#ifdef WILSON_EDGE_REMOVALS
#include "wilson_edge_removals.hpp"
#endif
void charge(int len,int flux,int axes) {
    n=len;
    key={};
    auto& A=key.a;
    A[0]=n;A[1]=__builtin_popcount(unsigned(flux));
    int m=axes==1?6:(axes==2?24:48);
    assert(axes>=1 && axes<=3 && raw[n]<=UINT64_MAX-m);
    raw[n]+=m;
    // Face contacts count distinct bonds. The edge and contact counters
    // initially count those at least as large as their subscript.
    for(int i=0;i<n;++i){
        int e=path[i],v=posv[i],y=posv[(i+1)%n];
        const int k=++deg[e];
        assert(k<=4);
        if(k==1) for(int p:faces[e]) {
            int h=++hits[p];assert(h<=4);
            if(h>=2)++A[h];
        }
        if(k>=2)++A[3+k];
        const int l=lens[v]++;
        const int r=lens[y]++;
        assert(l<8&&r<8);
        endAt[v][l]=2*i;
        endAt[y][r]=2*i+1;
        vert[2*i]=v;vert[2*i+1]=y;
    }
    A[2]-=A[3];A[3]-=A[4];A[5]-=A[6];A[6]-=A[7];
    for(int i=0;i<n;++i) {
        int a=posv[i];
        assert(lens[a]%2==0);
        int r=lens[a]/2;
        if(r>=2)++A[6+r];
        lens[a]=0;
    }
    // Restore end counts for pairing.
    for(int i=0;i<n;++i)lens[posv[i]]+=2;
    E=0;codes.clear();pair66=false;
    fill(mate,mate+2*n,-1);
    pairup(0);
    assert(E>0);
    A[11]=pair66;
    A[12]=E;
#ifdef WILSON_EDGE_REMOVALS
    choices(A);
#endif
    for(int c:codes){
        A[13]=c;
        auto& x=terms[key];
        assert(x<=UINT64_MAX-m);
        x+=m;
    }
    for(int i=0;i<n;++i){
        int e=path[i];
        if(deg[e])for(int p:faces[e])hits[p]=0;
        deg[e]=0;lens[posv[i]]=0;
    }
}
void visit(int x,int pos,int axes,int flux,int visits) {
    // Introduce new axes in order with positive first step. A cyclically
    // nonreversing walk requires at least four steps between visits to zero.
    int bound=min(6,2*axes+1);
    for(int d=0;d<bound;++d) {
        if(pos && d==(dirs[pos-1]^1)) continue;
        auto u=moves[x][d];
        int i=pos+1,h=axes+(d==2*axes);
        if(i+dist0[u.next]+(visits==0?4:0)>limit)continue;
        path[pos]=u.edge; dirs[pos]=d;posv[pos]=x;
        if(!u.next && visits>0 && d!=1)charge(i,flux^u.wind,h);
        if(i+dist0[u.next]+(!u.next?4:0)<=limit)
            visit(u.next,i,h,flux^u.wind,visits+(!u.next));
    }
}
void run(int m){
    limit=m;assert(m>=8 && m<=18 && m%2==0);prepare();
    visit(0,0,0,0,0);
    for(auto&[k,c]:terms){
        for(int t:k.a)cout<<t<<' ';
        cout<<c<<'\n';
    }
    for(int i=8;i<=limit;i+=2)cerr<<"root "<<i<<" "<<raw[i]<<"\n";
}
}
int main(int argc,char**argv){
    assert(argc==2);census::run(atoi(argv[1]));
}

