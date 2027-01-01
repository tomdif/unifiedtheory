// Exact counts of simple cycles on the side-six torus, then a weighted return bound.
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
using J = __uint128_t;

static int step(int x, int d, int L) {
    int s = d < 2 ? 1 : (d < 4 ? L : L*L);
    int a = x / s % L;
    return x+s*((a+(d%2 ? L-1 : 1))%L-a);
}
static int reduce6(int x,int L) {
    return x%6 + 6*(x/L%6)+36*(x/L/L%6);
}
static int parity(int x,int L) {
    return (x%L + x/L%L + x/L/L)&1;
}
namespace census {
constexpr int M=18;
struct Move { int next, edge, wind; };
Move moves[216][6];
int dist0[216], faces[648][4], nf[648];
int hits[648], used[216], path[M], dirs[M];
map<array<int,8>,I> count;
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

void charge(int n,int flux,int axes) {
    array<int,8> k{};
    k[0]=n;
    k[1]=__builtin_popcount(unsigned(flux));
    for(int i=0;i<n;++i)
        for(int p:faces[path[i]]) {
            int h=++hits[p];
            assert(h<4);
            k[2]+=(h==3);
        }
    int U=0;
    for(int i=0;i<n;++i) {
        int t=0;
        for(int p:faces[path[i]])t+=hits[p]==2;
        ++k[3+t];
        U+=dirs[i]==(dirs[(i+2)%n]^1);
    }
    assert(k[2]==U);
    for(int i=0;i<n;++i)for(int p:faces[path[i]])hits[p]=0;
    assert(1<=axes && axes<=3);
    count[k]+=axes==1?6:(axes==2?24:48);
}

void visit(int x,int pos,int axes,int flux) {
    for(int d=0;d<min(6,2*axes+1);++d) {
        const auto u=moves[x][d];
        int n=pos+1;
        if(n+dist0[u.next]>limit)continue;
        if(used[u.next] && u.next)continue;
        path[pos]=u.edge;
        dirs[pos]=d;
        int h=axes+(d==2*axes);
        if(!u.next) {
            if(n>=6)charge(n,flux^u.wind,h);
        } else {
            used[u.next]=1;
            visit(u.next,n,h,flux^u.wind);
            used[u.next]=0;
        }
    }
}
void run(int m) {
    assert(6<=m && m<=M);
    limit=m;
    prepare();
    used[0]=1;
    visit(0,0,0,0);
    for(auto [k,v]:count) {
        cout<<"C";
        for(int t:k)cout<<' '<<t;
        cout<<' '<<v<<'\n';
    }
    cout.flush();
}
} // namespace census

namespace returns {
constexpr I Q=I(1)<<39, M=I(1)<<32;
constexpr I W=129457, F=1122, U=1154;
I ceiling(J x,I y) {
    J z=(x+y-1)/y;
    assert(z<=UINT64_MAX);
    return I(z);
}
I finish(int t,int u) {
    I x=ceiling(Q*W,1000000);
    for(int j=0;j<t+4;++j)x=ceiling(x*F,1000);
    for(int j=0;j<u;++j)x=ceiling(x*U,1000);
    assert(x<=Q);
    return x;
}
struct State {
    int id, number=0;
    int idx[5];
    I price[5];
};
int key(int x,int p,int d,int flag) {
    return ((x*6+p)*6+d)*2+flag;
}
void run(int L,int second,int end) {
    assert((L==6||L==12) && (second==0||second==2) && end>=18 && end<=216);
    int V=L*L*L, root=step(1,second,L);
    int start=key(root,0,second,0);
    vector<I> u(V*72),v(V*72);
    vector<State> states[2];
    for(int x=0;x<V;++x) if(reduce6(x,L)!=0) {
        for(int p=0;p<6;++p)for(int d=0;d<6;++d)if((p^1)!=d)
        for(int flag=0;flag<=int(p!=d);++flag) {
            State a{};
            a.id=key(x,p,d,flag);
            for(int e=0;e<6;++e) {
                if(e==(d^1)||(flag&&e==(p^1)))continue;
                int y=step(x,e,L), z=reduce6(y,L);
                int turn=d!=e, back=p==(e^1);
                if(y==0 && e!=1)
                    u[a.id]=finish(turn+(e!=0),back+(d==1)+(e==(second^1)));
                if(z==0||z==1||z==reduce6(root,L))continue;
                a.price[a.number]=(turn?F:1000)*(back?U:1000);
                a.idx[a.number++]=key(y,d,e,back);
            }
            assert(a.number<=5);
            states[parity(x,L)].push_back(a);
        }
    }
    I weight[5];
    weight[0]=ceiling(M*W,1000000);
    for(int i=1;i<=4;++i)weight[i]=ceiling(weight[i-1]*F,1000);
    for(int n=4;n<=end;++n) {
        for(const State& a:states[n&1]) {
            I z[5];
            for(int j=0;j<a.number;++j) {
                I t=u[a.idx[j]]*a.price[j];
                int k=j;
                for(;k>0&&t>z[k-1];--k)z[k]=z[k-1];
                z[k]=t;
            }
            I sum=0;
            J best=0;
            for(int j=0;j<a.number;++j) {
                sum+=z[j];
                best=max(best,J(sum)*weight[4-j]);
            }
            v[a.id]=ceiling(best,M*1000000);
            assert(v[a.id]<=Q);
        }
        u.swap(v);
        if(n>=6 && n%2==0)
            cout<<"R "<<L<<' '<<second<<' '<<n<<' '<<u[start]<<'\n';
    }
}
} // namespace returns

int main(int argc,char** argv) {
    assert(argc==3);
    int n=atoi(argv[1]), k=atoi(argv[2]);
    if(n)census::run(n);
    if(k)for(int L:{6,12})for(int second:{0,2})returns::run(L,second,k);
    return 0;
}
