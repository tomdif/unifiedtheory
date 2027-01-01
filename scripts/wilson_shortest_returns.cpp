// Spatial non-backtracking words rooted at a shortest return.
// Work with one fixed even n per invocation. Aggregate all pairing
// polynomials, using the integrality of the final counts to discard dust.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using I=uint64_t;
using U=__uint128_t;
constexpr int WIDTH=40;
constexpr int M=22;
constexpr I SCALE=I(1)<<WIDTH;
static int step(int x,int d) {
    int q=d<2?1:(d<4?6:36), j=x/q%6;
    return x+q*((j+(d%2?5:1))%6-j);
}
struct Arc{int dst, link, wind;};
Arc arc[216][6];
int faces[648][4],dist0[216],v[M],edge[M],lastv[216],degree[648],hits[648];
int N,D;
void setup() {
    int nf[648]={};
    for(int x=0;x<216;++x) {
        lastv[x]=-M;
        for(int d=0;d<6;++d) {
            int y=step(x,d), s=d%2?y:x;
            int wind=abs(y-x)==5*(d<2?1:(d<4?6:36)) ? (1<<(d/2)) : 0;
            arc[x][d]={y,3*s+d/2,wind};
        }
        for(int t=1;t<=36;t*=6)dist0[x]+=min(x/t%6,6-x/t%6);
    }
    int num=0;
    for(int x=0;x<216;++x) for(int a=0;a<6;a+=2) for(int b=a+2;b<6;b+=2) {
        for(int e:{arc[x][a].link,arc[x][b].link,
                   arc[arc[x][a].dst][b].link,arc[arc[x][b].dst][a].link}) {
            assert(nf[e]<4);
            faces[e][nf[e]++]=num;
        }
        ++num;
    }
    assert(num==648);
    for(int i:nf)assert(i==4);
}
using Shape=array<uint8_t,M>;
struct ShapeHash {
    size_t operator()(const Shape& a)const {
        size_t h=0;
        for(int i=0;i<N;++i)h=h*17+a[i];
        return h;
    }
};
// Ends 2j, 2j+1 are the two ends of traversal j.
// A simple vertex is always distinct from all others.
// The routing count does not depend on any lattice face data.
struct Poly {
    I E=0,fact=1;
    unsigned profile=0;
    vector<pair<unsigned,I>> terms;
};
struct Router {
    int site[2*M], bond[M], k[M]{}, lens[M+1]{}, ends[M+1][10]{},code[M/4];
    bool taken[M]{};
    map<unsigned,I> a;
    Poly out;
    void start(int l,I w) {
        int i=0;
        while(i<N&&taken[i])++i;
        if(i==N){
            assert(l>=1&&l<=N/4);
            int t[M/4];
            copy_n(code,l,t);
            sort(t,t+l);
            unsigned g=0;
            for(int h=0;h<l;++h)g=32*g+unsigned(t[h]);
            I& s=a[g];
            assert(w>0&&s<=UINT64_MAX-w);
            s+=w;
            if(l==1)out.E=s;
            return;
        }
        taken[i]=true;
        extend(2*i,2*i+1,l,int(k[bond[i]]==1),w);
        taken[i]=false;
    }
    void extend(int a0,int h,int l,int singles,I w){
        if(site[h]==site[a0]&&bond[h/2]!=bond[a0/2]){
            assert(l<M/4);
            code[l]=1+singles;
            start(l+1,w);
        }
        const int p=site[h];
        // Unused copies of the same undirected edge have identical
        // continuation counts, by exchange of their strand labels.
        int copies[M]={}, target[M], r=0;
        for(int t=0;t<lens[p];++t){
            int j=ends[p][t],b=bond[j/2];
            if(!taken[j/2]&&b!=bond[h/2]&&!copies[b]++)target[r++]=j;
        }
        for(int t=0;t<r;++t){
            int j=target[t],b=bond[j/2];
            assert(w<=UINT64_MAX/copies[b]);
            taken[j/2]=true;
            extend(a0,j^1,l,singles+int(k[b]==1),w*copies[b]);
            taken[j/2]=false;
        }
    }
    explicit Router(const Shape &s){
        int fresh=*max_element(s.begin(),s.end());
        for(int i=0;i<N;++i){
            int q=s[i]?s[i]:++fresh;
            assert(q>=1&&q<=M);
            site[2*i]=site[(2*i+2*N-1)%(2*N)]=q;
        }
        int label[M+1][M+1]={},r=0;
        for(int j=0;j<N;++j){
            int p=site[2*j],q=site[2*j+1];
            assert(p!=q);
            if(!label[p][q])label[p][q]=label[q][p]=++r;
            int b=bond[j]=label[p][q]-1;
            assert(lens[p]<10&&lens[q]<10);
            ends[p][lens[p]++]=2*j;
            ends[q][lens[q]++]=2*j+1;
            ++k[b];
            assert(k[b]<=M/4);
            out.fact*=k[b];
        }
        // Four vertex counts and four edge counts in base 16.
        for(int i=1;i<=M;++i){
            assert(!(lens[i]%2));
            if(lens[i]>=4)out.profile+=1u<<(4*(lens[i]/2-2));
        }
        for(int j=0;j<r;++j)if(k[j]>=2)out.profile+=1u<<(16+4*(k[j]-2));
        start(0,1);
        assert(out.E>0);
        out.terms.assign(a.begin(),a.end());
    }
};


struct Bin {U mass=0; vector<pair<unsigned,U>> sums;};
unordered_map<I,Bin> hist;
constexpr size_t CACHE=1u<<22;
struct Entry{ Shape shape{};Poly p; };
vector<Entry> cache;
I misses=0;
int multiplicity[216],letters[216];
I accepted=0;U cyclic=0, mult=0;
constexpr I COMMON=232792560; // lcm(1,...,22)
void charge(int flux,int axes,int count){
    // Earlier-to-later gaps were checked on the way down.
    // Complete the check for the wrap and count tied shortest gaps.
    Shape s{};
    for(int i=1;i<D;++i){
        int x=v[i];
        if(v[i]!=0&&lastv[x]>=N-D+i){
            if(lastv[x]>N-D+i)return;
            ++count;
        }
    }
    assert(count>0&&count<=N&&COMMON%count==0);
    assert(axes>=1&&axes<=3);
    const I m=axes==1?6:(axes==2?24:48);
    assert(++accepted<SCALE);
    const I add=(COMMON/count)*m;
    assert(cyclic<=~U(0)-add);
    cyclic+=add;
    for(int i=0;i<N;++i)++multiplicity[v[i]];
    int l=0, A=0;
    for(int i=0;i<N;++i)if(multiplicity[v[i]]>=2){
        ++A;
        int& q=letters[v[i]];
        if(!q)q=++l;
        s[i]=q;
    }
    assert(mult<=~U(0)-A*add);
    mult+=A*add;
    for(int i=0;i<N;++i)multiplicity[v[i]]=letters[v[i]]=0;
    size_t ix=(ShapeHash{}(s)*0x9E3779B97F4A7C15ull)>>(64-22);
    Entry& e0=cache[ix];
    if(e0.shape!=s){
        e0.p=Router(s).out;
        e0.shape=s;
        ++misses;
    }
    const Poly &p=e0.p;

    // Count occupied sides and record one invariant deletion choice.
    int active[M],a=0,stat[5]={};
    for(int i=0;i<N;++i){
        const int e=edge[i];
        if(++degree[e]!=1)continue;
        active[a++]=e;
        for(int b:faces[e]){
            int t=++hits[b];
            assert(t<=4);
            ++stat[t];
        }
    }
    stat[2]-=stat[3];
    stat[3]-=stat[4];
    int best=0,cut=0;
    constexpr int pay[]={0,0,1525,4297,6940};
    constexpr int pay0[]={0,7500,12700,18500,24200,29900};
    for(int j=0;j<a;++j){
        int e=active[j],k=degree[e],q=k;
        assert(k<=5);
        int score=-pay0[k];
        for(int b:faces[e]){
            int t=hits[b];
            score+=pay[t];
            if(t>=2)q+=1<<(3*(t-1));
        }
        if(score>best||(best>0&&score==best&&q<cut)){best=score;cut=q;}
    }
    for(int j=0;j<a;++j){
        int e=active[j];degree[e]=0;
        for(int b:faces[e])hits[b]=0;
    }
    assert(stat[2]<64&&stat[3]<32&&stat[4]<32&&cut<4096);
    I key=p.profile|(I(stat[2])<<32)|(I(stat[3])<<38)|(I(stat[4])<<43)|
        (I(__builtin_popcount(unsigned(flux)))<<48)|(I(cut)<<50);
    auto& h=hist[key];
    const U num=U(SCALE)*108*m*p.fact;
    const I den=count*p.E;
    assert(den/count==p.E);
    const U z=num/den;
    assert(~U(0)-h.mass>=z);
    h.mass+=z;
    size_t j=0;
    for(auto [g,t]:p.terms){
        assert(~U(0)/num>=t);
        const U b=num*t/den;
        while(j<h.sums.size()&&h.sums[j].first!=g)++j;
        if(j==h.sums.size()){
            for(j=0;j<h.sums.size()&&h.sums[j].first!=g;++j){}
            if(j==h.sums.size())h.sums.emplace_back(g,0);
        }
        auto& y=h.sums[j].second;
        assert(~U(0)-y>=b);
        y+=b;
        ++j;
    }
}
void walk(int x,int i,int axes,int prev,int flux,int count){
    int bound=min(6,2*axes+1);
    int stop=i<D?D:N;
    for(int d=0;d<bound;++d)if(d!=prev){
        auto [y,e,w]=arc[x][d];
        int j=i+1,a=axes+int(d==2*axes);
        if(j+dist0[y]>stop)continue;
        int past=lastv[y];
        if(j-past<D)continue;
        edge[i]=e;
        int c=count+int(j-past==D);
        if(j==N){
            if(d!=1)charge(flux^w,a,c);
        }else{
            v[j]=y;lastv[y]=j;
            walk(y,j,a,d^1,flux^w,c);
            lastv[y]=past;
        }
    }
}
void print(U x){
    if(x>=10)print(x/10);
    cout<<int(x%10);
}
U exact(U x){
    U z=x/SCALE+(x%SCALE!=0);
    assert(z*SCALE-x<accepted);
    return z;
}
int main(int argc,char**argv){
    assert(argc==2);
    N=atoi(argv[1]);
    assert(N>=8&&N<=M&&N%2==0);
    cache.resize(CACHE);
    setup();
    lastv[0]=0;
    for(D=4;2*D<=N;D+=2){
        walk(0,0,0,-1,0,0);
        cerr<<D<<" words "<<accepted<<" cache misses "<<misses<<" bins "<<hist.size()<<"\n";
    }
    assert(U(cyclic)*N%COMMON==0&&mult%COMMON==0);
    print(accepted);cout<<' ';print(U(cyclic)*N/COMMON);cout<<' ';print(mult/COMMON);cout<<'\n';
    for(auto& [k,b]:hist){
        cout<<k<<' ';print(exact(b.mass));
        sort(b.sums.begin(),b.sums.end());
        for(auto [code,x]:b.sums){
            cout<<' '<<code<<' ';print(exact(x));
        }
        cout<<'\n';
    }
}

