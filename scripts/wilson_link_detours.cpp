// Exact integer upper bounds. The choice of an edge only affects efficiency.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error Enable asserts
#endif
using U = uint64_t;
constexpr int M = 8, L = 648, N = 16+2*M;
constexpr U P = 1000000, Q = 1000000000000;
static U rad[2][8][4], adj[5][M+1];
static int depth, method;
static U visits[M+1];
using Four = array<int,4>;
static Four face[L], star[L];
static int edgeCount[L];
// occ = 0 absent, 1 carried once, 2 carried at least twice.
static int pos[L], occ[L], live[N+4], num, contact[L], frozen[L], hist[5];
static int mark[L], hits[M], fresh[M], rate[L];
static U memo[N+1][2*N+1][4*N/3+1][N+1];

U price(int old){
    int k[4]={num,hist[2],hist[3],hist[4]};
    U best=Q;
    for(auto &r:rad[old]){
        U a=Q;
        for(int j=0;j<4 && (j==0||a<best);j++){
            for(int i=0;i<k[j];i++){
                a=(__uint128_t(a)*r[j]+99999999)/100000000;
                if(j>0 && a>=best) break;
            }
        }
        best=min(best,a);
    }
    return best;
}
inline U terminal(){
    U &v=memo[num][hist[2]][hist[3]][hist[4]];
    if(!v) v=price(0);
    return v;
}
inline U mul(U a,U b){return (a*b+P-1)/P;}

inline void setedge(int e,int t){
    int o=occ[e];
    int del=(t==1)-(o==1);
    if(del<0){
        int k=pos[e],b=live[--num];
        live[k]=b;
        pos[b]=k;
    }else if(del>0){
        pos[e]=num;
        live[num++]=e;
    }
    if(del) for(int f:star[e]){
        --hist[contact[f]];
        contact[f]+=del;
        ++hist[contact[f]];
    }
    if(o==2||t==2) for(int f:star[e]) frozen[f]+=(t==2)-(o==2);
    occ[e]=t;
}

int pick(){
    static const int table[4][4]={{62,75,100,144},{100,133,193,0},{157,226,0,0},{255,0,0,0}};
    static const int weight[M+1]={100,81,66,54,44,36,29,24,20};
    int win=-1,v=1000000000;
    for(int i=0;i<num;i++){
        int e=live[i],s=0;
        for(int f:star[e]){
            int a=contact[f],k=frozen[f];
            int q=(method==1) ? 50*(a+k) : table[a-1][k];
            s+=q*weight[__builtin_popcount(unsigned(mark[f]))];
        }
        if(s<v || (s==v&&e<win)){v=s;win=e;}
    }
    return win;
}

U walk(int level){
    ++visits[level];
    U base=terminal();
    if(level==0) base=min(base,price(1));
    if(level==depth||!num) return base;
    int e=pick(),d=0;
    assert(occ[e]==1);
    for(int f:star[e]) d+=(mark[f]==0);
    fresh[level]=d;hits[level]=0;
    U sum=0;
    for(int p:star[e]){
        U wt=mul(rate[p],adj[d][0]);
        int h=mark[p];
        for(int a=h;a;a&=a-1){
            int i=__builtin_ctz(unsigned(a));
            wt=mul(wt,adj[fresh[i]][++hits[i]]);
        }
        for(int f:star[e]) mark[f]|=1<<level;
        Four saved;
        for(int i=0;i<4;i++){
            int g=face[p][i];
            int t=saved[i]=occ[g];
            setedge(g,g==e?0:min(2,1+t));
        }
        sum+=wt*walk(level+1);
        for(int i=0;i<4;i++) setedge(face[p][i],saved[i]);
        for(int f:star[e]) mark[f]^=1<<level;
        for(int a=h;a;a&=a-1) --hits[__builtin_ctz(unsigned(a))];
        if(sum>=base*P) return base;
    }
    return min(base,(sum+P-1)/P);
}

int main(int argc,char **argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n,rows;
    U p,q;
    cin>>n>>p>>q>>rows;
    assert(n==M && p==P && q==Q && rows==8);
    depth=argc>1?atoi(argv[1]):M;
    method=argc>2?atoi(argv[2]):0;
    assert(depth>=0&&depth<=M);
    for(auto &r:adj) for(U &x:r){cin>>x;assert(0<x&&x<=P);}
    for(int i:{1,0}) for(auto &r:rad[i]) for(int j=0;j<4;j++){
        U &x=r[j];cin>>x;assert(0<x&&x<=300000000 && ((j==0)==(x<100000000)));
    }
    for(int i=0;i<L;i++){
        int last=-1;
        for(int &e:face[i]){
            cin>>e;
            assert(e>last&&e<L&&edgeCount[e]<4);
            star[e][edgeCount[e]++]=i;
            last=e;
        }
    }
    for(int x:edgeCount) assert(x==4);
    hist[0]=L;
    int count=0;
    for(;;){
        int i,j,m,nr,nc;
        cin>>i;
        assert(cin);
        if(i==-1) break;
        cin>>j>>m>>nr>>nc;
        assert(i>=0&&j>=0&&i<12&&j<12&&m>0&&m<=48&&nr>0&&nc>0&&nr<=8&&nc<=8);
        fill(rate,rate+L,262050);
        int pair[16];
        for(int k=0;k<nr+nc;k++){
            int &e=pair[k];cin>>e;
            assert(cin&&e>=0&&e<L&&(k==0||k==nr||e>pair[k-1]));
            setedge(e,occ[e]+1);
        }
        for(int f=0;f<L;f++) if(contact[f]||frozen[f]){
            bool a=false,b=false;
            for(int e:face[f]){
                a|=binary_search(pair,pair+nr,e);
                b|=binary_search(pair+nr,pair+nr+nc,e);
            }
            rate[f]-=3525*(int(a)+int(b));
        }
        U v=walk(0);
        cout<<i<<" "<<j<<" "<<m<<" "<<v<<"\n";
        for(int k=0;k<nr+nc;k++) setedge(pair[k],0);
        assert(num==0&&hist[0]==L);
        if(++count%5000==0) cerr<<count<<" "<<visits[depth]<<" "<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
    cerr<<count<<" "<<visits[depth]<<" "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
