// Pairs of neutral degree-ten supports. Unsigned integer upper bounds.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <ctime>
#include <cstdlib>
#include <iterator>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Word=array<int,10>;

constexpr int scale[]={108,18,3};
int go(int x,int d) {
    int h=scale[abs(d)-1],v=x/h%6;
    return x+h*((v+(d>0?1:5))%6-v);
}
Word tour(const Word &w,int origin,array<int,3> p={1,2,3},int mask=0){
    Word r{};
    int x=origin;
    for(int i=0;i<10;++i){
        int j=abs(w[i])-1;
        int d=p[j]*((w[i]<0)^bool(mask&(1<<j))?-1:1);
        int y=go(x,d);
        r[i]=(d<0?y:x)+abs(d)-1;
        x=y;
    }
    assert(x==origin);
    sort(r.begin(),r.end());return r;
}
set<Word> family(const Word& w){
    set<Word> A;
    array<int,3> p={1,2,3};
    do{
        for(int i=0;i<8;++i)for(int j=0;j<648;j+=3)A.insert(tour(w,j,p,i));
    }while(next_permutation(p.begin(),p.end()));
    return A;
}
#ifdef NDEBUG
#error Enable asserts
#endif
using U = uint64_t;
constexpr int M = 8, L = 648, N = 20+2*M;
constexpr U P = 1000000, Q = 1000000000000;
static U rad[2][8][4], adj[2][5][M+1];

static U visits[M+1];
using Four = array<int,4>;
static Four face[L], star[L];
static int edgeCount[L];
// occ = 0 absent, 1 fundamental, 2 initial double, 3 frozen.
// State 2 includes common singles, which are excluded by the options list.
static int pos[L], occ[L], live[N+4], num, contact[L], frozen[L], hist[5];
static int mark[L], hits[M], kin[M], fresh[M], rate[L];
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
    if(o>=2||t>=2) for(int f:star[e]) frozen[f]+=(t>=2)-(o>=2);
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
            int q=table[a-1][k];
            s+=q*weight[__builtin_popcount(unsigned(mark[f]))];
        }
        if(s<v || (s==v&&e<win)){v=s;win=e;}
    }
    return win;
}


using Single=array<int,10>;
static Single options;
static int ncandidates;
int pick2(){
    // Slot for a double representation survives only until touched.
    int win=-1,v=1000000000;
    for(int i=0;i<ncandidates;i++){
        int e=options[i];
        if(occ[e]!=2)continue;
        int s=0;
        for(int f:star[e]) s+= 30*contact[f]+21*frozen[f]-15*__builtin_popcount(unsigned(mark[f]));
        if(s<v||(s==v&&e<win)){win=e;v=s;}
    }
    return win;
}
U walk(int level,int left,int skip){
    ++visits[level];
    U base=terminal();
    if(level==0) base=min(base,price(1));
    int e=left?pick2():-1;
    int k=e>=0;
    if(!k){
        if(skip==0||!num)return base;
        e=pick();
    }
    assert(e>=0 && occ[e]==1+k && level<M);
    int d=0;
    for(int f:star[e]) d+=(mark[f]==0);
    kin[level]=k;fresh[level]=d;hits[level]=0;
    U sum=0;
    for(int p:star[e])for(int l=0;l<(k?4:1);++l){
        int q=k?star[e][l]:p;
        if(q<p) continue;
        assert(rate[p]>=255000&&rate[p]<=262050&&rate[q]>=255000&&rate[q]<=262050);
        U wt=mul(rate[p],adj[k][d][0]);
        if(k) wt=(wt*rate[q]*(p==q?2:4)+3*P-1)/(3*P);
        // (a_p/4)(a_q/4) * 2/3, with unordered pair multiplicity
        for(int f:{p,q}){
            for(int a=mark[f];a;a&=a-1){
                int i=__builtin_ctz(unsigned(a));
                assert(hits[i]<M);
                wt=mul(wt,adj[kin[i]][fresh[i]][++hits[i]]);
            }
            if(!k)break;
        }
        for(int f:star[e]) mark[f]|=1<<level;
        int old[8],n=0;
        setedge(e,0);
        for(int f:{p,q}){
            for(int g:face[f]) if(g!=e){
                old[n++]=occ[g];
                setedge(g,occ[g]==0?1:3);
            }
            if(!k)break;
        }
        sum+=wt*walk(level+1,left-k,skip-1+k);
        for(int f:{q,p}){
            for(int j=3;j>=0;j--){
                int g=face[f][j];
                if(g!=e)setedge(g,old[--n]);
            }
            if(!k)break;
        }
        assert(n==0);
        setedge(e,1+k);
        for(int f:star[e]) mark[f]^=1<<level;
        for(int f:{p,q}){
            for(int a=mark[f];a;a&=a-1)--hits[__builtin_ctz(unsigned(a))];
            if(!k)break;
        }
        if(sum>=base*P) return base;
    }
    return min(base,(sum+P-1)/P);
}


void start(const Word &a){
    for(int e:a){
        int o=occ[e];
        setedge(e,min(3,o+1));
        if(o==1){assert(ncandidates<10);options[ncandidates++]=e;}
    }
}
U value(const Word& a,const Word& b,int steps,int st2){
    ncandidates=0;
    fill(rate,rate+L,262050);
    start(a);start(b);
    // Exclude common fundamental links from eligible adjoints.
    int j=0;
    for(int i=0;i<ncandidates;i++){
        int e=options[i];
        if(!binary_search(a.begin(),a.end(),e)||!binary_search(b.begin(),b.end(),e))
           options[j++]=e;
    }
    ncandidates=j;
    // Original column supports determine the upper coefficient, even after a detour.
    for(int e:a)for(int p:star[e])rate[p]=258525;
    for(int e:b)for(int p:star[e]){
        if(rate[p]==262050)rate[p]=258525;
        else if(rate[p]==258525){
            for(int x:face[p])if(binary_search(a.begin(),a.end(),x)){
                rate[p]=255000;break;
            }
        }
    }
    U t=walk(0,st2,steps);
    for(int e:a)setedge(e,0);
    for(int e:b)setedge(e,0);
    assert(num==0&&hist[0]==648&&t>0&&t<=Q);
    return t;
}

int main(int argc,char** argv){
    assert(argc==4||argc==5);
    const bool samples=(argc==5);
    string grp=argv[1];
    int steps=atoi(argv[2]),st2=atoi(argv[3]);
    assert(steps>=0&&st2>=0&&steps+2*st2<=M);
    for(auto& A:adj)for(auto& r:A)for(U& x:r){cin>>x;assert(x&&x<=P);}
    for(int i:{1,0})for(auto& r:rad[i])for(int j=0;j<4;j++){
        U &x=r[j];cin>>x;assert(0<x&&x<=300000000 && ((j==0)==(x<100000000)));
    }
    for(int i=0;i<648;i++){
        int last=-1;
        for(int& e:face[i]){
            cin>>e;assert(e>last&&e<648&&edgeCount[e]<4);
            star[e][edgeCount[e]++]=i;last=e;
        }
    }
    for(int x:edgeCount)assert(x==4);
    hist[0]=648;
    vector<string> tags;
    vector<Word> r;
    string tag;
    int z;
    set<Word> seen;
    while(cin>>tag>>z){
        Word w;
        for(int& d:w){cin>>d;assert(cin.good()&&d&&abs(d)<=3);}
        tags.push_back(tag);r.push_back(tour(w,0));
        if(grp!=tag)continue;
        const auto col=family(w);
        assert(int(col.size())==z && z<=10368);
        for(auto& v:col)assert(seen.insert(v).second);
        int j=int(tags.size())-1;
        for(int i=0;i<=j;++i){
            if(tags[i]!=tag)continue;
            if(samples) {
                if(i==j){
                    auto it=col.begin();
                    advance(it,z/3);
                    const auto& w1=*it;
                    auto u=value(r[i],w1,steps,st2);
                    cout<<i<<' '<<u;
                    for(int e:w1)cout<<' '<<e;
                    cout<<'\n';
                }
                continue;
            }
            U costs=0;
            for(auto& v:col) costs+=value(r[i],v,steps,st2);
            cout<<i<<' '<<j<<' '<<z<<' '<<costs<<'\n';
        }
        cout.flush();
        cerr<<tag<<" "<<j<<" "<<seen.size()<<" "<<visits[steps+st2]<<" "<<double(clock())/CLOCKS_PER_SEC<<'\n';
    }
    assert(!seen.empty() && cin.eof());
}

