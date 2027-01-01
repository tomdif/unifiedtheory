// Complete ordered pair rows on the spatial 6^3 torus.
// Distinct supports are reduced to n=2,3,4 faces according to coincidences.
// The histogram records selected sides after deletion, never a floating estimate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <utility>
#include <vector>
using namespace std;
constexpr int L=6,N=3*L*L*L;
using Quad=array<int,4>;
static array<Quad,N> face;
static bool conflict[N][N];
struct Cross{
    uint16_t row[4];
    uint16_t shared1,shared2;
    bool touch;
};
static Cross linkpair[N][N];
static int kind[N][N];
static int histogram[5][4][5][625];
static void initialize(){
    auto edge=[](int x,int y,int z,int u){return 3*((x%L*L+y%L)*L+z%L)+u;};
    int f=0;
    for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++)
      for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
        auto h=[&](int axis,int d){return edge(x+(d==0),y+(d==1),z+(d==2),axis);};
        Quad S={h(a,3),h(b,a),h(a,b),h(b,3)};
        for(int u:S)for(int v:S)conflict[u][v]=true;
        face[f++]=S;
      }
    assert(f==N);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        Cross &A=linkpair[i][j]; int touched=0;
        for(int s=0;s<4;s++){
            int u=face[i][s];
            for(int t=0;t<4;t++){
                int v=face[j][t];
                if(u==v){A.shared1|=1<<s; A.shared2|=1<<t;}
                if(conflict[u][v]){A.row[s]|=1<<t; A.touch=true;}
            }
            if(A.row[s])touched++;
        }
        if(i==j){kind[i][j]=4;continue;}
        if(!touched){kind[i][j]=0;continue;}
        if(A.shared1){
            int links=0;
            for(int s=0;s<4;s++)if(!(A.shared1>>s&1))links+=__builtin_popcount(A.row[s]&~A.shared2);
            assert(links==0||links==2);
            kind[i][j]=links?3:2;
        }else{
            assert(1<=touched&&touched<=4);
            kind[i][j]=touched==1?1:(touched==2?2:3);
        }
    }
    for(int i=0;i<N;i++){
        int k[5]={};
        for(int j=0;j<N;j++){assert(kind[i][j]==kind[j][i]); k[kind[i][j]]++;}
        assert(k[0]==585&&k[1]==28&&k[2]==24&&k[3]==10&&k[4]==1);
    }
}
struct Assignment{
    int n; int bits[16]; int best=-1,code=0,witness=0;
    void visit(int mask){
        if(100*__builtin_popcount(mask)+99<best)return;
        for(int set=mask;set;set&=set-1){
            int i=__builtin_ctz(set);
            int other=bits[i]&mask;
            if(other){
                visit(mask^(1<<i));
                visit(mask^(other&-other));
                return;
            }
        }
        Quad q={};int score=0;
        for(int i=0;i<n;i++){
            int t=__builtin_popcount((mask>>(4*i))&15);
            q[i]=t;
            score+=100*t+(t>=1?8:0)+(t>=2?4:0)+(t>=3?1:0);
        }
        if(score<=best)return;
        best=score; witness=mask;
        if(n==2)sort(q.begin(),q.begin()+2);
        else if(n==3)sort(q.begin()+1,q.begin()+3);
        else sort(q.begin(),q.end());
        code=q[0]+5*(q[1]+5*(q[2]+5*q[3]));
    }
    int pick(int count, Quad p){
        n=count;best=-1;
        int mask=(1<<(4*n))-1;
        fill(bits,bits+4*n,0);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            auto& A=linkpair[p[i]][p[j]];
            if(!A.touch)continue;
            mask&=~((int(A.shared1)<<(4*i))|(int(A.shared2)<<(4*j)));
            for(int s=0;s<4;s++){
                bits[4*i+s]|=int(A.row[s])<<(4*j);
                bits[4*j+s]|=int(linkpair[p[j]][p[i]].row[s])<<(4*i);
            }
        }
        visit(mask);
        // Recheck exclusions using actual edges, before forgetting the
        // identities of the faces in a selected-degree histogram.
        for(int a=0;a<n;a++) for(int s=0;s<4;s++) if(witness>>(4*a+s)&1){
            for(int b=0;b<n;b++)if(a!=b){
                const int v=face[p[a]][s];
                for(int t=0;t<4;t++){
                    const int w=face[p[b]][t];
                    assert(v!=w);
                    if(witness>>(4*b+t)&1)assert(!conflict[v][w]);
                }
            }
        }
        return code;
    }
};
int main(){
    static_assert(sizeof(int)>=4);
    initialize();
    // An isometry permutes the axis pair and possibly reflects each axis.
    // Resolve edge ties exactly as stored for this row. No invariance of
    // the selected witness under the stabilizer of the root is required.
    int a=0;
    Assignment as;
    for(int b=1;b<N;b++){
        int totals[4]={};
        for(int i=0;i<5;i++)for(int j=0;j<4;j++)for(int l=0;l<5;l++)
            fill(histogram[i][j][l],histogram[i][j][l]+625,0);
        for(int d=1;d<N;d++)for(int c=0;c<d;c++){
            int group=kind[c][d],code,n,isolated=0;
            if(c==a&&d==b){n=2;code=as.pick(n,{a,b,0,0});}
            else if(c==a||c==b||d==b){
                n=3; int same=c==a?a:b, r=same==a?b:a, s=same==c?d:c;
                assert(r!=s && r!=same && s!=same);
                code=as.pick(n,{same,r,s,0});
            }else{
                n=4;
                Quad p={a,b,c,d};
                int counts=0;
                for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)
                    if(kind[p[u]][p[v]])counts|=(1<<u)|(1<<v);
                isolated=4-__builtin_popcount(counts);
                code=isolated==4?624:as.pick(4,p);
            }
            histogram[n][group][isolated][code]++;
            totals[group]++;
        }
        int val[4]={585,28,24,10};
        for(int g=0;g<4;g++){
            assert(totals[g]==N*val[g]/2);
            for(int n=2;n<=4;n++)for(int l=0;l<=4;l++)for(int j=0;j<625;j++){
                int t=histogram[n][g][l][j];
                if(t)printf("%d %d %d %d %d %d %d\n",b,kind[a][b],g,n,l,j,t);
            }
        }
    }
}
