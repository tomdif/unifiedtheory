// Independent SU(2) sampler for the boundary test in WILSON_CORNER_RESPONSE.md.
// C++17. Arguments L b exterior seed warmup records skip cold path [cluster].
// Binary output per record: 8 corners, each with 8 spokes and 6 opposite pairs,
// then internal and cut mean half traces and the mean vertical reading (flat).
// All outputs use 32-bit float. Calculation and random draws use double precision.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;

struct Q {
    double a,b,c,d;
    Q rev() const {return {a,-b,-c,-d};}
    Q operator*(Q y) const {
        return {a*y.a-b*y.b-c*y.c-d*y.d,a*y.b+b*y.a+c*y.d-d*y.c,
                a*y.c-b*y.d+c*y.a+d*y.b,a*y.d+b*y.c-c*y.b+d*y.a};
    }
    Q operator*(double s) const {return {s*a,s*b,s*c,s*d};}
    Q operator+(Q y) const {return {a+y.a,b+y.b,c+y.c,d+y.d};}
    double dot(Q y) const {return a*y.a+b*y.b+c*y.c+d*y.d;}
};
const Q one={1,0,0,0};

struct Draw {
    mt19937_64 eng;
    explicit Draw(uint64_t seed): eng(seed) {}
    double u(){return ((eng()>>12)+0.5)*0x1p-52;}
    double disk(double& x,double& y){
        for(;;){x=2*u()-1; y=2*u()-1; double r=x*x+y*y; if(r<1 && r>0) return r;}
    }
    Q haar(){
        double a,b,c,d,r=disk(a,b),s=disk(c,d);
        double t=sqrt((1-r)/s);
        return {a,b,t*c,t*d};
    }
    Q tilt(double h){
        if(h<1.1){
            for(;;){Q q=haar(); if(u()<exp(h*(q.a-1))) return q;}
        }
        // x=h(1-cos angle). Gamma(3/2) proposal using a polar normal.
        for(;;){
            double a,b,r=disk(a,b);
            double x=(-log(u())-log(r)*a*a/r)/h;
            double y=u();
            if(y*y>1-0.5*x) continue;
            r=disk(a,b);
            double length=sqrt(x*(2-x)), k=2*sqrt(1-r)*length;
            return {1-x,k*a,k*b,(1-2*r)*length};
        }
    }
};

using Site=array<int,4>;
Site step(Site v,int d){v[d/2]+=1-2*(d%2);return v;}
struct LinkTerm {int other,i,j,sign;};
struct Face {int a,b,c,d,s;};
struct Observation {int base; vector<pair<int,int>> partners;};
struct Anchor {int a,b;};
struct Block {
    int L;
    string ext;
    map<Site,int> base;
    vector<Site> sites;
    vector<Q> U;
    vector<vector<LinkTerm>> adj;
    vector<Face> faces;
    vector<Observation> obs;
    vector<vector<Anchor>> ramp;
    vector<int> order;
    int nint=0,ncut=0;
    bool corner(Site v) const {
        return all_of(v.begin(),v.end(),[&](int i){return i==0 || i==L-1;});
    }
    int sign(Site v,int a,int b) const {
        if(ext=="flat") return 1;
        if(ext=="champ"){
            return ((a==0 && (b==2 || b==5 || b==7)) ||
                    (a==2 && b==6) || (a==5 && b==6))?-1:1;
        }
        // Identical frustrated 18-edge pattern on each reflected corner.
        if(!corner(v)) return 1;
        auto code=stoull(ext);
        int x=a^(v[a/2]==L-1),y=b^(v[b/2]==L-1);
        int z=0;
        for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)
            if(i/2!=j/2 && ((i|j)&1)){
                if(i==x && j==y) return ((code>>z)&1)?-1:1;
                z++;
            }
        abort();
    }
    Block(int l,string exterior):L(l),ext(exterior){
        assert(L>=2 && !(L%2));
        for(int a=0;a<L;a++)for(int b=0;b<L;b++)
         for(int c=0;c<L;c++)for(int d=0;d<L;d++)if(!((a+b+c+d)&1)){
            Site v={a,b,c,d};base[v]=8*sites.size();sites.push_back(v);
        }
        U.resize(8*sites.size(),one);adj.resize(U.size());
        for(Site v:sites){
            int o=base.at(v);
            Observation ob{o,{}};
            for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)if(a/2!=b/2){
                Site w=step(step(v,a),b);
                int i=o+a,j=o+b;
                if(base.count(w)){
                    int k=base.at(w)+(b^1),m=base.at(w)+(a^1);
                    if(corner(v)) ob.partners.emplace_back(k,m);
                    if(w<v) continue;
                    faces.push_back({i,j,k,m,1});nint++;
                    adj[i].push_back({j,k,m,1});adj[j].push_back({i,m,k,1});
                    adj[k].push_back({m,i,j,1});adj[m].push_back({k,j,i,1});
                }else{
                    int s=sign(v,a,b);
                    faces.push_back({i,j,-1,-1,s});ncut++;
                    adj[i].push_back({j,-1,-1,s});adj[j].push_back({i,-1,-1,s});
                }
            }
            if(corner(v)){assert(ob.partners.size()==6);obs.push_back(ob);}
        }
        assert(obs.size()==8 && ncut==12*L*L*(2*L-1) && nint==6*(L-1)*(L-1)*L*L);
        for(int i=0;i<(int)U.size();i++){assert(adj[i].size()==6);order.push_back(i);}
        if(ext=="flat")for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++)
          for(int k=2;k<8;k++){
            vector<Anchor> p;
            for(int t=0;t<L-1;t++){
                int odd=(t+x+y+z)&1;
                int o=base.at({t+odd,x,y,z});
                p.push_back(odd?Anchor{o+1,o+k}:Anchor{o+k,o});
            }
            ramp.push_back(p);
          }
    }
    Q field(int a) const {
        Q h={};
        for(auto t:adj[a]){
            if(t.i<0) h=h+U[t.other]*t.sign;
            else h=h+((U[t.i]*U[t.j].rev())*U[t.other]);
        }
        return h;
    }
    void sweep(Draw& g,double b,int over){
        // Use a random permutation, then its reverse for overrelaxation.
        for(int i=(int)order.size()-1;i>0;--i) swap(order[i],order[g.eng()%(i+1)]);
        for(int pass=0;pass<=over;pass++){
            if(pass) reverse(order.begin(),order.end());
            for(int i:order){
                Q f=field(i);double h=sqrt(f.dot(f));
                if(h<1e-14){if(!pass)U[i]=g.haar();continue;}
                Q v=f*(1/h);
                if(pass) U[i]=v*(2*U[i].dot(v))+U[i]*(-1);
                else U[i]=g.tilt(h*b)*v;
            }
        }
    }
    array<double,3> stats() const{
        double p=0,q=0,r=0;
        for(auto f:faces){
            Q x=U[f.a]*U[f.b].rev();
            if(f.c<0) q+=f.s*x.a;
            else p+=x.dot(U[f.c]*U[f.d].rev());
        }
        for(auto& path:ramp){
            Q x=one;
            for(auto a:path)x=x*(U[a.a]*U[a.b].rev());
            r+=x.a;
        }
        return {p/nint,q/ncut,r/max((size_t)1,ramp.size())};
    }
    double sum() const {auto t=stats();return nint*t[0]+ncut*t[1];}
    void check(Draw& g){
        for(int j=0;j<12;j++){
            int i=g.eng()%U.size();Q old=U[i],f=field(i);
            double a=sum();U[i]=g.haar();
            assert(abs(sum()-a-f.dot(U[i]+old*(-1)))<1e-9);
            U[i]=old;
        }
    }
    // In cluster mode record the (L-1,0,0,L-1) star and six adjacent stars.
    void cluster(FILE *out) const{
        array<float,227> row;
        int n=0;
        auto push=[&](int o){
            for(int i=0;i<8;i++){
                Q f=U[o+i];
                row[n++]=f.a;row[n++]=f.b;row[n++]=f.c;row[n++]=f.d;
            }
        };
        assert(obs[4].base==base.at({L-1,0,0,L-1}));
        push(obs[4].base);
        for(auto p:obs[4].partners){
            assert(p.first/8==p.second/8);
            push(8*(p.first/8));
        }
        for(auto f:stats())row[n++]=f;
        assert(n==227);
        if(fwrite(row.data(),sizeof(float),n,out)!=size_t(n)) abort();
    }
    void record(FILE *out) const{
        array<float,451> words;
        int n=0;
        auto put=[&](Q x){
            assert(abs(x.dot(x)-1)<1e-8);
            words[n++]=x.a;words[n++]=x.b;words[n++]=x.c;words[n++]=x.d;
        };
        for(auto& ob:obs){
            for(int i=0;i<8;i++)put(U[ob.base+i]);
            for(auto t:ob.partners)put(U[t.first]*U[t.second].rev());
        }
        for(auto x:stats())words[n++]=x;
        assert(n==451);
        if(fwrite(words.data(),sizeof(float),n,out)!=size_t(n)) abort();
    }
};
int main(int argc,char**argv){
    if(argc!=10 && argc!=11)return 2;
    int L=stoi(argv[1]);double b=stod(argv[2]);
    Block a(L,argv[3]);Draw g(stoull(argv[4]));
    int warm=stoi(argv[5]),n=stoi(argv[6]),skip=stoi(argv[7]),cold=stoi(argv[8]);
    assert(b>=0 && warm>=0 && skip>=1 && n>=1);
    if(!cold)for(auto& u:a.U)u=g.haar();
    a.check(g);
    FILE* out=fopen(argv[9],"wb");if(!out)return 1;
    for(int i=0;i<warm+n*skip;i++){
        a.sweep(g,b,1);
        if(i>=warm && (i-warm+1)%skip==0){
            if(argc==11 && string(argv[10])=="cluster")a.cluster(out);
            else a.record(out);
        }
    }
    a.check(g);
    return fclose(out);
}
