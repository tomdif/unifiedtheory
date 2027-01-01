// WILSON_FIRST_STEP_QUADRATURE.md. Compile only as in the companion .py.
// The inverse proposal is untrusted. Its residual and the node functional
// are checked by ordinary fixed-order binary64 matrix products.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <thread>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int n=49,l=52,f=26;
struct Mat {alignas(64) double x[n][l],y[n][l];};
struct Pair {double x,y;};
struct Term {int i,j; double v[6];};
struct Block {int d[4]; vector<Term> data;};
struct Row {I d,i,j; double v[6];};
int q;
vector<Pair> roots;
vector<Block> blocks(81);
void mm(const Mat& a,const Mat& b,Mat& out) {
    // No contraction / reassociation. The j loop vectorizes.
    out=Mat{};
    for(int i=0;i<n;++i) for(int k=0;k<n;++k) {
        auto x=a.x[i][k],y=a.y[i][k];
        for(int j=0;j<l;++j) {
            out.x[i][j]+=x*b.x[k][j]-y*b.y[k][j];
            out.y[i][j]+=x*b.y[k][j]+y*b.x[k][j];
        }
    }
}
void propose(const Mat& a,Mat& b) {
    // Untrusted pivot-free complex Cholesky, lower triangular solve, L^-* L^-1.
    Mat w={},v={};
    for(int i=0;i<n;++i){
        for(int j=0;j<=i;++j){
            double x=a.x[i][j],y=a.y[i][j];
            for(int k=0;k<j;++k){
                x-=w.x[i][k]*w.x[j][k]+w.y[i][k]*w.y[j][k];
                y-=w.y[i][k]*w.x[j][k]-w.x[i][k]*w.y[j][k];
            }
            if(i==j){ assert(x>0); w.x[i][i]=sqrt(x); }
            else {w.x[i][j]=x/w.x[j][j];w.y[i][j]=y/w.x[j][j];}
        }
        v.x[i][i]=1;
        for(int k=0;k<i;++k) {
            auto x=w.x[i][k],y=w.y[i][k];
            for(int j=0;j<=i;++j){
                v.x[i][j]-=x*v.x[k][j]-y*v.y[k][j];
                v.y[i][j]-=x*v.y[k][j]+y*v.x[k][j];
            }
        }
        for(int j=0;j<=i;++j){v.x[i][j]/=w.x[i][i];v.y[i][j]/=w.x[i][i];}
    }
    b=Mat{};
    for(int k=0;k<n;++k)for(int i=0;i<=k;++i){
        auto x=v.x[k][i],y=v.y[k][i];
        for(int j=0;j<=k;++j){
            b.x[i][j]+=x*v.x[k][j]+y*v.y[k][j];
            b.y[i][j]+=x*v.y[k][j]-y*v.x[k][j];
        }
    }
}
struct Record{
    I count=0,sum[3]={};
    double maxsq[14]={};
    void bound(const Mat& u,int i) {
        double s=0;
        for(int a=0;a<n;++a)for(int b=0;b<n;++b)
            s+=u.x[a][b]*u.x[a][b]+u.y[a][b]*u.y[a][b];
        assert(isfinite(s));
#ifdef ALTERNATING_TEST
        // H,T,C,N,Hpi,unused,unused,unused,G/Gpi,R,unused,X,Y
        static constexpr double cap[]={54,80,650,380,54,1,12,12,14,2e-12,1,115,115,1};
#else
        static constexpr double cap[]={54,36,36,45,50,25,12,12,14,2e-12,20,54,54,45};
#endif
        assert(s<cap[i]*cap[i]*0.999999);
        maxsq[i]=max(maxsq[i],s);
    }
    void update(double x,int i,int mult){
        assert(isfinite(x)&&abs(x)<10000);
        sum[i]+=mult*llround(ldexp(x,f));
    }
};
double tr(const Mat& u,const Mat& v){
    double s=0;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        s+=u.x[i][j]*v.x[j][i]-u.y[i][j]*v.y[j][i];
    return s;
}
struct Scratch {Mat a[8],g,b,c,x,y,z;};
void node(Scratch& s,Record& res,int idx,int mult) {
    auto& a=s.a;
    int h[4];
    for(int i=0;i<4;++i,idx/=q)h[i]=idx%q;
    for(int i=0;i<8;++i)a[i]=Mat{};
    for(const auto& u:blocks){
        int t=4*q;
        for(int i=0;i<4;++i)t+=h[i]*u.d[i];
        auto r=roots[t%q];
        for(const auto& e:u.data){
            const int i=e.i,j=e.j;
            for(int k=0;k<6;++k){
                a[k].x[i][j]+=r.x*e.v[k];
                a[k].y[i][j]+=r.y*e.v[k];
            }
            if(u.d[0]){
                auto x=r.x*e.v[0],y=r.y*e.v[0];
                a[6].x[i][j]+=u.d[0]*x;a[6].y[i][j]+=u.d[0]*y;
                a[7].x[i][j]+=x;a[7].y[i][j]+=y;
            }
        }
    }
    for(int k=0;k<8;++k)res.bound(a[k],k);
    auto& g=s.g;auto& b=s.b;auto& c=s.c;auto& x=s.x;auto& y=s.y;auto& z=s.z;
    propose(a[0],g);
    res.bound(g,8);
    mm(g,a[0],b);
    for(int j=0;j<n;++j)b.x[j][j]-=1;
    res.bound(b,9);
#ifdef ALTERNATING_TEST
    // Input a[4]=H(k+pi). The lower right block T* comes by adjoint.
    // Use z as a second inverse, c as T*. Only the proposed inverses are untrusted.
    propose(a[4],z);
    res.bound(z,8);
    mm(z,a[4],b);
    for(int j=0;j<n;++j)b.x[j][j]-=1;
    res.bound(b,9);
    c=Mat{};
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        c.x[j][i]=a[1].x[i][j]; c.y[j][i]=-a[1].y[i][j];
    }
    mm(z,a[1],x);res.bound(x,11);
    mm(g,c,y);res.bound(y,12);
    res.update(-0.5*tr(g,a[3]),0,mult);
    res.update(-tr(g,a[2]),1,mult);
    res.update(tr(x,y),2,mult);
#else
    mm(g,a[6],b);res.bound(b,10);
    mm(g,a[1],x);res.bound(x,11);
    mm(a[6],x,b);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        b.x[i][j]-=a[2].x[i][j];b.y[i][j]-=a[2].y[i][j];
    }
    mm(g,b,y);res.bound(y,12);
    mm(a[6],y,b);mm(a[7],x,c);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        c.x[i][j]=0.5*(c.x[i][j]-a[3].x[i][j])-b.x[i][j];
        c.y[i][j]=0.5*(c.y[i][j]-a[3].y[i][j])-b.y[i][j];
    }
    mm(g,c,z);res.bound(z,13);
    res.update(-0.5*tr(g,a[5]),0,mult);
    res.update(-tr(g,a[4]),1,mult);
    res.update(-2*tr(x,z)-tr(y,y),2,mult);
#endif
    res.count+=mult;
}

atomic<int> next_slot{0};
void worker(Record& r){
    assert(fegetround()==FE_TONEAREST);
    Scratch* s=new Scratch;
    while(true){
        int idx=next_slot.fetch_add(1);
        if(idx>=q*q*q*q)break;
        int t=idx,neg=0;
        for(int j=0,m=1;j<4;++j,m*=q,t/=q)neg+=m*((q-t%q)%q);
        if(neg<idx)continue;
        node(*s,r,idx,neg==idx?1:2);
    }
    delete s;
}
int main(int argc,char**argv){
    static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
    static_assert(sizeof(Row)==9*8&&sizeof(Pair)==16);
    assert(argc==3);
    q=atoi(argv[1]);int jobs=atoi(argv[2]);
    assert(q>=2&&q<=32&&jobs>=1&&jobs<=16);
    roots.resize(q);
    assert(fread(roots.data(),sizeof(Pair),q,stdin)==size_t(q));
    for(int i=0;i<81;++i){
        int t=i;
        for(int j=3;j>=0;--j,t/=3)blocks[i].d[j]=t%3-1;
    }
    I count=0;
    assert(fread(&count,8,1,stdin)==1&&count>0&&count<=81*n*n);
    while(count--){
        Row e;
        assert(fread(&e,sizeof(Row),1,stdin)==1);
        assert(e.d>=0&&e.d<81&&e.i>=0&&e.i<n&&e.j>=0&&e.j<n);
        Term t={int(e.i),int(e.j),{}};
        copy(e.v,e.v+6,t.v);
        blocks[e.d].data.push_back(t);
    }
    assert(fgetc(stdin)==EOF&&!ferror(stdin));
    vector<Record> parts(jobs);
    vector<thread> team;
    for(int i=0;i<jobs;++i)team.emplace_back(worker,ref(parts[i]));
    for(auto& t:team)t.join();
    Record r;
    for(auto& p:parts){
        for(int i=0;i<3;++i)r.sum[i]+=p.sum[i];
        for(int i=0;i<14;++i)r.maxsq[i]=max(r.maxsq[i],p.maxsq[i]);
        r.count+=p.count;
    }
    assert(r.count==q*q*q*q);
    for(auto v:r.sum)printf("%lld ",(long long)v);
    for(auto v:r.maxsq)printf("%.17g ",v);
    printf("\n");
}
