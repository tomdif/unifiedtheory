// Integer residual checker for WILSON_FIRST_STEP_QUADRATURE.md.
// No floating-point operations. Build from wilson_first_step_checks.py.
// Input consists of a reflected integer Laurent polynomial B, followed by
// row terms of 3072 H, with 3072 T0 and the axial displacement alongside.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using namespace std;
using Z=int64_t;
using U=unsigned __int128;
constexpr int n=49,k=n*n,m=6,N=2*m+1,L=N+2;
constexpr int pow4(int x){return x*x*x*x;}
constexpr Z scale=Z(1)<<44;
struct Pair {uint64_t lo,hi;};
struct Term {int d; Z h,t; int a;};
struct Entry {Z d,i,j,h,t,a;};
struct Out { Pair b,r,y,z,t; };
vector<Term> rows[n];
vector<Z> table(pow4(N)*k);
vector<Out> result(pow4(L));
atomic<int> next_slot{0};
int idx(int x){
    int pos=0,s=1;
    for(int i=0;i<4;++i,x/=L,s*=N){
        int a=x%L-1;
        if(a<0||a>=N) return -1;
        pos+=a*s;
    }
    return pos;
}
Pair pack(U a){return {uint64_t(a),uint64_t(a>>64)};}
void add_sq(U& v,Z x){
    assert(x!=INT64_MIN);
    U a=static_cast<uint64_t>(x<0?-x:x);
    U s=a*a;
    assert(v<=~U(0)-s);
    v+=s;
}
void run(){
    while(true){
        int p=next_slot.fetch_add(1);
        if(p>=pow4(L))return;
        const Z* b[81];
        for(int d=0;d<81;++d){
            int a=p,j=d,s=1,v=0;
            bool ok=true;
            for(int u=0;u<4;++u,a/=L,j/=3,s*=N){
                int x=a%L-j%3;
                if(x<0||x>=N) {ok=false;break;}
                v+=x*s;
            }
            b[d]=ok?table.data()+v*k:nullptr;
        }
        int self=idx(p);
        U wb=0,wr=0,wy=0,wz=0,wt=0;
        if(self>=0) for(int j=0;j<k;++j)add_sq(wb,table[self*k+j]);
        for(int i=0;i<n;++i){
            Z r[n]={},y[n]={},z[n]={},t[n]={};
            for(const auto& q:rows[i]){
                auto ptr=b[q.d/n]; if(!ptr)continue;
                ptr+=(q.d%n)*n;
                // The row l1 caps checked by main bound all partial sums.
                if(q.h)for(int j=0;j<n;++j)r[j]+=q.h*ptr[j];
                if(q.a && q.h)for(int j=0;j<n;++j){
                    auto v=q.h*ptr[j]; y[j]+=v*q.a; z[j]+=v;
                }
                if(q.t)for(int j=0;j<n;++j)t[j]+=q.t*ptr[j];
            }
            if(p==pow4(L)/2)r[i]-=3072*scale;
            for(int j=0;j<n;++j){
                add_sq(wr,r[j]);add_sq(wy,y[j]);add_sq(wz,z[j]);add_sq(wt,t[j]);
            }
        }
        result[p]={pack(wb),pack(wr),pack(wy),pack(wz),pack(wt)};
    }
}
int main(int argc,char**argv){
    static_assert(sizeof(Out)==80 && sizeof(Entry)==48);
    assert(argc==2);
    int jobs=atoi(argv[1]); assert(jobs>0&&jobs<=16);
    assert(fread(table.data(),sizeof(Z),table.size(),stdin)==table.size());
    Z maxb=0;
    for(int p=0;p<pow4(N);++p)for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        Z a=table[p*k+i*n+j]; assert(a>=-2*scale&&a<=2*scale);
        maxb=max(maxb,abs(a));
        assert(a==table[(pow4(N)-1-p)*k+j*n+i]);
    }
    Z count=0;
    assert(fread(&count,sizeof(Z),1,stdin)==1 && count>0 && count<=81*k);
    Z hsum[n]={},tsum[n]={};
    while(count--){
        Entry e;
        assert(fread(&e,sizeof(Entry),1,stdin)==1);
        assert(e.d>=0&&e.d<81&&e.i>=0&&e.i<n&&e.j>=0&&e.j<n);
        assert(e.h>=-50000&&e.h<=50000&&e.t>=-50000&&e.t<=50000);
        assert(e.a==e.d/27-1);
        rows[e.i].push_back({int(e.d*n+e.j),e.h,e.t,int(e.a)});
        hsum[e.i]+=abs(e.h);tsum[e.i]+=abs(e.t);
    }
    assert(fgetc(stdin)==EOF && !ferror(stdin));
    for(int i=0;i<n;++i) {
        assert(U(hsum[i])*maxb+3072*scale<U(1)<<63);
        assert(U(tsum[i])*maxb<U(1)<<63);
    }
    vector<thread> team;
    for(int i=0;i<jobs;++i)team.emplace_back(run);
    for(auto& t:team)t.join();
    assert(fwrite(result.data(),sizeof(Out),result.size(),stdout)==result.size());
    assert(!fflush(stdout));
}
