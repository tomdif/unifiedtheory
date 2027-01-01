// Integer enclosures for the reduced four-spin angular integral.
// All interval endpoints have denominator 2^50. No floating point operations.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using namespace std;
using Z=int64_t;
using W=__int128_t;
constexpr Z S=Z(1)<<50;
constexpr W WS=S;
static inline Z small(W x){
    assert(x>=numeric_limits<Z>::min() && x<=numeric_limits<Z>::max());
    return Z(x);
}
static inline Z down(W x){
    // C++17 on the target compiler uses sign-propagating right shift.
    static_assert((W(-1)>>50)==W(-1),"requires arithmetic right shift");
    return small(x>>50);
}
static inline Z up(W x){return down(x+S-1);}
struct I{
    Z l,h;
    I(Z a=0):l(small(W(a)*S)),h(l){}
    I(Z a,Z b):l(a),h(b){assert(l<=h);}
    I operator+(I y)const{return I(small(W(l)+y.l),small(W(h)+y.h));}
    I operator-()const{return I(small(-W(h)),small(-W(l)));}
    I operator*(I y)const{
        W a=W(l)*y.l,b=W(l)*y.h,c=W(h)*y.l,d=W(h)*y.h;
        return I(down(min(min(a,b),min(c,d))),up(max(max(a,b),max(c,d))));
    }
    I operator/(Z n)const{
        assert(l>=0 && n>0);
        return I(l/n,small((W(h)+n-1)/n));
    }
    I reciprocal()const{
        assert(l>0);
        return I(small(WS*S/h),small((WS*S+l-1)/l));
    }
    I more()const{return I(l,small(W(h)+1));}
};
I read(){
    Z a,b;cin>>a>>b;assert(cin);
    return I(a,b);
}
inline I positive(I a,I b){
    assert(a.l>=0 && b.l>=0);
    return I(down(W(a.l)*b.l),up(W(a.h)*b.h));
}
I exp01(I x){
    assert(x.l>=0 && x.h<=S);
    I v(1);
    for(int k=20;k>=1;k--) v=I(1)+positive(x,v)/k;
    return v.more(); // exp(1)/21! < 2^-50
}
I exponential(I x){
    static const I a=exp01(I(S/2,S/2)).reciprocal();
    I q=positive(exp01((x+I(8))/16),a);
    for(int k=0;k<4;k++)q=positive(q,q);
    return q;
}
I radial(I x,int r){
    assert(x.l>=0 && x.h<=16*S && r>=0 && r<=4);
    Z den=Z(1)<<r;
    for(int k=2;k<=r+1;k++)den*=k;
    I q(1);
    for(int k=16;k>=1;k--)q=I(1)+positive(x,q)/(4*k*(r+1+k));
    return (q/den).more(); // first omitted term <= 4^17 / (17!18!)
}
string to_decimal(W x){
    if(x<0)return "-"+to_decimal(-x);
    if(x==0)return "0";
    string s;
    while(x){s.push_back(char('0'+x%10));x/=10;}
    reverse(s.begin(),s.end());return s;
}
struct Node{I x,y,w;};
struct Moment{int m,k;};
struct Mon{int n;array<int,4> idx;};
int main(int argc, char** argv){
    assert(argc==1||argc==3);
    Z num=argc==1?6:stoll(argv[1]),den=argc==1?5:stoll(argv[2]);
    assert(den>0 && den<=1000 && num>0 && num<=2000 && 3*num<4*den);
    int n,nm,nk,np;
    cin>>n>>nm>>nk>>np;
    assert(cin && n>=2 && n<=16 && nm>0 && nk>0 && np>0);
    vector<Node> rule[3];
    for(auto& row:rule)for(int j=0;j<n;j++){
        I x=read(),y=read(),w=read();
        assert(x.l>=-S && x.h<=S && y.l>=0 && y.h<=S && w.l>=0 && w.h<=S);
        row.push_back({x,y,w});
    }
    int sg[6],tilt[4][4];
    for(int& x:sg){cin>>x;assert(x==1||x==-1);}
    for(auto& v:tilt)for(int& x:v){cin>>x;assert(x>=-1&&x<=1);}
    vector<Mon> mon(nm);
    vector<array<int,4>> orders(nk);
    vector<Moment> which(np);
    for(auto& m:mon){
        cin>>m.n;assert(m.n>=0 && m.n<=4);
        for(int i=0;i<m.n;i++){
            cin>>m.idx[i];assert(m.idx[i]>=0 && m.idx[i]<6);
        }
    }
    for(auto& o:orders)for(int& x:o){cin>>x;assert(x>=0 && x<=4);}
    for(auto& a:which){cin>>a.m>>a.k;assert(a.m>=0 && a.m<nm && a.k>=0 && a.k<nk);}
    assert(cin);
    vector<Z> vm(nm),vk(nk),dw(nm),vmmax(nm),ksum(nk),kwid(nk);
    vector<W> acc(np);
    const I beta=I(num)/den;
    const W unit=WS*num*num;
    const I b2(small(unit/(den*den)),small((unit+den*den-1)/(den*den)));
    for(auto u:rule[0])for(auto v:rule[0])for(auto w:rule[0])
    for(auto a:rule[1])for(auto b:rule[1])for(auto c:rule[2]){
        I weight=positive(positive(positive(u.w,v.w),positive(w.w,a.w)),positive(b.w,c.w));
        I G[6]={u.x,v.x,w.x,u.x*v.x+u.y*v.y*a.x,u.x*w.x+u.y*w.y*b.x,
                v.x*w.x+v.y*w.y*(a.x*b.x+a.y*b.y*c.x)};
        for(I& x:G)x=I(max(x.l,-S),min(x.h,S));
        I energy;
        for(int j=0;j<6;j++)energy=energy+(sg[j]==1?G[j]:-G[j]);
        I base=positive(weight,exponential(energy*beta));
        I rad[4][5];
        for(int i=0;i<4;i++){
            I d;
            int k=0;
            for(int j=0;j<4;j++){
                d=d+I(tilt[i][j]*tilt[i][j]);
                for(int h=j+1;h<4;h++) d=d+G[k++]*I(2*tilt[i][j]*tilt[i][h]);
            }
            d=I(max(Z(0),d.l),min(9*S,d.h));
            I x=positive(d,b2);
            for(int r=0;r<5;r++)rad[i][r]=radial(x,r);
        }
        for(int i=0;i<nm;i++){
            const Mon& m=mon[i];I x(1);
            for(int r=0;r<m.n;r++)x=x*G[m.idx[r]];
            assert(x.l>=-S && x.h<=S);
            vm[i]=x.l;
            dw[i]=max(dw[i],x.h-x.l);
            vmmax[i]=max(vmmax[i],abs(x.l));
        }
        for(int i=0;i<nk;i++){
            auto o=orders[i];
            I x=positive(positive(rad[0][o[0]],rad[1][o[1]]),
                         positive(rad[2][o[2]],rad[3][o[3]]));
            I y=positive(base,x);
            vk[i]=y.l;
            ksum[i]=small(W(ksum[i])+y.h);
            kwid[i]=small(W(kwid[i])+y.h-y.l);
        }
        // abs(acc) <= S * max(ksum) < 2^113.
        for(int i=0;i<np;i++){
            auto p=which[i];
            acc[i]+=W(vm[p.m])*vk[p.k];
        }
    }
    for(int i=0;i<np;i++){
        auto p=which[i];
        W error=W(dw[p.m])*ksum[p.k]+W(vmmax[p.m])*kwid[p.k];
        cout<<to_decimal(acc[i]-error)<<" "<<to_decimal(acc[i]+error)<<"\n";
    }
    return 0;
}
