// Recheck Wave 28's 8^4 -> 4^4 pinned diagnostic with matched connectors.
// Draw and Q come from our independent Wilson simulation. Use ordinary
// real-linear maps z -> a*z+b*conj(z) for the two components of O(2).
#define main unused_corner_main
#include "wilson_corner_sampler.cpp"
#undef main
#include <fstream>
#include <iomanip>
#include <numeric>

enum Kind {SU2=0, U1=1, Orth=2};
constexpr int V=4096, W=256, N=4*V, M=4*W;
constexpr Q refl{0,0,1,0};
template<int K> inline Q reverse_link(Q q){
    if constexpr(K==Orth) return {q.a,-q.b,q.c,q.d};
    else return q.rev();
}
template<int K> inline Q prod(Q p,Q q){
    if constexpr(K==Orth)
        return {p.a*q.a-p.b*q.b+p.c*q.c+p.d*q.d,
                p.a*q.b+p.b*q.a+p.d*q.c-p.c*q.d,
                p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b,
                p.a*q.d+p.b*q.c+p.d*q.a-p.c*q.b};
    else if constexpr(K==U1)
        return {p.a*q.a-p.b*q.b,p.a*q.b+p.b*q.a,0,0};
    else return p*q;
}
template<int K> inline Q project(Q p){
    if constexpr(K==Orth){
        double r=p.a*p.a+p.b*p.b,s=p.c*p.c+p.d*p.d;
        if(r<s)return Q{0,0,p.c,p.d}*(1/sqrt(s));
        return r>0?Q{p.a,p.b,0,0}*(1/sqrt(r)):one;
    }else{
        double s=p.dot(p);return s>0?p*(1/sqrt(s)):one;
    }
}
double bessel0(double r){
    double u=1,v=1;
    for(int i=1;i<80;i++){
        u*=(r*r*.25)/(i*i);v+=u;
        if(u<1e-16*v)break;
    }
    return v;
}
template<int K> Q heat(Draw& g,Q p){
    if constexpr(K==SU2){
        double r=sqrt(p.dot(p));
        return r<1e-13?g.haar():g.tilt(r)*(p*(1/r));
    }else{
        double r=hypot(p.a,p.b),s=hypot(p.c,p.d);
        bool second=false;
        if constexpr(K==Orth){
            double f=bessel0(r);
            second=g.u()*(f+bessel0(s))>=f;
        }
        while(true){
            double x,y,h=1/sqrt(g.disk(x,y));
            Q v=second?Q{0,0,x*h,y*h}:Q{x*h,y*h,0,0};
            if(g.u()<=exp(p.dot(v)-(second?s:r)))return v;
        }
    }
}
int next_site(int x,int a){
    int b=1<<(3*(a/2));
    int y=x/b%8;
    if(a&1)return x+(y==0?7:-1)*b;
    return x+(y==7?-7:1)*b;
}
int expand_site(int x){
    int n=0;
    for(int j=0;j<4;j++)n+=2*((x>>(2*j))&3)<<(3*j);
    return n;
}
struct Word{
    int id[8];
    int n,coarse;
    double wt;
};
struct Touch{int key,begin,end;};
template<int K> struct Sample{
    Draw g;
    double b0,kap;
    vector<Q> links,means,polar,oldword;
    vector<Word> words;
    vector<vector<int>> at;
    vector<vector<Touch>> touch;
    vector<array<array<int,3>,6>> staples;
    double err=0;
    int visits=0;
    explicit Sample(double b,double k,uint64_t seed,bool cold):
        g(seed),b0(b),kap(k),links(N,one),means(M),polar(M),at(N),touch(N),staples(N){
        if(!cold)for(Q& q:links)q=heat<K>(g,Q{});
        if constexpr(K==Orth){
            assert(prod<Orth>(refl,refl).a==1);
        }
        auto edge=[](int& x,int s){
            int y=next_site(x,s),base=s&1?y:x;
            x=y;return 8*base+s;
        };
        for(int l=0;l<N;l++){
            int i=0;
            for(int s=0;s<8;s++)if(s/2!=l%4){
                int x=l/4;
                auto& y=staples[l][i++];
                y[0]=edge(x,s);y[1]=edge(x,2*(l%4));y[2]=edge(x,s^1);
                assert(x==next_site(l/4,2*(l%4)));
            }
        }
        for(int f=0;f<M;f++){
            int mu=f%4, cnt=0;
            double mass=0;
            for(int offset=0;offset<27;offset++){
                int y=offset;
                vector<int> side;
                double w=1;
                for(int a=0;a<4;a++)if(a!=mu){
                    int r=y%3-1;y/=3;
                    w*=r?.25:.5;
                    if(r)side.push_back(2*a+(r<0));
                }
                for(int i=2;i<=(int)side.size();i++)w/=i;
                do{
                    Word q={};q.coarse=f;q.wt=w;
                    int x=expand_site(f/4);
                    auto add=[&](int j){
                        int u=edge(x,j);
                        for(int t=0;t<q.n;t++)assert(q.id[t]/2!=u/2);
                        q.id[q.n++]=u;
                        at[u/2].push_back((int)words.size());
                    };
                    for(int j:side)add(j);
                    add(2*mu);add(2*mu);
                    for(auto j=side.rbegin();j!=side.rend();++j)add(*j^1);
                    words.push_back(q);
                    cnt++;mass+=w;
                }while(next_permutation(side.begin(),side.end()));
            }
            assert(cnt==79 && abs(mass-1)<1e-14);
        }
        for(int i=0;i<N;i++){
            auto& order=at[i];
            for(int t=0;t<(int)order.size();){
                int u=t+1,f=words[order[t]].coarse;
                while(u<(int)order.size() && words[order[u]].coarse==f)u++;
                touch[i].push_back({f,t,u});t=u;
            }
            assert(touch[i].size()<=16 && order.size()<=192);
            visits+=order.size();
        }
        oldword.resize(words.size());
        refresh(false);
    }
    inline Q get(int j)const{
        Q v=links[j/2];
        return (j&1)?reverse_link<K>(v):v;
    }
    inline Q readword(int index)const{
        const auto& w=words[index];
        Q p=get(w.id[0]);
        for(int j=1;j<w.n;j++)p=prod<K>(p,get(w.id[j]));
        return p*w.wt;
    }
    inline Q staple(int i)const{
        Q f={};
        for(auto& a:staples[i])f=f+prod<K>(prod<K>(get(a[0]),get(a[1])),get(a[2]));
        return f;
    }
    void refresh(bool check){
        vector<Q> sums(M);
        for(int t=0;t<(int)words.size();t++){
            oldword[t]=readword(t);
            int f=words[t].coarse;
            sums[f]=sums[f]+oldword[t];
        }
        for(int f=0;f<M;f++){
            if(check){
                Q diff=means[f]+sums[f]*(-1);
                err=max(err,sqrt(diff.dot(diff)));
                assert(err<1.e-10);
            }
            means[f]=sums[f];
            polar[f]=project<K>(sums[f]);
        }
    }
    double sweep(){
        Q newword[192],newsum[16],newpin[16];
        int accepted=0;
        for(int i=0;i<N;i++){
            Q before=links[i];
            links[i]=heat<K>(g,staple(i)*b0);
            double logratio=0;
            int count=0;
            auto& order=at[i];
            for(const auto& a:touch[i]){
                Q v=means[a.key];
                for(int t=a.begin;t<a.end;t++){
                    int k=order[t];
                    newword[t]=readword(k);
                    v=v+(newword[t]+oldword[k]*(-1.));
                }
                newsum[count]=v;
                newpin[count]=project<K>(v);
                logratio+=kap*(newpin[count++].a-polar[a.key].a);
            }
            if(logratio>=0 || log(g.u())<logratio){
                accepted++;
                for(size_t t=0;t<order.size();t++)oldword[order[t]]=newword[t];
                int j=0;
                for(const auto& a:touch[i]){
                    means[a.key]=newsum[j];polar[a.key]=newpin[j++];
                }
            }else links[i]=before;
        }
        return double(accepted)/N;
    }
    double plaquette()const{
        double s=0;
        for(int i=0;i<N;i++)s+=links[i].dot(staple(i));
        return s/(N*6);
    }
    static int cstep(int x,int a){
        int stride=1<<(2*(a/2));
        int y=x/stride%4;
        return x+stride*((a&1)?(y==0?3:-1):(y==3?-3:1));
    }
    // Heat bath of the retained-vertex gauge orbit, then the central cut.
    // A common rotation at one retained site has no Wilson cost. On a pin f
    // it acts by left or right multiplication according to incidence.
    void orbit_moves(){
        for(int x=0;x<W;x++){
            Q h={};
            for(int mu=0;mu<4;mu++){
                h=h+reverse_link<K>(polar[4*x+mu])+polar[4*cstep(x,2*mu+1)+mu];
            }
            Q v=heat<K>(g,h*kap),u=reverse_link<K>(v);
            for(int mu=0;mu<4;mu++){
                int a=4*x+mu, b=4*cstep(x,2*mu+1)+mu;
                polar[a]=prod<K>(v,polar[a]);polar[b]=prod<K>(polar[b],u);
                int y=expand_site(x),i=4*y+mu,j=4*next_site(y,2*mu+1)+mu;
                links[i]=prod<K>(v,links[i]);links[j]=prod<K>(links[j],u);
            }
        }
        for(int mu=0;mu<4;mu++){
            int plane=int(g.u()*4);
            Q h={};
            for(int x=0;x<W;x++)if(((x>>(2*mu))&3)==plane)
                h=h+reverse_link<K>(polar[4*x+mu]);
            Q v;
            if constexpr(K==U1)v=heat<U1>(g,h*kap);
            else v=one*(g.u()*(1+exp(-2*kap*h.a))<1?1:-1);
            for(int x=0;x<W;x++)if(((x>>(2*mu))&3)==plane){
                int i=4*x+mu;polar[i]=prod<K>(v,polar[i]);
            }
            for(int x=0;x<V;x++)if(((x>>(3*mu))&7)==2*plane+1){
                int i=4*x+mu;links[i]=prod<K>(v,links[i]);
            }
        }
        vector<Q> direct=polar;
        refresh(false);
        for(int i=0;i<M;i++){
            Q q=direct[i]+polar[i]*(-1.);
            double d=sqrt(q.dot(q));
            orbit_err=max(orbit_err,d);
            assert(d<1.e-8);
        }
    }
    double orbit_err=0;
    // An independent check on abelian flux trapping. With reflections we use
    // the orientation of a deterministic tree frame determined by determinants
    // alone, which are unchanged by the proposal. The two signs are inverses.
    void change_flux(){
        if constexpr(K==SU2)return;
        int mu=int(4*g.u()),nu=int(3*g.u());
        if(nu>=mu)nu++;
        double phi=(g.u()>.5?1.:-1.)*2*acos(-1.)/64;
        vector<int> frame(V,1);
        if constexpr(K==Orth){
            for(int x=1;x<V;x++){
                int j=0;while(!((x>>(3*j))&7))j++;
                int y=next_site(x,2*j+1);
                Q q=links[4*y+j];
                frame[x]=frame[y]*(q.c*q.c+q.d*q.d>.5?-1:1);
            }
        }
        auto keep=links;
        auto weight=[&](){
            double ans=0;
            for(Q q:polar)ans+=kap*q.a;
            return ans+6*V*b0*plaquette();
        };
        double initial=weight();
        for(int x=0;x<V;x++){
            int i=(x>>(3*mu))&7,j=(x>>(3*nu))&7;
            auto rot=[&](int k,double t){
                Q a{cos(t),frame[x]*sin(t),0,0};
                links[4*x+k]=prod<K>(a,links[4*x+k]);
            };
            rot(nu,phi*i);
            if(i==7)rot(mu,-8*phi*j);
        }
        refresh(false);
        double change=weight()-initial;
        if(log(g.u())>change){
            links.swap(keep);refresh(false);
        }else flux_accept++;
    }
    int flux_accept=0;

    void run(int warm,int n,int skip,const char* file,bool extended){
        ofstream out(file,ios::binary);
        vector<float> row;
        row.reserve(M*4+4);
        for(int it=0;it<warm;it++){
            sweep();
            if(it%32==0)refresh(true);
            if(extended){orbit_moves(); if(it%4==3)change_flux();}
        }
        for(int it=0;it<n;it++){
            double ac=0;
            for(int s=0;s<skip;s++){
                ac+=sweep()/skip;
                if(extended){orbit_moves();if((it*skip+s)%4==3)change_flux();}
            }
            if(it%16==0)refresh(true);
            row.clear();
            double off=0;
            for(Q v:links)off+=v.c*v.c+v.d*v.d;
            row.push_back(plaquette());row.push_back(ac);row.push_back(off/N);
            for(Q v:polar){
                row.push_back(v.a);row.push_back(v.b);
                if constexpr(K==SU2){row.push_back(v.c);row.push_back(v.d);}
            }
            out.write(reinterpret_cast<const char*>(row.data()),row.size()*sizeof(float));
        }
        refresh(true);assert(out.good());
        cout<<setprecision(12)<<K<<" "<<visits<<" "<<err<<" "<<plaquette()<<" "<<orbit_err<<" "<<flux_accept<<"\n";
    }
};
int main(int argc,char** argv){
    if(argc!=10 && argc!=11)return 2;
    bool extended=argc==11 && string(argv[10])=="orbit";
    int kind=stoi(argv[1]);
    double b=stod(argv[2]),k=stod(argv[3]);
    uint64_t seed=stoull(argv[4]);
    int cold=stoi(argv[5]),warm=stoi(argv[6]),n=stoi(argv[7]),skip=stoi(argv[8]);
    assert(kind>=0 && kind<=2 && b>0 && b<5 && k>=0 && warm>=0 && n>0 && skip>0);
    if(kind==0)Sample<SU2>(b,k,seed,cold).run(warm,n,skip,argv[9],extended);
    if(kind==1)Sample<U1>(b,k,seed,cold).run(warm,n,skip,argv[9],extended);
    if(kind==2)Sample<Orth>(b,k,seed,cold).run(warm,n,skip,argv[9],extended);
}

