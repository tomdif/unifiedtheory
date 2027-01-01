// SU(2) Wilson simulation on periodic four-cubes. Use independent RNG streams
// for Wilson updates and for the coarse pins. See WILSON_BLOCK_REFLECTION.md.
#define main unused_corner_main
#include "wilson_corner_sampler.cpp"
#undef main
#include <iomanip>
#include <numeric>

struct BlockPath {
    vector<int> steps;
    double weight;
};
struct PolarMap {
    vector<BlockPath> paths[4];
    bool slice;
    PolarMap(bool plane):slice(plane){
        for(int mu=0;mu<4;++mu){
            vector<int> axes;
            for(int j=0;j<4;j++)if(j!=mu && (!slice||j!=0))axes.push_back(j);
            int m=axes.size()==3?27:9;
            double tot=0;
            for(int k=0;k<m;++k){
                int n=k;
                double w=1;
                vector<int> tr;
                for(int ax:axes){
                    int delta=n%3-1;n/=3;
                    if(delta){
                        w*=.25;
                        tr.push_back(2*ax+(delta<0));
                    }else w*=.5;
                }
                for(int j=2;j<=(int)tr.size();j++)w/=j;
                do{
                    vector<int> p=tr;
                    p.push_back(2*mu);p.push_back(2*mu);
                    for(auto it=tr.rbegin();it!=tr.rend();++it)p.push_back((*it)^1);
                    paths[mu].push_back({p,w});tot+=w;
                }while(next_permutation(tr.begin(),tr.end()));
            }
            assert(abs(tot-1)<1e-14 && paths[mu].size()==(m==27?79:13));
        }
    }
};
struct Grid {
    int L,V;
    vector<array<int,8>> nb;
    vector<Q> u;
    vector<int> sub[2];
    vector<int> doubled;
    Grid(int n):L(n),V(L*L*L*L),nb(V),u(4*V,one),doubled(V){
        assert(L%2==0);
        for(int x=0;x<V;x++){
            int par=0,b=1;
            for(int mu=0;mu<4;mu++){
                int a=(x/b)%L;
                par+=a;
                nb[x][2*mu]=x+((a==L-1)?1-L:1)*b;
                nb[x][2*mu+1]=x+((a==0)?L-1:-1)*b;
                doubled[x]+=2*a*(1<<mu)*b;
                b*=L;
            }
            sub[par%2].push_back(x);
        }
    }
    Q product_at(int x,const vector<int>& steps) const{
        Q q=one;
        for(int j:steps){
            if(j&1){
                x=nb[x][j];
                q=q*u[4*x+j/2].rev();
            }else{
                q=q*u[4*x+j/2];
                x=nb[x][j];
            }
        }
        return q;
    }
    Q along(int x,int j) const{
        return (j&1)?u[4*nb[x][j]+j/2].rev():u[4*x+j/2];
    }
    Q staple(int x,int mu) const{
        int y=nb[x][2*mu];
        Q h={};
        for(int j=0;j<8;j++){
            if(j/2!=mu) h=h+along(x,j)*u[4*nb[x][j]+mu]*along(y,j).rev();
        }
        return h;
    }
    void sweep(Draw& g,double b,bool reflect){
        for(int mu=0;mu<4;mu++)for(auto& v:sub)for(int x:v){
            Q h=staple(x,mu);
            Q& q=u[4*x+mu];
            double r=sqrt(h.dot(h));
            if(r<1e-14){if(!reflect)q=g.haar();continue;}
            Q w=h*(1/r);
            if(reflect)q=w*(2*w.dot(q))+q*(-1);
            else q=g.tilt(b*r)*w;
        }
    }
    void double_from(const Grid& parent,const PolarMap& kernel,const vector<Q>& noise){
        assert(parent.L==2*L && noise.size()==u.size());
        for(int mu=0;mu<4;mu++)for(int x=0;x<V;x++){
            int fx=doubled[x];
            Q v={};
            for(auto& p:kernel.paths[mu])v=v+parent.product_at(fx,p.steps)*p.weight;
            double norm=sqrt(v.dot(v));
            assert(norm>1e-14);
            u[4*x+mu]=noise[4*x+mu]*(v*(1/norm));
        }
    }
    // Joined paths from x to x+nu. Sum the 1x2 and 1x1 readings. When
    // requested also differentiate every oriented loop in right coordinates.
    static constexpr int K=11;
    using Report=array<double,K>;
    Report read(bool force=true) const{
        Report a{};
        vector<array<Q,3>> grad;
        if(force)grad.resize(u.size());
        for(int x=0;x<V;x++)for(int mu=0;mu<4;mu++)for(int nu=0;nu<4;nu++){
            if(mu==nu)continue;
            int y=nb[x][2*nu];
            Q s=u[4*x+nu];
            Q f=along(x,2*mu)*u[4*nb[x][2*mu]+nu]*along(y,2*mu).rev();
            Q h=along(x,2*mu+1)*u[4*nb[x][2*mu+1]+nu]*along(y,2*mu+1).rev();
            double p=(s.dot(f)+s.dot(h))/2,r=f.dot(h);
            a[(mu*nu==0)?0:1]+=p;
            a[mu==0?2:(nu==0?3:4)]+=r;
            if(!force)continue;
            auto loop=[&](int t,initializer_list<int> word){
                int id[6],j=0,w=x;
                Q pre[7]={one},link[6];
                bool revlink[6];
                for(int k:word){
                    int z=nb[w][k];
                    id[j]=4*((k&1)?z:w)+k/2;
                    link[j]=along(w,k);revlink[j]=k&1;
                    pre[j+1]=pre[j]*link[j];
                    w=z;j++;
                }
                assert(x==w);
                Q post=one;
                for(int i=j-1;i>=0;i--){
                    Q q;
                    if(revlink[i]){post=link[i]*post;q=post*pre[i];}
                    else {q=(post*pre[i+1])*(-1);post=link[i]*post;}
                    q.a=0;
                    grad[id[i]][t]=grad[id[i]][t]+q;
                }
                return pre[j].a;
            };
            int m=2*mu,n=2*nu;
            if(mu<nu){
                double v=loop(mu==0?0:1,{m,n,m+1,n+1});
                assert(abs(v-f.dot(s))<1e-10);
            }
            if(L>2){
                double v=loop(2,{m,n,m+1,m+1,n+1,m});
                assert(abs(v-r)<1e-10);
            }
        }
        a[0]/=6*V;a[1]/=6*V;
        a[2]/=3*V;a[3]/=3*V;a[4]/=6*V;
        for(auto& row:grad){
            int k=5;
            for(int i=0;i<3;i++)for(int j=i;j<3;j++)a[k++]+=row[i].dot(row[j])/(4*V);
        }
        if(force){
            double s=0;
            for(int x=0;x<V;x++)for(int mu=0;mu<4;mu++){
                Q h=staple(x,mu);
                double d=h.dot(u[4*x+mu]);
                s+=h.dot(h)-d*d;
            }
            assert(abs(s/(4*V)-(a[5]+2*a[6]+a[8]))<1e-8);
        }
        return a;
    }
};
int main(int argc,char** argv){
    if(argc!=7)return 2;
    int L=stoi(argv[1]),warm=stoi(argv[3]),records=stoi(argv[4]);
    double b=stod(argv[2]);
    uint64_t seed=stoull(argv[5]);
    bool cold=stoi(argv[6]);
    assert(L>=8 && L%8==0 && b>0 && records>0 && warm>=0);
    Draw r(seed),pin(seed+0x72a6676766c4e574ULL);
    Grid fine(L),a(L/2),c(L/4);
    PolarMap isotropic(false),slice(true);
    if(!cold)for(auto& q:fine.u)q=r.haar();
    array<Grid::Report,9> av{};
    auto collect=[&](int row,Grid::Report v){
        for(int j=0;j<Grid::K;j++)av[row][j]+=v[j]/records;
    };
    for(int i=0;i<warm+records;i++){
        fine.sweep(r,b,false);
        fine.sweep(r,b,true);
        if(i<warm)continue;
        collect(0,fine.read(false));
        vector<Q> e(a.u.size(),one),f(c.u.size(),one);
        for(int soft=0;soft<=1;soft++){
            if(soft){
                for(Q& q:e)q=pin.tilt(18*b);
                for(Q& q:f)q=pin.tilt(18*b);
            }
            for(int spatial=0;spatial<=1;spatial++){
                const auto& map=spatial?slice:isotropic;
                int row=1+4*soft+2*spatial;
                a.double_from(fine,map,e);c.double_from(a,map,f);
                collect(row,a.read());collect(row+1,c.read());
            }
        }
    }
    cout<<setprecision(17);
    for(auto& row:av){for(double v:row)cout<<v<<" ";cout<<"\n";}
    return 0;
}

