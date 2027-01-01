// Exact upper bounds for nonbacktracking Wilson loop counts on a 5^3 torus.
// See WILSON_VISIT_BOUND.md. Compile with c++ -std=c++17 -O3.
// Output numbers are integers in units of 10^-15. No floating point is used.
#include "wilson_visit_graph.hpp"
constexpr int levels=126;
struct Plane { Int a=0; Values b{}; };

// Given a set S of r seen sites including g.must, bound the value by
// plane.a + sum_{v in S} plane.b[v]. The required sites have zero b.
using Table=vector<array<Plane,levels>>;
Plane extend(const Table& old,const Node& g,int r,Int ceiling,int num=17,int den=25) {
    Int a=0;
    Values b{}, diff;
    int rem=r-int(g.must.size());
    for(auto s:g.steps) {
        auto& at=old[s.to];
        auto& hit=at[r];
        const auto& p=maps[s.transform];
        int v=s.vertex;
        if(g.fixed[v] || r==V) {
            a+=num*hit.a;
            for(int i:g.must) a+=num*hit.b[p[i]];
            for(int i:g.free) b[i]+=num*hit.b[p[i]];
        } else {
            auto& fresh=at[r+1];
            assert(fresh.b[p[v]]==0);
            Int base=den*fresh.a;
            for(int i:g.must) base+=den*fresh.b[p[i]];
            a+=base;
            for(int i:g.free) b[i]+=den*fresh.b[p[i]];
            if(rem==0) continue;
            // Largest discrepancy on the branch where v is already in S.
            Int delta=num*hit.a-base;
            for(int i:g.must) delta+=num*hit.b[p[i]];
            assert(hit.b[p[v]]==0);
            if(rem>1) {
                int z=0;
                for(int i:g.free) if(i!=v)
                    diff[z++]=num*hit.b[p[i]]-den*fresh.b[p[i]];
                int take=rem-1;
                assert(take<z);
                nth_element(diff.begin(),diff.begin()+take,diff.begin()+z,greater<Int>());
                for(int i=0;i<take;i++) delta+=diff[i];
            }
            b[v]+=delta;
        }
    }
    Plane out{};
    Int sum=0;
    for(int i:g.free) sum+=b[i];
    Int mean=sum/Int(g.free.size());
    a+=rem*mean;
    out.a=up(a,5*den);
    if(out.a>=ceiling) {out.a=ceiling;return out;}
    if(rem) for(int i:g.free) out.b[i]=up(b[i]-mean,5*den);
    return out;
}

// The open prefix uses only its current arc, put in the frame (head 0,
// direction +e1). Apply exactly the same recursion with a single state.
vector<Int> open_prefix(int length,int num) {
    constexpr int den=25;
    Node g{};
    g.fixed[0]=g.fixed[100]=true;
    for(int i=0;i<V;i++) (g.fixed[i]?g.must:g.free).push_back(i);
    int j=0;
    for(int h:{0,1,2,4,5}) {
        auto v=shift({0,0,0},h);
        for(int i=0;i<V;i++) {
            auto x=unpack(i,5);
            x[h%3]-=v[h%3];
            swap(x[0],x[h%3]);
            if(h>=3) x[0]=-x[0];
            maps[8+j][i]=pack(x,5);
        }
        g.steps[j]={0,pack(v,5),8+j};
        j++;
    }
    Table a(1),b(1);
    for(auto& f:a[0]) f.a=scale;
    vector<Int> out{scale};
    for(int t=1;t<=length;t++) {
        for(int r=2;r<=V;r++) {
            Int cap=scale;
            for(int k=V-r;k<t;k++) cap=up(num*cap,den);
            b[0][r]=extend(a,g,r,cap,num,den);
        }
        swap(a,b);
        assert(a[0][2].a>=0);
        out.push_back(a[0][2].a);
    }
    return out;
}

int main(int argc,char** argv) {
    int length=argc>1?stoi(argv[1]):180;
    // For two marked links the current and target arcs may be disjoint.
    // Keep two extra layers so the initial seen set may have size four.
    bool paired_window = argc==5 && string(argv[2])=="--wing";
    bool pairs = paired_window || (argc>2 && string(argv[2])=="--pairs");
    if(pairs) length+=2;
    // WILSON_SHARED_SITES.md also uses a prefix with uncharged closing
    // transitions. In that mode retain the two endpoint anchors.
    bool window = paired_window || (argc==5 && string(argv[2])=="--window");
    int last = window ? stoi(argv[3]) : 2;
    int rate = window ? stoi(argv[4]) : num;
    int unit = window ? 100 : den;
    assert(2<=last && last<=length && 0<rate && rate<=unit);
    build();
    vector<vector<Int>> prefixes;
    if(!window) for(int i=17;i>=3;i--) prefixes.push_back(open_prefix(length,i));
    cerr << graph.size() << " symmetry classes\n";
    int count=int(graph.size());
    Table a(count), b(count);
    vector<Int> raw(count),nr(count);
    for(int j=0;j<count;j++) {
        auto& g=graph[j];
        for(auto s:g.steps) for(auto t:graph[s.to].steps)
            if(t.to==id[0]) raw[j]+=scale/25;
        for(int r=0;r<=V;r++) a[j][r].a=raw[j];
    }
    for(int n=3;n<=length;n++) {
        for(int j=0;j<count;j++) {
            auto& g=graph[j];
            Int sum=0;
            for(auto s:g.steps) sum+=raw[s.to];
            nr[j]=up(sum,5);
            // First row also bounds all other rows by monotonicity under inclusion.
            Int cap=nr[j];
            int low=int(g.must.size());
            for(int r=low;r<=min(V,length+2-n);r++) {
                Int ceil_r=cap;
                // Only the unweighted bound, not the monotonicity bound, can
                // be multiplied by the pigeonhole factor.
                if(r+n-last>V) {
                    ceil_r=nr[j];
                    for(int k=V-r;k<n-last;k++) ceil_r=up(rate*ceil_r,unit);
                    ceil_r=min(ceil_r,cap);
                }
                Plane z{};
                if(n<=last) z.a=nr[j];
                else z=extend(a,g,r,ceil_r,rate,unit);
                if(r==low) {
                    assert(z.a>=0);
                    cap=z.a;
                }
                b[j][r]=z;
            }
        }
        swap(a,b);swap(raw,nr);
        if(pairs) {
            if(n>length-2) break;
            for(int k=0;k<size_arcs;k++) {
                int j=id[k], r=int(graph[j].must.size());
                cout<<a[j][r].a<<(k==size_arcs-1?'\n':' ');
            }
            continue;
        }
        cout<<n;
        for(auto& row:prefixes) cout<<" "<<row[n-2];
        cout<<" "<<*max_element(raw.begin(),raw.end());
        for(int f=0;f<8;f++) {
            int j=id[6*pack({5*(f&1),5*((f>>1)&1),5*(f>>2)},tor)];
            assert(graph[j].must.size()==2);
            cout<<" "<<a[j][2].a;
        }
        cout<<endl;
    }
}
