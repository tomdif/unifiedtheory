// Common graph of oriented arcs and their endpoint constraints.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Int = int64_t;
constexpr Int scale = 1000000000000000LL;
constexpr int V=125, dims=3, tor=10, size_arcs=6000;
constexpr int num=17, den=25;  // repeat penalty 0.68
using Point=array<int,dims>;
using Map=array<int,V>;
using Values=array<Int,V>;
struct Step { int to, vertex, transform; };
struct Node {
    int arc;
    array<Step,5> steps{};
    array<bool,V> fixed{};
    vector<int> must,free;
};
Point unpack(int k,int n) {return {k/(n*n),k/n%n,k%n};}
int pack(Point x,int n) {int k=0;for(int v:x) k=k*n+(n+v%n)%n;return k;}
Point shift(Point x,int d) {x[d%3]+=d<3?1:-1;return x;}
Point act(Point x,int t) {
    if(t&1) swap(x[1],x[2]);
    if(t&2) x[1]=-x[1];
    if(t&4) x[2]=-x[2];
    return x;
}
int move_arc(int k,int t) {
    Point x=act(unpack(k/6,tor),t), h=act(shift({0,0,0},k%6),t);
    for(int i=0;i<3;++i) if(h[i]) return 6*pack(x,tor)+i+(h[i]<0?3:0);
    return -1;
}
Int up(Int x,int d) {return x<=0 ? x/d : (x+d-1)/d;}
array<Map,13> maps;
array<int,size_arcs> id,trans;
vector<Node> graph;
void build() {
    for(int t=0;t<8;t++) for(int i=0;i<V;i++) maps[t][i]=pack(act(unpack(i,5),t),5);
    for(int k=0;k<size_arcs;k++) {
        int a=k;
        for(int t=1;t<8;t++) if(move_arc(k,t)<a) {a=move_arc(k,t);trans[k]=t;}
        if(a==k) {id[k]=int(graph.size());Node x{};x.arc=k;graph.push_back(x);}
        else id[k]=id[a];
        assert(graph[id[k]].arc==move_arc(k,trans[k]));
    }
    for(auto& g:graph) {
        auto x=unpack(g.arc/6,tor);
        int d=g.arc%6;
        for(int v:{0,100,pack(x,5),pack(shift(x,(d+3)%6),5)}) g.fixed[v]=true;
        for(int i=0;i<V;i++) (g.fixed[i]?g.must:g.free).push_back(i);
        int j=0;
        for(int h=0;h<6;h++) if(h!=(d+3)%6) {
            Point y=shift(x,h);
            int z=6*pack(y,tor)+h;
            g.steps[j++]={id[z],pack(y,5),trans[z]};
        }
        assert(j==5);
    }
}

