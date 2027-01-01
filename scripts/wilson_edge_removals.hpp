// Optional extra statistics for the connected routing count.
// Two trial sets of links kept fixed in the link integral. The scores
// choose admissible subsets only. Proof costs use the actual incidences.
static void choices(array<int,28>& A) {
    int list[M], l=0;
    for (int i=0;i<n;++i) if(find(list,list+l,path[i])==list+l)
        list[l++]=path[i];
    const int penalty[2][5]={{0,7500,12700,18500,24200},{0,8600,14600,21700,28600}};
    const int reward[2][5]={{0,0,1525,4297,6940},{0,0,2337,6670,11172}};
    for(int mode=0;mode<2;mode++){
        int cut[M],r=0,base=14+7*mode;
        int h=l;
        for(int j=0;j<3;++j) A[base+j]=A[2+j];
        while(h>0){
            int best=0,idx=-1;
            for(int i=0;i<h;++i){
                int e=list[i],s=-penalty[mode][deg[e]];
                for(int p:faces[e])s+=reward[mode][hits[p]];
                if(s>best){best=s;idx=i;}
            }
            if(idx<0)break;
            int e=list[idx];
            cut[r++]=e;
            swap(list[idx],list[--h]);
            ++A[base+2+deg[e]];
            for(int p:faces[e]){
                int t=hits[p]--;
                assert(t>0&&t<=4);
                if(t>=2)--A[base+t-2];
                if(t>=3)++A[base+t-3];
            }
        }
        for(int i=0;i<r;++i)for(int p:faces[cut[i]])++hits[p];
        int check[5]={};
        for(int i=0;i<h;++i) {
            int e=list[i];
            for(int p:faces[e]){
                int t=hits[p];
                for(int j=0;j<r;++j)for(int q:faces[cut[j]]) t-=(q==p);
                assert(t>=1&&t<=4);
                ++check[t];
            }
        }
        for(int i=2;i<=4;++i)assert(check[i]==A[base+i-2]*i);
    }
}
