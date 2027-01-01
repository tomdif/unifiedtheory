/* Wave 52 follow-up. Reuse only its lattice/group routines and sampler.
   Each transported squared reading is a gauge-invariant scalar.
   Linear readings are emitted only for the two U(1) actions. */
#include "../mass_gap_swarm_20261221/route_f_formal_comp/_wave52_cascade_mirror_kernel.c"
#include <string.h>
#include <stdio.h>

enum { TMREAD = 12, TMLIN = 4 };
static G4 tm_plaquette(const box_t *box, int g, const G4 *U, int s, int j, int k) {
    int sj=box->nbr_p[4*s+j], sk=box->nbr_p[4*s+k];
    return g_mul(g,g_mul(g,U[4*s+j],U[4*sj+k]),
                   g_mul(g,g_inv(g,U[4*sk+j]),g_inv(g,U[4*s+k])));
}
static G4 tm_haar(int g,rng_t *rng) {
    if(g==0) return su2_sample_haar(rng);
    double theta=2*M_PI*rng_uniform(rng);
    if(g==2 && rng_uniform(rng)<0.5) return (G4){0,0,cos(theta),sin(theta)};
    return (G4){cos(theta),sin(theta),0,0};
}

/* Each space-time site is visited in lexicographic order. Transport to
   the root of each time slice by going in x, then y, then z. */
static void tm_measure(const box_t *box, int g, const G4 *U,double *obs,double *lin) {
    int L=box->Ls,T=box->Lt,V=L*L*L;
    double *co=malloc(sizeof(double)*L),*si=malloc(sizeof(double)*L);
    G4 *tree=malloc(sizeof(G4)*V);
    for(int j=0;j<L;j++){co[j]=cos(2*M_PI*j/L);si[j]=sin(2*M_PI*j/L);}
    memset(obs,0,T*TMREAD*sizeof(double));
    memset(lin,0,T*TMLIN*3*3*2*sizeof(double));
    for(int t=0;t<T;t++) {
        double amp[4][3][3][2][3]={0};
        double *o=&obs[t*TMREAD];
        for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++) {
            int p=(x*L+y)*L+z, s=t*V+p, j=(z?3:(y?2:1)), coord[3]={x,y,z};
            int b=box->nbr_m[4*s+j];
            tree[p]=p ? g_mul(g,tree[b-t*V],U[4*b+j]):g_id();
            G4 h=tree[p];
            for(int axis=0;axis<3;axis++) {
                int u=(axis+1)%3, v=(axis+2)%3;
                G4 pla=tm_plaquette(box,g,U,s,u+1,v+1);
                G4 tr=g_mul(g,g_mul(g,h,pla),g_inv(g,h));
                double vec[3]={tr.x,g==0?tr.y:0,g==0?tr.z:0};
                o[0]+=pla.w/(3*V);
                o[1]+=chi_adj(g,pla)/(3*V);
                if(g==2 && (pla.y!=0 || pla.z!=0)) o[2]+=1.0/(3*V);
                for(int dir=0;dir<3;dir++) {
                    int m=axis==dir;
                    double C=co[coord[dir]],S=si[coord[dir]];
                    for(int component=0;component<3;component++) {
                        double A=vec[component];
                        for(int q=0;q<2;q++) {
                            amp[2*q+m][dir][axis][0][component]+=A*C;
                            amp[2*q+m][dir][axis][1][component]+=A*S;
                            A*=2*tr.w;
                        }
                    }
                }
            }
        }
        for(int a=0;a<4;a++) {
            int f=a%2?3:6;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)
                for(int k=0;k<2;k++) {
                    if(g==1 || g==3) lin[(((t*TMLIN+a)*3+i)*3+j)*2+k]=amp[a][i][j][k][0]/sqrt(V);
                    for(int c=0;c<3;c++) {
                        double w=amp[a][i][j][k][c];
                        o[3+a]+=w*w/(V*f);
                    }
                }
        }
        for(int dir=1;dir<=3;dir++)for(int i=0;i<L;i++)for(int j=0;j<L;j++) {
            int x[3]={0,0,0}; x[dir%3]=i;x[(dir+1)%3]=j;
            int s=box_site(L,t,x[0],x[1],x[2]);
            G4 w=g_id();
            for(int k=0;k<L;k++){
                w=g_mul(g,w,U[4*s+dir]);s=box->nbr_p[4*s+dir];
            }
            o[6+dir]+=w.w/(L*L);
            o[10]+=chi_adj(g,w)/(3*L*L);
            if(g==2 && (w.y!=0 || w.z!=0))o[11]+=1.0/(3*L*L);
        }
    }
    free(tree);free(co);free(si);
}

int tm_check(int g,uint64_t seed,double *result) {
    int L=4,T=5;
    box_t b;box_init(&b,T,L);
    rng_t rng;rng_seed(&rng,seed);
    G4 *U=malloc(sizeof(G4)*b.E),*G=malloc(sizeof(G4)*b.N);
    double o[2][5*TMREAD],t[2][5*TMLIN*3*3*2];
    for(int i=0;i<b.E;i++)U[i]=tm_haar(g,&rng);
    for(int i=0;i<b.N;i++)G[i]=tm_haar(g,&rng);
    tm_measure(&b,g,U,o[0],t[0]);
    for(int i=0;i<b.E;i++)U[i]=g_mul(g,g_mul(g,G[i/4],U[i]),g_inv(g,G[b.nbr_p[i]]));
    tm_measure(&b,g,U,o[1],t[1]);
    double mx=0;
    for(int i=0;i<T*TMREAD;i++)mx=fmax(mx,fabs(o[0][i]-o[1][i]));
    for(int i=0;i<T*TMLIN*3*3*2;i++)mx=fmax(mx,fabs(t[0][i]-t[1][i]));
    result[0]=mx;
    /* Plane wave A_y(x) = a cos(2 pi x/L) has xy curl only. At L=4
       both field-strength structures scale as a^2 at small amplitude. */
    double a=0.00001;
    for(int i=0;i<b.E;i++)U[i]=g_id();
    for(int i=0;i<b.N;i++){
        double v=a*cos(2*M_PI*((i/(L*L))%L)/L);
        U[4*i+2]=(G4){cos(v),sin(v),0,0};
    }
    tm_measure(&b,g,U,o[0],t[0]);
    result[1]=o[0][3]/(a*a);result[2]=o[0][4]/(a*a);
    result[3]=o[0][5]/(a*a);result[4]=o[0][6]/(a*a);
    box_free(&b);free(U);free(G);
    return 0;
}

/* Each row stores equal time and lagged products before centering, along
   with the means. Use independent chains for error bars. */
int tm_run(int L,int T,int g,double beta,int start,int burn,int samples,int stride,uint64_t seed,double *sums) {
    box_t b; box_init(&b,T,L);
    rng_t rng;rng_seed(&rng,seed);
    int lags=T/2+1;
    G4 *U=malloc(sizeof(G4)*b.E);
    double *o=malloc(sizeof(double)*TMREAD*T);
    double *lin=malloc(sizeof(double)*T*TMLIN*3*3*2);
    for(int i=0;i<b.E;i++)U[i]=start?tm_haar(g,&rng):g_id();
    for(int i=0;i<burn;i++)box_sweep(&b,g,beta,(g<2)?1:0,&rng,U);
    memset(sums,0,(TMREAD+TMLIN)*(lags+1)*sizeof(double));
    for(int k=0;k<samples;k++) {
        for(int i=0;i<stride;i++)box_sweep(&b,g,beta,(g<2)?1:0,&rng,U);
        tm_measure(&b,g,U,o,lin);
        for(int t=0;t<T;t++) {
            for(int i=0;i<TMREAD;i++)sums[i*(lags+1)]+=o[t*TMREAD+i];
            for(int j=0;j<lags;j++) {
                int u=(t+j)%T;
                for(int i=0;i<TMREAD;i++)sums[i*(lags+1)+1+j]+=o[t*TMREAD+i]*o[u*TMREAD+i];
                if(g==1 || g==3)for(int i=0;i<TMLIN;i++) {
                    double s=0;
                    for(int v=0;v<18;v++)s+=lin[(t*TMLIN+i)*18+v]*lin[(u*TMLIN+i)*18+v];
                    sums[(i+TMREAD)*(lags+1)+1+j]+=s/(i%2?3:6);
                }
            }
        }
    }
    for(int i=0;i<(TMREAD+TMLIN)*(lags+1);i++)sums[i]/=(double)T*samples;
    free(U);free(o);free(lin);box_free(&b);
    return 0;
}
