/* O(2) local sweeps and measurements in the Wave 52 convention. */
#include "wilson_transverse_modes.c"

void orientation_steps(int L,int T,double b,int count,uint64_t seed,G4 *U,double *obs) {
    box_t box;
    box_init(&box,T,L);
    rng_t rng;
    rng_seed(&rng,seed);
    for(int i=0;i<count;i++)box_sweep(&box,2,b,0,&rng,U);
    if(obs!=NULL) {
        double *lin=malloc((size_t)T*TMLIN*3*3*2*sizeof(double));
        tm_measure(&box,2,U,obs,lin);
        free(lin);
    }
    box_free(&box);
}

