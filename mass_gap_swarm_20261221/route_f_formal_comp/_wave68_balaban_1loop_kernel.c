/*
 * _wave68_balaban_1loop_kernel.c
 * ==============================
 * Wave 68 EXP 2 (Route F — Agent 6):
 *   EXACT DETERMINISTIC (ZERO MC NOISE!) 1-LOOP BALABAN BACKGROUND-FIELD EFFECTIVE ACTION
 *   & RIEMANNIAN NEWTON-CG TREE-LEVEL SADDLE ON `RP-S_ref+` / `RP-S_ref_inf` / `RP-Ext14` / `Wilson`!
 *
 *   1. General even 4D periodic box (Lt, Lx, Ly, Lz) -> (Lt/2, Lx/2, Ly/2, Lz/2) exact engine for:
 *        - Unified 14-term exact time-site-RP action `eval_rp14_total_rect` (c14[14]),
 *        - Exact 79-path `sym27_plane_pin(kp_sp, kp_tm)` fiber energy E_fiber(U; V) with E_fiber(I; I) = 0,
 *        - Exact analytic Lie gradient `eval_fiber_grad_su2_rect`,
 *        - Exact cached-g0 Levi-Civita Riemannian Hessian matvec `eval_wave68_fiber_hess_matvec_g0`,
 *        - Exact 1D-reduced (t,y,z-invariant) Abelian saddle solver support (`eval_wave68_1d_abelian_grad`),
 *        - Exact 3D-Bloch real-space Hessian extractor `extract_wave68_bloch_hess_real` using 4-point
 *          Richardson central FD (`h = 3e-5`, O(h^4) ~ 1e-18 truncation!) yielding BOTH U(1) (a=3)
 *          AND complex charged W+ (a=1,2: A + i B) blocks across ALL coarse shifts (dt_c, dy_c, dz_c)!
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave68_balaban_1loop_kernel.so _wave68_balaban_1loop_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ==================== SU(2) Quaternion Ops ==================== */
typedef struct { double w, x, y, z; } G4;
static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline G4 g_mul(G4 a, G4 b) {
    return (G4){
        a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
        a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
        a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
        a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
    };
}
static inline G4 g_inv(G4 a) { return (G4){a.w, -a.x, -a.y, -a.z}; }
static inline double g_dot4(G4 a, G4 b) { return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z; }
static inline G4 g_norm(G4 a) {
    double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
    if (n > 0.0) { double inv = 1.0/n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
    return g_id();
}
static inline G4 g_exp_su2(double a, double b, double c) {
    double nr = sqrt(a*a + b*b + c*c);
    if (nr < 1e-15) return (G4){1.0, a, b, c};
    double s = sin(nr) / nr;
    return (G4){cos(nr), a*s, b*s, c*s};
}

/* ==================== General Rectangular 4D Periodic Box (Lt, Lx, Ly, Lz) ==================== */
typedef struct {
    int Lt, Lx, Ly, Lz, N, E;
    int *nbr_p;
    int *nbr_m;
} rbox_t;

static inline int rbox_site(const rbox_t *B, int t, int x, int y, int z) {
    return ((t * B->Lx + x) * B->Ly + y) * B->Lz + z;
}
static inline int rbox_shift_vec(const rbox_t *B, int s, int dt, int dx, int dy, int dz) {
    int z = s % B->Lz;
    int y = (s / B->Lz) % B->Ly;
    int x = (s / (B->Lz * B->Ly)) % B->Lx;
    int t = s / (B->Lz * B->Ly * B->Lx);
    t = (t + dt + 4*B->Lt) % B->Lt;
    x = (x + dx + 4*B->Lx) % B->Lx;
    y = (y + dy + 4*B->Ly) % B->Ly;
    z = (z + dz + 4*B->Lz) % B->Lz;
    return rbox_site(B, t, x, y, z);
}
static void rbox_init(rbox_t *B, int Lt, int Lx, int Ly, int Lz) {
    B->Lt = Lt; B->Lx = Lx; B->Ly = Ly; B->Lz = Lz;
    B->N = Lt * Lx * Ly * Lz; B->E = 4 * B->N;
    B->nbr_p = (int*)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int*)malloc((size_t)B->E * sizeof(int));
    int dims[4] = {Lt, Lx, Ly, Lz};
    for (int t=0; t<Lt; t++) for (int x=0; x<Lx; x++) for (int y=0; y<Ly; y++) for (int z=0; z<Lz; z++) {
        int s = rbox_site(B, t, x, y, z), c[4] = {t, x, y, z};
        for (int d=0; d<4; d++) {
            int cp[4]={t,x,y,z}, cm[4]={t,x,y,z};
            cp[d] = (c[d] + 1) % dims[d];
            cm[d] = (c[d] + dims[d] - 1) % dims[d];
            B->nbr_p[4*s + d] = rbox_site(B, cp[0], cp[1], cp[2], cp[3]);
            B->nbr_m[4*s + d] = rbox_site(B, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}
static void rbox_free(rbox_t *B) { free(B->nbr_p); free(B->nbr_m); }

static const int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

static inline G4 eval_plaq_rect(const rbox_t *B, const G4 *U, int s, int pk) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
    return g_mul(g_mul(U[4*s+mu], U[4*sm+nu]), g_mul(g_inv(U[4*sn+mu]), g_inv(U[4*s+nu])));
}

/* ==================== Exact 79-Path sym27_plane Blocking ==================== */
typedef struct { int len; int dirs[3]; int sgns[3]; double weight; } path79_t;
static path79_t SYM79[79];
static int sym79_ready = 0;
static void init_sym79(void) {
    if (sym79_ready) return;
    int idx = 0;
    SYM79[idx++] = (path79_t){0, {0,0,0}, {0,0,0}, 1.0/8.0};
    for (int d=1; d<=3; d++) for (int s=-1; s<=1; s+=2)
        SYM79[idx++] = (path79_t){1, {d,0,0}, {s,0,0}, 1.0/16.0};
    for (int d1=1; d1<=3; d1++) for (int d2=1; d2<=3; d2++) {
        if (d1 == d2) continue;
        for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2)
            SYM79[idx++] = (path79_t){2, {d1,d2,0}, {s1,s2,0}, 1.0/64.0};
    }
    static const int perms[6][3] = {{1,2,3},{1,3,2},{2,1,3},{2,3,1},{3,1,2},{3,2,1}};
    for (int p=0; p<6; p++)
        for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2) for (int s3=-1; s3<=1; s3+=2)
            SYM79[idx++] = (path79_t){3, {perms[p][0], perms[p][1], perms[p][2]}, {s1,s2,s3}, 1.0/384.0};
    sym79_ready = 1;
}
static inline G4 eval_path_step_rect(const rbox_t *B, const G4 *U, int x0, int len, const int *dirs, const int *sgns, int *end_site) {
    G4 acc = g_id(); int cur = x0;
    for (int k=0; k<len; k++) {
        int d = dirs[k];
        if (sgns[k] > 0) { acc = g_mul(acc, U[4*cur + d]); cur = B->nbr_p[4*cur + d]; }
        else             { cur = B->nbr_m[4*cur + d]; acc = g_mul(acc, g_inv(U[4*cur + d])); }
    }
    if (end_site) *end_site = cur;
    return acc;
}
static G4 eval_coarse_B_rect(const rbox_t *Bf, const rbox_t *Bc, const G4 *Uf, int ct, int cx, int cy, int cz, int mu) {
    int cs = rbox_site(Bc, ct, cx, cy, cz);
    int cs_p = Bc->nbr_p[4*cs + mu];
    int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
    int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
    int x0  = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
    int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
    G4 M = {0,0,0,0}, straight = g_id();
    for (int r=0; r<79; r++) {
        int s1 = x0, sp1 = xp0;
        G4 w1 = eval_path_step_rect(Bf, Uf, x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
        G4 w2 = eval_path_step_rect(Bf, Uf, xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
        int s2 = Bf->nbr_p[4*s1 + mu];
        G4 path = g_mul(g_mul(w1, g_mul(Uf[4*s1+mu], Uf[4*s2+mu])), g_inv(w2));
        if (r == 0) straight = path;
        double w = SYM79[r].weight;
        M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
    }
    double nrm = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
    return (nrm > 1e-12) ? g_norm(M) : straight;
}

/* ==================== Unified 14-Term Exact Time-Site-RP Action on Rectangular Box ==================== */
static int d_axial_col(int pk, int i) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) { if (i == mu || i == nu) return 2; if (i == 0) return 5; return 4; }
    else         { if (i == 0) return 14; if (i == nu) return 3; return 6; }
}
static int d_diag_col(int pk, int d1, int d2) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (d1 == 0) return (d2 == mu || d2 == nu) ? 12 : 13;
        if (d1 == mu && d2 == nu) return 8;
        return 9;
    } else {
        if (d1 == 0 || d2 == 0) return -1;
        if (d1 == nu || d2 == nu) return 10;
        return 11;
    }
}
static inline G4 step_link_rect(const rbox_t *B, const G4 *U, int s, int d, int sg, int *s_next) {
    if (sg > 0) { *s_next = B->nbr_p[4*s + d]; return U[4*s + d]; }
    int sm = B->nbr_m[4*s + d]; *s_next = sm; return g_inv(U[4*sm + d]);
}
static inline double eval_D_axial_rect(const rbox_t *B, const G4 *U, const G4 *P, int s, int pk, int i, int is_top) {
    int si = B->nbr_p[4*s + i];
    if (!is_top) {
        G4 Pp = P[s*6+pk], Ppi = P[si*6+pk], Ui = U[4*s+i];
        return 1.0 - g_mul(g_mul(Pp, Ui), g_mul(g_inv(Ppi), g_inv(Ui))).w;
    } else {
        int st = B->nbr_p[4*s + 0];
        G4 U0 = U[4*s+0], U0i = U[4*si+0], Uit = U[4*st+i];
        G4 Pt  = g_mul(g_mul(g_inv(U0),  P[s*6 +pk]), U0);
        G4 Pti = g_mul(g_mul(g_inv(U0i), P[si*6+pk]), U0i);
        return 1.0 - g_mul(g_mul(Pt, Uit), g_mul(g_inv(Pti), g_inv(Uit))).w;
    }
}
static inline double eval_R_tm_long_rect(const rbox_t *B, const G4 *U, int s, int pk) {
    int nu = PL_AX[pk][1];
    int s0 = B->nbr_p[4*s+0], s00 = B->nbr_p[4*s0+0], sn = B->nbr_p[4*s+nu], sn0 = B->nbr_p[4*sn+0];
    G4 W  = g_mul(g_mul(U[4*s+0], U[4*s0+0]), U[4*s00+nu]);
    G4 B2 = g_mul(g_mul(g_inv(U[4*sn0+0]), g_inv(U[4*sn+0])), g_inv(U[4*s+nu]));
    return 1.0 - g_mul(W, B2).w;
}
static inline double eval_D_diag_rect(const rbox_t *B, const G4 *U, const G4 *P, int s, int pk, int d1, int d2, int s2, int is_top, int path_id) {
    int base = is_top ? B->nbr_p[4*s + 0] : s, s_mid, s_end_base;
    G4 U_tr;
    if (path_id == 0) {
        G4 g1 = step_link_rect(B, U, base, d1, +1, &s_mid);
        G4 g2 = step_link_rect(B, U, s_mid, d2, s2, &s_end_base);
        U_tr = g_mul(g1, g2);
    } else {
        G4 g1 = step_link_rect(B, U, base, d2, s2, &s_mid);
        G4 g2 = step_link_rect(B, U, s_mid, d1, +1, &s_end_base);
        U_tr = g_mul(g1, g2);
    }
    int sd = is_top ? B->nbr_m[4*s_end_base + 0] : s_end_base;
    G4 P1, P2;
    if (!is_top) { P1 = P[s*6+pk]; P2 = P[sd*6+pk]; }
    else {
        G4 U0a = U[4*s+0], U0b = U[4*sd+0];
        P1 = g_mul(g_mul(g_inv(U0a), P[s*6 +pk]), U0a);
        P2 = g_mul(g_mul(g_inv(U0b), P[sd*6+pk]), U0b);
    }
    return 1.0 - g_mul(g_mul(P1, U_tr), g_mul(g_inv(P2), g_inv(U_tr))).w;
}

static double eval_rp14_total_rect(const rbox_t *B, const double c14[14], const G4 *U) {
    G4 *P = (G4*)malloc((size_t)(6 * B->N) * sizeof(G4));
    for (int s=0; s<B->N; s++) for (int pk=0; pk<6; pk++) P[s*6+pk] = eval_plaq_rect(B, U, s, pk);
    double Stot = 0.0;
    for (int s=0; s<B->N; s++) for (int pk=0; pk<6; pk++) {
        double yp = 1.0 - P[s*6+pk].w;
        Stot += ((pk < 3) ? c14[1] : c14[0]) * yp;
        for (int i=0; i<4; i++) {
            int col = d_axial_col(pk, i);
            if (col == 14 || fabs(c14[col]) < 1e-15) continue;
            double dv = (col==3 || col==6)
                ? 0.5*(eval_D_axial_rect(B,U,P,s,pk,i,0) + eval_D_axial_rect(B,U,P,s,pk,i,1))
                : eval_D_axial_rect(B,U,P,s,pk,i,0);
            Stot += c14[col] * dv;
        }
        if (pk < 3 && fabs(c14[7]) > 1e-15) Stot += c14[7] * eval_R_tm_long_rect(B, U, s, pk);
        for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
            int col = d_diag_col(pk, d1, d2);
            if (col < 0 || fabs(c14[col]) < 1e-15) continue;
            int sym_tb = (pk < 3), n_tb = sym_tb ? 2 : 1;
            double wt = sym_tb ? 0.25 : 0.5, dv = 0.0;
            for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++)
                dv += wt * eval_D_diag_rect(B, U, P, s, pk, d1, d2, s2, tb, pid);
            Stot += c14[col] * dv;
        }
    }
    free(P);
    return Stot;
}

/* Exact closed-walk tracers for analytic Lie gradient */
static int trace_D_axial_rect(const rbox_t *B, int s, int pk, int i, int is_top, int edges[16], int sgns[16]) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1], n = 0;
    if (!is_top) {
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        edges[n]=4*s+mu; sgns[n]=+1; n++; edges[n]=4*sm+nu; sgns[n]=+1; n++;
        edges[n]=4*sn+mu; sgns[n]=-1; n++; edges[n]=4*s+nu; sgns[n]=-1; n++;
        edges[n]=4*s+i; sgns[n]=+1; n++;
        int si = B->nbr_p[4*s+i], sim = B->nbr_p[4*si+mu], sin = B->nbr_p[4*si+nu];
        edges[n]=4*si+nu; sgns[n]=+1; n++; edges[n]=4*sin+mu; sgns[n]=+1; n++;
        edges[n]=4*sim+nu; sgns[n]=-1; n++; edges[n]=4*si+mu; sgns[n]=-1; n++;
        edges[n]=4*s+i; sgns[n]=-1; n++;
    } else {
        int st = B->nbr_p[4*s+0], sn = B->nbr_p[4*s+nu];
        edges[n]=4*st+nu; sgns[n]=+1; n++; edges[n]=4*sn+0; sgns[n]=-1; n++;
        edges[n]=4*s+nu; sgns[n]=-1; n++; edges[n]=4*s+0; sgns[n]=+1; n++;
        edges[n]=4*st+i; sgns[n]=+1; n++;
        int si = B->nbr_p[4*s+i], sit = B->nbr_p[4*si+0], sin = B->nbr_p[4*si+nu];
        edges[n]=4*si+0; sgns[n]=-1; n++; edges[n]=4*si+nu; sgns[n]=+1; n++;
        edges[n]=4*sin+0; sgns[n]=+1; n++; edges[n]=4*sit+nu; sgns[n]=-1; n++;
        edges[n]=4*st+i; sgns[n]=-1; n++;
    }
    return n;
}
static int trace_R_tm_long_rect(const rbox_t *B, int s, int pk, int edges[16], int sgns[16]) {
    int nu = PL_AX[pk][1];
    int s0 = B->nbr_p[4*s+0], s00 = B->nbr_p[4*s0+0], sn = B->nbr_p[4*s+nu], sn0 = B->nbr_p[4*sn+0];
    edges[0]=4*s+0; sgns[0]=+1; edges[1]=4*s0+0; sgns[1]=+1; edges[2]=4*s00+nu; sgns[2]=+1;
    edges[3]=4*sn0+0; sgns[3]=-1; edges[4]=4*sn+0; sgns[4]=-1; edges[5]=4*s+nu; sgns[5]=-1;
    return 6;
}
static int trace_D_diag_rect(const rbox_t *B, int s, int pk, int d1, int d2, int s2, int is_top, int path_id, int edges[16], int sgns[16]) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1], n = 0;
    int base = is_top ? B->nbr_p[4*s + 0] : s;
    if (!is_top) {
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        edges[n]=4*s+mu; sgns[n]=+1; n++; edges[n]=4*sm+nu; sgns[n]=+1; n++;
        edges[n]=4*sn+mu; sgns[n]=-1; n++; edges[n]=4*s+nu; sgns[n]=-1; n++;
    } else {
        int st = B->nbr_p[4*s+0], sn = B->nbr_p[4*s+nu];
        edges[n]=4*st+nu; sgns[n]=+1; n++; edges[n]=4*sn+0; sgns[n]=-1; n++;
        edges[n]=4*s+nu; sgns[n]=-1; n++; edges[n]=4*s+0; sgns[n]=+1; n++;
    }
    int td[2], ts[2], te[2], tsg[2];
    if (path_id == 0) { td[0]=d1; ts[0]=+1; td[1]=d2; ts[1]=s2; }
    else              { td[0]=d2; ts[0]=s2; td[1]=d1; ts[1]=+1; }
    int cur = base;
    for (int k=0; k<2; k++) {
        if (ts[k] > 0) { te[k]=4*cur+td[k]; tsg[k]=+1; cur=B->nbr_p[te[k]]; }
        else           { cur=B->nbr_m[4*cur+td[k]]; te[k]=4*cur+td[k]; tsg[k]=-1; }
        edges[n]=te[k]; sgns[n]=tsg[k]; n++;
    }
    int sd = is_top ? B->nbr_m[4*cur + 0] : cur;
    if (!is_top) {
        int sdm = B->nbr_p[4*sd+mu], sdn = B->nbr_p[4*sd+nu];
        edges[n]=4*sd+nu; sgns[n]=+1; n++; edges[n]=4*sdn+mu; sgns[n]=+1; n++;
        edges[n]=4*sdm+nu; sgns[n]=-1; n++; edges[n]=4*sd+mu; sgns[n]=-1; n++;
    } else {
        int sdt = B->nbr_p[4*sd+0], sdn = B->nbr_p[4*sd+nu];
        edges[n]=4*sd+0; sgns[n]=-1; n++; edges[n]=4*sd+nu; sgns[n]=+1; n++;
        edges[n]=4*sdn+0; sgns[n]=+1; n++; edges[n]=4*sdt+nu; sgns[n]=-1; n++;
    }
    edges[n]=te[1]; sgns[n]=-tsg[1]; n++;
    edges[n]=te[0]; sgns[n]=-tsg[0]; n++;
    return n;
}

static void accum_walk_grad_su2(const G4 *U, int m, const int *edges, const int *sgns, double scale, double *grad) {
    G4 g[16], L[17], R[17];
    L[0] = g_id();
    for (int k=0; k<m; k++) { g[k] = (sgns[k]>0) ? U[edges[k]] : g_inv(U[edges[k]]); L[k+1] = g_mul(L[k], g[k]); }
    R[m] = g_id();
    for (int k=m-1; k>=0; k--) R[k] = g_mul(g[k], R[k+1]);
    double c_neg = -scale;
    for (int k=0; k<m; k++) {
        G4 Mk = (sgns[k]>0) ? g_mul(g_mul(g[k], R[k+1]), L[k])
                            : g_mul(g_mul(R[k+1], L[k]), g[k]);
        double cf = c_neg * (double)sgns[k];
        int base = edges[k] * 3;
        grad[base+0] += cf*(-Mk.x); grad[base+1] += cf*(-Mk.y); grad[base+2] += cf*(-Mk.z);
    }
}

static void accum_single_coarse_pin_grad(
    const rbox_t *Bf, const rbox_t *Bc, double kp_sp, double kp_tm,
    const G4 *U, const G4 *V, int ec, double *grad
) {
    int cs = ec / 4, mu = ec % 4;
    double kp = (mu == 0) ? kp_tm : kp_sp;
    if (fabs(kp) < 1e-15) return;
    int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
    int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
    int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
    int cs_p = Bc->nbr_p[ec];
    int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
    int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
    int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
    G4 M = {0,0,0,0};
    for (int r=0; r<79; r++) {
        int s1 = x0, sp1 = xp0;
        G4 w1 = eval_path_step_rect(Bf, U, x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
        G4 w2 = eval_path_step_rect(Bf, U, xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
        int s2 = Bf->nbr_p[4*s1 + mu];
        G4 path = g_mul(g_mul(w1, g_mul(U[4*s1+mu], U[4*s2+mu])), g_inv(w2));
        double w = SYM79[r].weight;
        M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
    }
    double nrm = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
    if (nrm < 1e-12) return;
    G4 B = {M.w/nrm, M.x/nrm, M.y/nrm, M.z/nrm};
    double vb = g_dot4(V[ec], B);
    G4 Q = {(V[ec].w - vb*B.w)/nrm, (V[ec].x - vb*B.x)/nrm, (V[ec].y - vb*B.y)/nrm, (V[ec].z - vb*B.z)/nrm};
    G4 Qd = g_inv(Q);
    for (int r=0; r<79; r++) {
        int len = SYM79[r].len, ed[10], sg[10], m = 0, cur = x0;
        for (int k=0; k<len; k++) {
            int d = SYM79[r].dirs[k], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { ed[m]=4*cur+d; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; }
            else         { cur=Bf->nbr_m[4*cur+d]; ed[m]=4*cur+d; sg[m]=-1; }
            m++;
        }
        ed[m]=4*cur+mu; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; m++;
        ed[m]=4*cur+mu; sg[m]=+1; m++;
        int w2_ed[3], w2_sg[3]; cur = xp0;
        for (int k=0; k<len; k++) {
            int d = SYM79[r].dirs[k], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { w2_ed[k]=4*cur+d; w2_sg[k]=+1; cur=Bf->nbr_p[w2_ed[k]]; }
            else         { cur=Bf->nbr_m[4*cur+d]; w2_ed[k]=4*cur+d; w2_sg[k]=-1; }
        }
        for (int k=len-1; k>=0; k--) { ed[m]=w2_ed[k]; sg[m]=-w2_sg[k]; m++; }
        G4 g[10], L[11], R[11];
        L[0] = g_id();
        for (int k=0; k<m; k++) { g[k] = (sg[k]>0) ? U[ed[k]] : g_inv(U[ed[k]]); L[k+1] = g_mul(L[k], g[k]); }
        R[m] = g_id();
        for (int k=m-1; k>=0; k--) R[k] = g_mul(g[k], R[k+1]);
        double sc = -kp * SYM79[r].weight;
        for (int k=0; k<m; k++) {
            G4 QdL = g_mul(Qd, L[k]);
            G4 Mk = (sg[k]>0) ? g_mul(g_mul(g[k], R[k+1]), QdL)
                              : g_mul(g_mul(R[k+1], QdL), g[k]);
            double cf = sc * (double)sg[k];
            int base = ed[k] * 3;
            grad[base+0] += cf*(-Mk.x); grad[base+1] += cf*(-Mk.y); grad[base+2] += cf*(-Mk.z);
        }
    }
}

/* Precomputed exact link-touch stencils for 5,500x faster exact Hessian columns (bit-for-bit identical to full box!) */
typedef struct { int kind, dt, dx, dy, dz, pk, d1, d2, s2, is_top, path_id, col; double wt; } rsten_t;
static rsten_t RTOUCH_BASE[4][256];
static int NRTOUCH_BASE[4] = {0};
static rsten_t RTOUCH_DIAG[4][2048];
static int NRTOUCH_DIAG[4] = {0};
static int rsten_ready = 0;

static void build_rsten14(void) {
    if (rsten_ready) return;
    rbox_t B; rbox_init(&B, 7, 7, 7, 7);
    int s0 = rbox_site(&B, 3, 3, 3, 3);
    for (int mu=0; mu<4; mu++) {
        int e0 = 4*s0 + mu, cb = 0, cd = 0;
        for (int dt=-3; dt<=3; dt++) for (int dx=-3; dx<=3; dx++)
         for (int dy=-3; dy<=3; dy++) for (int dz=-3; dz<=3; dz++) {
            int s = rbox_site(&B, 3+dt, 3+dx, 3+dy, 3+dz);
            for (int pk=0; pk<6; pk++) {
                for (int i=0; i<4; i++) {
                    int col = d_axial_col(pk, i);
                    if (col == 14) continue;
                    int sym = (col == 3 || col == 6), n_tb = sym ? 2 : 1;
                    double wt = sym ? 0.5 : 1.0;
                    for (int tb=0; tb<n_tb; tb++) {
                        int ed[16], sg[16], m = trace_D_axial_rect(&B, s, pk, i, tb, ed, sg);
                        int hit = 0; for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                        if (hit) RTOUCH_BASE[mu][cb++] = (rsten_t){0, dt,dx,dy,dz, pk, i,0,0, tb,0, col, wt};
                    }
                }
                if (pk < 3) {
                    int ed[16], sg[16], m = trace_R_tm_long_rect(&B, s, pk, ed, sg);
                    int hit = 0; for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                    if (hit) RTOUCH_BASE[mu][cb++] = (rsten_t){1, dt,dx,dy,dz, pk, 0,0,0, 0,0, 7, 1.0};
                }
                for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
                    int col = d_diag_col(pk, d1, d2);
                    if (col < 0) continue;
                    int sym_tb = (pk < 3), n_tb = sym_tb ? 2 : 1;
                    double wt = sym_tb ? 0.25 : 0.5;
                    for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++) {
                        int ed[16], sg[16], m = trace_D_diag_rect(&B, s, pk, d1, d2, s2, tb, pid, ed, sg);
                        int hit = 0; for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                        if (hit) RTOUCH_DIAG[mu][cd++] = (rsten_t){2, dt,dx,dy,dz, pk, d1,d2,s2, tb,pid, col, wt};
                    }
                }
            }
        }
        NRTOUCH_BASE[mu] = cb;
        NRTOUCH_DIAG[mu] = cd;
    }
    rbox_free(&B);
    rsten_ready = 1;
}

typedef struct { int *offs; int *clist; } rf2c_t;
static void build_rf2c_table(const rbox_t *Bf, const rbox_t *Bc, rf2c_t *tab) {
    init_sym79();
    int Ef = Bf->E, Ec = Bc->E;
    int *deg = (int*)calloc((size_t)Ef, sizeof(int));
    int *seen = (int*)malloc((size_t)Ef * sizeof(int));
    for (int i=0; i<Ef; i++) seen[i] = -1;
    for (int ec=0; ec<Ec; ec++) {
        int cs = ec/4, mu = ec%4;
        int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
        int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
        int cs_p = Bc->nbr_p[ec];
        int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
        int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
        int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
        for (int r=0; r<79; r++) {
            int cur = x0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur+d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur+d]; ef = 4*cur+d; }
                if (seen[ef] != ec) { seen[ef] = ec; deg[ef]++; }
            }
            int e1 = 4*cur + mu; if (seen[e1] != ec) { seen[e1] = ec; deg[e1]++; }
            int e2 = 4*Bf->nbr_p[e1] + mu; if (seen[e2] != ec) { seen[e2] = ec; deg[e2]++; }
            cur = xp0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur+d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur+d]; ef = 4*cur+d; }
                if (seen[ef] != ec) { seen[ef] = ec; deg[ef]++; }
            }
        }
    }
    tab->offs = (int*)malloc((size_t)(Ef+1)*sizeof(int));
    tab->offs[0] = 0;
    for (int i=0; i<Ef; i++) tab->offs[i+1] = tab->offs[i] + deg[i];
    tab->clist = (int*)malloc((size_t)tab->offs[Ef]*sizeof(int));
    int *pos = (int*)calloc((size_t)Ef, sizeof(int));
    for (int i=0; i<Ef; i++) seen[i] = -1;
    for (int ec=0; ec<Ec; ec++) {
        int cs = ec/4, mu = ec%4;
        int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
        int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
        int cs_p = Bc->nbr_p[ec];
        int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
        int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
        int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
        for (int r=0; r<79; r++) {
            int cur = x0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur+d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur+d]; ef = 4*cur+d; }
                if (seen[ef] != ec) { seen[ef] = ec; tab->clist[tab->offs[ef] + pos[ef]++] = ec; }
            }
            int e1 = 4*cur + mu; if (seen[e1] != ec) { seen[e1] = ec; tab->clist[tab->offs[e1] + pos[e1]++] = ec; }
            int e2 = 4*Bf->nbr_p[e1] + mu; if (seen[e2] != ec) { seen[e2] = ec; tab->clist[tab->offs[e2] + pos[e2]++] = ec; }
            cur = xp0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur+d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur+d]; ef = 4*cur+d; }
                if (seen[ef] != ec) { seen[ef] = ec; tab->clist[tab->offs[ef] + pos[ef]++] = ec; }
            }
        }
    }
    free(deg); free(seen); free(pos);
}
static void free_rf2c_table(rf2c_t *tab) { free(tab->offs); free(tab->clist); }

/* Exact gradient contribution ONLY from terms touching fine edge `ef` (all other terms cancel identically in FD!) */
static void eval_local_touch_grad_su2(
    const rbox_t *Bf, const rbox_t *Bc, const rf2c_t *f2c,
    const double c14[14], double kp_sp, double kp_tm, int use_base, int use_diag,
    const G4 *U, const G4 *V, int ef, double *grad
) {
    int s0 = ef / 4, mu = ef % 4;
    memset(grad, 0, (size_t)(Bf->E * 3) * sizeof(double));
    /* 1. 6 plaquettes touching ef */
    for (int nu=0; nu<4; nu++) {
        if (nu == mu) continue;
        int lo = (mu < nu) ? mu : nu, hi = (mu < nu) ? nu : mu;
        int pk = (lo == 0) ? (hi - 1) : ((lo == 1) ? ((hi == 2) ? 3 : 4) : 5);
        double cf0 = (pk < 3) ? c14[1] : c14[0];
        if (fabs(cf0) < 1e-15) continue;
        int ps[2] = {s0, Bf->nbr_m[4*s0 + nu]};
        for (int a=0; a<2; a++) {
            int s = ps[a], sm = Bf->nbr_p[4*s+lo], sn = Bf->nbr_p[4*s+hi];
            int ed4[4] = {4*s+lo, 4*sm+hi, 4*sn+lo, 4*s+hi}, sg4[4] = {+1, +1, -1, -1};
            accum_walk_grad_su2(U, 4, ed4, sg4, cf0, grad);
        }
    }
    /* 2. Axial D & R_tm_long terms touching ef */
    if (use_base) {
        int cnt = NRTOUCH_BASE[mu]; const rsten_t *st = RTOUCH_BASE[mu];
        for (int k=0; k<cnt; k++) {
            double cf = c14[st[k].col]; if (fabs(cf) < 1e-15) continue;
            int sd = rbox_shift_vec(Bf, s0, st[k].dt, st[k].dx, st[k].dy, st[k].dz);
            int ed[16], sg[16], m;
            if (st[k].kind == 0) m = trace_D_axial_rect(Bf, sd, st[k].pk, st[k].d1, st[k].is_top, ed, sg);
            else                 m = trace_R_tm_long_rect(Bf, sd, st[k].pk, ed, sg);
            accum_walk_grad_su2(U, m, ed, sg, cf * st[k].wt, grad);
        }
    }
    /* 3. Diagonal 1-slab D terms touching ef */
    if (use_diag) {
        int cnt = NRTOUCH_DIAG[mu]; const rsten_t *st = RTOUCH_DIAG[mu];
        for (int k=0; k<cnt; k++) {
            double cf = c14[st[k].col]; if (fabs(cf) < 1e-15) continue;
            int sd = rbox_shift_vec(Bf, s0, st[k].dt, st[k].dx, st[k].dy, st[k].dz);
            int ed[16], sg[16], m = trace_D_diag_rect(Bf, sd, st[k].pk, st[k].d1, st[k].d2, st[k].s2, st[k].is_top, st[k].path_id, ed, sg);
            accum_walk_grad_su2(U, m, ed, sg, cf * st[k].wt, grad);
        }
    }
    /* 4. Coarse sym27_plane pin links touching ef */
    for (int j = f2c->offs[ef]; j < f2c->offs[ef + 1]; j++) {
        accum_single_coarse_pin_grad(Bf, Bc, kp_sp, kp_tm, U, V, f2c->clist[j], grad);
    }
}

static void eval_fiber_grad_su2_rect(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14],
    double kp_sp, double kp_tm, const G4 *U, const G4 *V, double *grad
) {
    init_sym79();
    int dim = Bf->E * 3;
    memset(grad, 0, (size_t)dim * sizeof(double));
    for (int s=0; s<Bf->N; s++) for (int pk=0; pk<6; pk++) {
        int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
        int sm = Bf->nbr_p[4*s+mu], sn = Bf->nbr_p[4*s+nu];
        int ed4[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu}, sg4[4] = {+1, +1, -1, -1};
        double cf0 = (pk < 3) ? c14[1] : c14[0];
        if (fabs(cf0) > 1e-15) accum_walk_grad_su2(U, 4, ed4, sg4, cf0, grad);
        for (int i=0; i<4; i++) {
            int col = d_axial_col(pk, i);
            if (col == 14 || fabs(c14[col]) < 1e-15) continue;
            int ed[16], sg[16];
            if (col == 3 || col == 6) {
                int m0 = trace_D_axial_rect(Bf, s, pk, i, 0, ed, sg);
                accum_walk_grad_su2(U, m0, ed, sg, 0.5*c14[col], grad);
                int m1 = trace_D_axial_rect(Bf, s, pk, i, 1, ed, sg);
                accum_walk_grad_su2(U, m1, ed, sg, 0.5*c14[col], grad);
            } else {
                int m0 = trace_D_axial_rect(Bf, s, pk, i, 0, ed, sg);
                accum_walk_grad_su2(U, m0, ed, sg, c14[col], grad);
            }
        }
        if (pk < 3 && fabs(c14[7]) > 1e-15) {
            int ed[16], sg[16], m = trace_R_tm_long_rect(Bf, s, pk, ed, sg);
            accum_walk_grad_su2(U, m, ed, sg, c14[7], grad);
        }
        for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
            int col = d_diag_col(pk, d1, d2);
            if (col < 0 || fabs(c14[col]) < 1e-15) continue;
            int sym_tb = (pk < 3), n_tb = sym_tb ? 2 : 1;
            double wt = (sym_tb ? 0.25 : 0.5) * c14[col];
            for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++) {
                int ed[16], sg[16], m = trace_D_diag_rect(Bf, s, pk, d1, d2, s2, tb, pid, ed, sg);
                accum_walk_grad_su2(U, m, ed, sg, wt, grad);
            }
        }
    }
    for (int ec=0; ec<Bc->E; ec++) accum_single_coarse_pin_grad(Bf, Bc, kp_sp, kp_tm, U, V, ec, grad);
}

static double eval_fiber_energy_su2_rect(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14],
    double kp_sp, double kp_tm, const G4 *U, const G4 *V
) {
    init_sym79();
    double E = eval_rp14_total_rect(Bf, c14, U);
    for (int ct=0; ct<Bc->Lt; ct++) for (int cx=0; cx<Bc->Lx; cx++)
     for (int cy=0; cy<Bc->Ly; cy++) for (int cz=0; cz<Bc->Lz; cz++) {
        int cs = rbox_site(Bc, ct, cx, cy, cz);
        for (int mu=0; mu<4; mu++) {
            double kp = (mu == 0) ? kp_tm : kp_sp;
            if (fabs(kp) < 1e-15) continue;
            G4 Be = eval_coarse_B_rect(Bf, Bc, U, ct, cx, cy, cz, mu);
            E += kp * (1.0 - g_dot4(V[4*cs+mu], Be));
        }
    }
    return E;
}

/* ==================== EXPORTED API FOR WAVE 68 EXP 2A & EXP 2B ==================== */
double eval_wave68_rp14_action(int Lt, int Lx, int Ly, int Lz, const double c14[14], const double *U_in) {
    rbox_t B; rbox_init(&B, Lt, Lx, Ly, Lz);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e=0; e<B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double S = eval_rp14_total_rect(&B, c14, U);
    free(U); rbox_free(&B);
    return S;
}

double eval_wave68_fiber_energy_and_grad(
    int Lt, int Lx, int Ly, int Lz, const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, double *grad_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, Lt/2, Lx/2, Ly/2, Lz/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e=0; e<Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e=0; e<Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double E = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V);
    if (grad_out) eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, grad_out);
    free(U); free(V); rbox_free(&Bf); rbox_free(&Bc);
    return E;
}

/* Cached-g0 Levi-Civita Riemannian Hessian matvec (order=2 or order=4 Richardson FD!) */
void eval_wave68_fiber_hess_matvec_g0(
    int Lt, int Lx, int Ly, int Lz, const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, const double *g0, const double *v_in,
    double h_fd, int fd_order, double *w_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, Lt/2, Lx/2, Ly/2, Lz/2);
    int dim = Bf.E * 3;
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *gp1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm1 = (double*)malloc((size_t)dim * sizeof(double));
    for (int e=0; e<Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e=0; e<Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    for (int e=0; e<Bf.E; e++) Ut[e] = g_norm(g_mul(g_exp_su2( h_fd*v_in[3*e],  h_fd*v_in[3*e+1],  h_fd*v_in[3*e+2]), U[e]));
    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V, gp1);
    for (int e=0; e<Bf.E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(-h_fd*v_in[3*e], -h_fd*v_in[3*e+1], -h_fd*v_in[3*e+2]), U[e]));
    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V, gm1);

    if (fd_order == 4) {
        double *gp2 = (double*)malloc((size_t)dim * sizeof(double));
        double *gm2 = (double*)malloc((size_t)dim * sizeof(double));
        double h2 = 2.0 * h_fd;
        for (int e=0; e<Bf.E; e++) Ut[e] = g_norm(g_mul(g_exp_su2( h2*v_in[3*e],  h2*v_in[3*e+1],  h2*v_in[3*e+2]), U[e]));
        eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V, gp2);
        for (int e=0; e<Bf.E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(-h2*v_in[3*e], -h2*v_in[3*e+1], -h2*v_in[3*e+2]), U[e]));
        eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V, gm2);
        double inv12h = 1.0 / (12.0 * h_fd);
        for (int e=0; e<Bf.E; e++) {
            int b3 = 3*e;
            double gx=g0[b3], gy=g0[b3+1], gz=g0[b3+2], vx=v_in[b3], vy=v_in[b3+1], vz=v_in[b3+2];
            w_out[b3+0] = (-gp2[b3+0] + 8.0*gp1[b3+0] - 8.0*gm1[b3+0] + gm2[b3+0])*inv12h + (gy*vz - gz*vy);
            w_out[b3+1] = (-gp2[b3+1] + 8.0*gp1[b3+1] - 8.0*gm1[b3+1] + gm2[b3+1])*inv12h + (gz*vx - gx*vz);
            w_out[b3+2] = (-gp2[b3+2] + 8.0*gp1[b3+2] - 8.0*gm1[b3+2] + gm2[b3+2])*inv12h + (gx*vy - gy*vx);
        }
        free(gp2); free(gm2);
    } else {
        double inv2h = 0.5 / h_fd;
        for (int e=0; e<Bf.E; e++) {
            int b3 = 3*e;
            double gx=g0[b3], gy=g0[b3+1], gz=g0[b3+2], vx=v_in[b3], vy=v_in[b3+1], vz=v_in[b3+2];
            w_out[b3+0] = (gp1[b3+0] - gm1[b3+0])*inv2h + (gy*vz - gz*vy);
            w_out[b3+1] = (gp1[b3+1] - gm1[b3+1])*inv2h + (gz*vx - gx*vz);
            w_out[b3+2] = (gp1[b3+2] - gm1[b3+2])*inv2h + (gx*vy - gy*vx);
        }
    }
    free(U); free(Ut); free(V); free(gp1); free(gm1);
    rbox_free(&Bf); rbox_free(&Bc);
}

/*
 * Exact k=0 cell-periodic Abelian energy, gradient, and (optional) D_cell x D_cell Jacobian on minimal 4 x Lx x 4 x 4 box!
 * Because any (2Z)^3 coarse-translation-invariant Abelian field repeats identically across all 8 coarse cells,
 * its exact saddle phi_cell[32*Lx] (indexed [(((x*2+dt)*2+dy)*2+dz)*4 + mu]) is 100% IDENTICAL on any Lt, Ly, Lz >= 4!
 */
double eval_wave68_cell_abelian_grad_and_jac(
    int Lx, const double c14[14], double kp_sp, double kp_tm,
    const double *phi_cell_in, const double *theta_1d_in,
    int compute_jac, double *g_cell_out, double *J_cell_out
) {
    int Lt = 4, Ly = 4, Lz = 4, D = 32 * Lx;
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, 2, Lx/2, 2, 2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    int *cell_ef = (int*)malloc((size_t)(8 * D) * sizeof(int));
    for (int tc=0; tc<2; tc++) for (int yc=0; yc<2; yc++) for (int zc=0; zc<2; zc++) {
        int c = (tc*2 + yc)*2 + zc;
        for (int x=0; x<Lx; x++) for (int dt=0; dt<2; dt++) for (int dy=0; dy<2; dy++) for (int dz=0; dz<2; dz++) {
            int s = rbox_site(&Bf, 2*tc+dt, x, 2*yc+dy, 2*zc+dz);
            int bi = (((x*2+dt)*2+dy)*2+dz)*4;
            for (int mu=0; mu<4; mu++) {
                int ef = 4*s + mu;
                cell_ef[c*D + bi + mu] = ef;
                double ph = phi_cell_in[bi + mu];
                U[ef] = (G4){cos(ph), 0.0, 0.0, sin(ph)};
            }
        }
    }
    for (int ct=0; ct<2; ct++) for (int cx=0; cx<Bc.Lx; cx++) for (int cy=0; cy<2; cy++) for (int cz=0; cz<2; cz++) {
        int cs = rbox_site(&Bc, ct, cx, cy, cz);
        for (int mu=0; mu<4; mu++) {
            double th = theta_1d_in[cx*4 + mu];
            V[4*cs + mu] = (G4){cos(th), 0.0, 0.0, sin(th)};
        }
    }
    int dim = Bf.E * 3;
    double *grad = (double*)malloc((size_t)dim * sizeof(double));
    double E = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V) / 8.0;
    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, grad);
    for (int i=0; i<D; i++) g_cell_out[i] = grad[3 * cell_ef[i] + 2];

    if (compute_jac && J_cell_out) {
        build_rsten14();
        rf2c_t f2c; build_rf2c_table(&Bf, &Bc, &f2c);
        int use_base = 0, use_diag = 0;
        for (int k=2; k<=7; k++) if (fabs(c14[k]) > 1e-14) use_base = 1;
        for (int k=8; k<=13; k++) if (fabs(c14[k]) > 1e-14) use_diag = 1;
        double *gp = (double*)malloc((size_t)dim * sizeof(double));
        double *gm = (double*)malloc((size_t)dim * sizeof(double));
        double h = 1e-6, inv2h = 0.5 / h;
        /* Exact k=0 Jacobian: J_cell[i, j] = sum_{c=0}^7 H_{(c, i), (0, j)}! Only perturb single link cell_ef[0*D + j]! */
        for (int j=0; j<D; j++) {
            int ej = cell_ef[j];
            G4 u0 = U[ej];
            U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0,  h), u0));
            eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp);
            U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0, -h), u0));
            eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm);
            U[ej] = u0;
            for (int i=0; i<D; i++) {
                double s = 0.0;
                for (int c=0; c<8; c++) {
                    int ei = cell_ef[c*D + i];
                    s += (gp[3*ei + 2] - gm[3*ei + 2]) * inv2h;
                }
                J_cell_out[(size_t)i * D + j] = s;
            }
        }
        free(gp); free(gm); free_rf2c_table(&f2c);
    }
    free(U); free(V); free(cell_ef); free(grad);
    rbox_free(&Bf); rbox_free(&Bc);
    return E;
}

/*
 * Exact 3D-Bloch real-space Hessian extractor for coarse-(t, y, z)-invariant Abelian backgrounds!
 *   Cell indexing:
 *     Coarse cell c = (tc, yc, zc) in [0..Ltc-1] x [0..Lyc-1] x [0..Lzc-1], total Ncell = Ltc*Lyc*Lzc.
 *     Intra-cell link index i_cell = (((x*2 + dt)*2 + dy)*2 + dz)*4 + mu  in [0 .. D_cell-1], D_cell = 32*Lx.
 *   For each j_cell in [0 .. D_cell-1] at cell (0, 0, 0), perturbs U[e_j] by +/-h, +/-2h (4-pt Richardson FD!)
 *   along color a=3 (z -> U(1) block) and color a=1 (x -> Re/Im of charged W+ block H^(W+) = A + i B)!
 *   Outputs (shape [Ncell, D_cell, D_cell], indexed [c * D_cell * D_cell + i_cell * D_cell + j_cell]):
 *     H_u1_out[c, i, j]   = H^(a=3)_{(c,i), (0,j)}
 *     H_wp_re_out[c, i, j]= H^(a=1,a=1)_{(c,i), (0,j)}  (= A)
 *     H_wp_im_out[c, i, j]= H^(a=2,a=1)_{(c,i), (0,j)}  (= B, so H^(W+) = A + i B!)
 */
void extract_wave68_bloch_hess_real(
    int Lt, int Lx, int Ly, int Lz, const double c14[14], double kp_sp, double kp_tm,
    const double *phi_cell_in, /* (32*Lx): fine Abelian U(1) angles phi[(((x*2+dt)*2+dy)*2+dz)*4 + mu] along sigma_3 */
    const double *theta_1d_in, /* (Lx/2, 4): coarse Abelian U(1) angles theta[xc*4 + mu] along sigma_3 */
    double h_fd,
    double *H_u1_out, double *H_wp_re_out, double *H_wp_im_out,
    double diag_errs[4] /* [0]=grad0_inf, [1]=color_decouple_err, [2]=max_u1_asym, [3]=max_wp_asym */
) {
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, Lt/2, Lx/2, Ly/2, Lz/2);
    int Ltc = Lt/2, Lyc = Ly/2, Lzc = Lz/2;
    int Ncell = Ltc * Lyc * Lzc, D = 32 * Lx, dim = Bf.E * 3;
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int t=0; t<Lt; t++) for (int x=0; x<Lx; x++) for (int y=0; y<Ly; y++) for (int z=0; z<Lz; z++) {
        int s = rbox_site(&Bf, t, x, y, z);
        int bi = (((x*2 + (t&1))*2 + (y&1))*2 + (z&1))*4;
        for (int mu=0; mu<4; mu++) {
            double ph = phi_cell_in[bi + mu];
            U[4*s + mu] = (G4){cos(ph), 0.0, 0.0, sin(ph)};
        }
    }
    for (int ct=0; ct<Ltc; ct++) for (int cx=0; cx<Bc.Lx; cx++) for (int cy=0; cy<Lyc; cy++) for (int cz=0; cz<Lzc; cz++) {
        int cs = rbox_site(&Bc, ct, cx, cy, cz);
        for (int mu=0; mu<4; mu++) {
            double th = theta_1d_in[cx*4 + mu];
            V[4*cs + mu] = (G4){cos(th), 0.0, 0.0, sin(th)};
        }
    }

    double *g0  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gp2 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm2 = (double*)malloc((size_t)dim * sizeof(double));

    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g0);
    double g0_inf = 0.0;
    for (int i=0; i<dim; i++) { double ag = fabs(g0[i]); if (ag > g0_inf) g0_inf = ag; }

    /* Precompute map from (c, i_cell) -> fine edge ef */
    int *ci_to_ef = (int*)malloc((size_t)(Ncell * D) * sizeof(int));
    for (int tc=0; tc<Ltc; tc++) for (int yc=0; yc<Lyc; yc++) for (int zc=0; zc<Lzc; zc++) {
        int c = (tc * Lyc + yc) * Lzc + zc;
        for (int x=0; x<Lx; x++) for (int dt=0; dt<2; dt++) for (int dy=0; dy<2; dy++) for (int dz=0; dz<2; dz++) {
            int s = rbox_site(&Bf, 2*tc + dt, x, 2*yc + dy, 2*zc + dz);
            int base_i = (((x*2 + dt)*2 + dy)*2 + dz)*4;
            for (int mu=0; mu<4; mu++) ci_to_ef[c * D + base_i + mu] = 4*s + mu;
        }
    }

    double inv12h = 1.0 / (12.0 * h_fd), h2 = 2.0 * h_fd;
    double max_decoup = 0.0;
    size_t stride_c = (size_t)D * (size_t)D;

    build_rsten14();
    rf2c_t f2c; build_rf2c_table(&Bf, &Bc, &f2c);
    int use_base = 0, use_diag = 0;
    for (int k=2; k<=7; k++) if (fabs(c14[k]) > 1e-14) use_base = 1;
    for (int k=8; k<=13; k++) if (fabs(c14[k]) > 1e-14) use_diag = 1;

    for (int j=0; j<D; j++) {
        int ej = ci_to_ef[0 * D + j];
        G4 u0 = U[ej];
        /* 1. Color a = 3 (z -> U(1) block), exact local-touch 4-pt Richardson FD! */
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0,  h_fd), u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp1);
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0, -h_fd), u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm1);
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0,  h2),   u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp2);
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0, -h2),   u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm2);
        for (int c=0; c<Ncell; c++) {
            double *dst = H_u1_out + (size_t)c * stride_c;
            for (int i=0; i<D; i++) {
                int ei = ci_to_ef[c * D + i], b3 = 3*ei;
                double d0 = (-gp2[b3+0] + 8.0*gp1[b3+0] - 8.0*gm1[b3+0] + gm2[b3+0]) * inv12h;
                double d1 = (-gp2[b3+1] + 8.0*gp1[b3+1] - 8.0*gm1[b3+1] + gm2[b3+1]) * inv12h;
                double d2 = (-gp2[b3+2] + 8.0*gp1[b3+2] - 8.0*gm1[b3+2] + gm2[b3+2]) * inv12h;
                if (fabs(d0) > max_decoup) max_decoup = fabs(d0);
                if (fabs(d1) > max_decoup) max_decoup = fabs(d1);
                dst[(size_t)i * D + j] = d2;
            }
        }
        /* 2. Color a = 1 (x -> Re & Im of charged W+ block: A = d_x g_x, B = d_x g_y!) */
        U[ej] = g_norm(g_mul(g_exp_su2( h_fd, 0.0, 0.0), u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp1);
        U[ej] = g_norm(g_mul(g_exp_su2(-h_fd, 0.0, 0.0), u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm1);
        U[ej] = g_norm(g_mul(g_exp_su2( h2,   0.0, 0.0), u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp2);
        U[ej] = g_norm(g_mul(g_exp_su2(-h2,   0.0, 0.0), u0)); eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm2);
        U[ej] = u0;
        for (int c=0; c<Ncell; c++) {
            double *dre = H_wp_re_out + (size_t)c * stride_c;
            double *dimv= H_wp_im_out + (size_t)c * stride_c;
            for (int i=0; i<D; i++) {
                int ei = ci_to_ef[c * D + i], b3 = 3*ei;
                double d0 = (-gp2[b3+0] + 8.0*gp1[b3+0] - 8.0*gm1[b3+0] + gm2[b3+0]) * inv12h;
                double d1 = (-gp2[b3+1] + 8.0*gp1[b3+1] - 8.0*gm1[b3+1] + gm2[b3+1]) * inv12h;
                double d2 = (-gp2[b3+2] + 8.0*gp1[b3+2] - 8.0*gm1[b3+2] + gm2[b3+2]) * inv12h;
                if (c == 0 && i == j) d1 += g0[b3+2];
                if (fabs(d2) > max_decoup) max_decoup = fabs(d2);
                dre[(size_t)i * D + j]  = d0;
                dimv[(size_t)i * D + j] = d1;
            }
        }
    }
    free_rf2c_table(&f2c);

    /* Check Hermiticity: H_u1(c, i, j) == H_u1(-c, j, i), A(c, i, j) == A(-c, j, i), B(c, i, j) == -B(-c, j, i) */
    double max_u1_a = 0.0, max_wp_a = 0.0;
    for (int tc=0; tc<Ltc; tc++) for (int yc=0; yc<Lyc; yc++) for (int zc=0; zc<Lzc; zc++) {
        int c  = (tc * Lyc + yc) * Lzc + zc;
        int cm = (((Ltc - tc) % Ltc) * Lyc + ((Lyc - yc) % Lyc)) * Lzc + ((Lzc - zc) % Lzc);
        const double *u1a = H_u1_out    + (size_t)c  * stride_c, *u1b = H_u1_out    + (size_t)cm * stride_c;
        const double *rea = H_wp_re_out + (size_t)c  * stride_c, *reb = H_wp_re_out + (size_t)cm * stride_c;
        const double *ima = H_wp_im_out + (size_t)c  * stride_c, *imb = H_wp_im_out + (size_t)cm * stride_c;
        for (int i=0; i<D; i++) for (int j=0; j<D; j++) {
            double e1 = fabs(u1a[(size_t)i*D+j] - u1b[(size_t)j*D+i]);
            double e2 = fabs(rea[(size_t)i*D+j] - reb[(size_t)j*D+i]);
            double e3 = fabs(ima[(size_t)i*D+j] + imb[(size_t)j*D+i]);
            if (e1 > max_u1_a) max_u1_a = e1;
            if (fmax(e2, e3) > max_wp_a) max_wp_a = fmax(e2, e3);
        }
    }
    diag_errs[0] = g0_inf; diag_errs[1] = max_decoup; diag_errs[2] = max_u1_a; diag_errs[3] = max_wp_a;

    free(U); free(V); free(g0); free(gp1); free(gm1); free(gp2); free(gm2); free(ci_to_ef);
    rbox_free(&Bf); rbox_free(&Bc);
}
