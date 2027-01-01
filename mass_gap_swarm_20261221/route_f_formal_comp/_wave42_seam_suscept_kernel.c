/*
 * Wave 42 Part 2 — Seam-Spin Susceptibility Extension of Wave 37's Exact Reversible MALA Kernel
 *
 * Reuses 100% of _wave37_scalar_flow_mala_kernel.c without modifying it, and adds:
 *   - Exact spanning-tree temporal-gauge 3D seam spin susceptibility chi_spin in [0, V_3]
 *     for SU(2) [3D O(4)], U(1) [3D XY], and TRUE O(2) [3D O(2) = U(1) rtimes Z_2]!
 *   - Self-test wave42_st1_chi_gauge_invariance verifying exact chi_spin == V_3 (< 1e-12)
 *     under arbitrary random 4D local gauge transformations on ALL 3 groups!
 *
 * Compiles cleanly with: clang -O3 -Wall -Wextra -Werror -shared -fPIC
 */

#include "_wave37_scalar_flow_mala_kernel.c"

/* ---------- Exact Spanning-Tree 3D Seam Spin Susceptibility chi_spin ---------- */

static double su2_seam_chi_spin(const lat_t *L, const quat_t *U) {
    int Nt = L->Nt, Ls = L->Ls, V = Ls * Ls * Ls;
    quat_t *P0 = (quat_t *)malloc((size_t)V * sizeof(quat_t));
    quat_t *P1 = (quat_t *)malloc((size_t)V * sizeof(quat_t));
    int slabs[2] = {0, L->t1};
    double chi_sum = 0.0;

    for (int si = 0; si < 2; si++) {
        int t0 = slabs[si];
        int t1 = (t0 + 1) % Nt;
        for (int pass = 0; pass < 2; pass++) {
            int t = (pass == 0) ? t0 : t1;
            quat_t *P = (pass == 0) ? P0 : P1;
            for (int x = 0; x < Ls; x++) {
                for (int y = 0; y < Ls; y++) {
                    for (int z = 0; z < Ls; z++) {
                        int idx = (x * Ls + y) * Ls + z;
                        if (x == 0 && y == 0 && z == 0) {
                            P[idx] = (quat_t){1.0, 0.0, 0.0, 0.0};
                        } else if (z > 0) {
                            int prev = (x * Ls + y) * Ls + (z - 1);
                            int s_prev = site_idx(Nt, Ls, t, x, y, z - 1);
                            P[idx] = q_mul(P[prev], U[4 * s_prev + 3]);
                        } else if (y > 0) {
                            int prev = (x * Ls + (y - 1)) * Ls + 0;
                            int s_prev = site_idx(Nt, Ls, t, x, y - 1, 0);
                            P[idx] = q_mul(P[prev], U[4 * s_prev + 2]);
                        } else {
                            int prev = ((x - 1) * Ls + 0) * Ls + 0;
                            int s_prev = site_idx(Nt, Ls, t, x - 1, 0, 0);
                            P[idx] = q_mul(P[prev], U[4 * s_prev + 1]);
                        }
                    }
                }
            }
        }
        double sw = 0.0, sx = 0.0, sy = 0.0, sz = 0.0;
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int idx = (x * Ls + y) * Ls + z;
                    int s = site_idx(Nt, Ls, t0, x, y, z);
                    quat_t u_tilde = q_mul(q_mul(P0[idx], U[4 * s + 0]), q_conj(P1[idx]));
                    sw += u_tilde.w; sx += u_tilde.x; sy += u_tilde.y; sz += u_tilde.z;
                }
            }
        }
        chi_sum += (sw*sw + sx*sx + sy*sy + sz*sz) / (double)V;
    }
    free(P0); free(P1);
    return 0.5 * chi_sum;
}

static double u1_seam_chi_spin(const lat_t *L, const double *U) {
    int Nt = L->Nt, Ls = L->Ls, V = Ls * Ls * Ls;
    double *P0 = (double *)malloc((size_t)V * sizeof(double));
    double *P1 = (double *)malloc((size_t)V * sizeof(double));
    int slabs[2] = {0, L->t1};
    double chi_sum = 0.0;

    for (int si = 0; si < 2; si++) {
        int t0 = slabs[si];
        int t1 = (t0 + 1) % Nt;
        for (int pass = 0; pass < 2; pass++) {
            int t = (pass == 0) ? t0 : t1;
            double *P = (pass == 0) ? P0 : P1;
            for (int x = 0; x < Ls; x++) {
                for (int y = 0; y < Ls; y++) {
                    for (int z = 0; z < Ls; z++) {
                        int idx = (x * Ls + y) * Ls + z;
                        if (x == 0 && y == 0 && z == 0) {
                            P[idx] = 0.0;
                        } else if (z > 0) {
                            int prev = (x * Ls + y) * Ls + (z - 1);
                            int s_prev = site_idx(Nt, Ls, t, x, y, z - 1);
                            P[idx] = wrap_pi(P[prev] + U[4 * s_prev + 3]);
                        } else if (y > 0) {
                            int prev = (x * Ls + (y - 1)) * Ls + 0;
                            int s_prev = site_idx(Nt, Ls, t, x, y - 1, 0);
                            P[idx] = wrap_pi(P[prev] + U[4 * s_prev + 2]);
                        } else {
                            int prev = ((x - 1) * Ls + 0) * Ls + 0;
                            int s_prev = site_idx(Nt, Ls, t, x - 1, 0, 0);
                            P[idx] = wrap_pi(P[prev] + U[4 * s_prev + 1]);
                        }
                    }
                }
            }
        }
        double sc = 0.0, ss = 0.0;
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int idx = (x * Ls + y) * Ls + z;
                    int s = site_idx(Nt, Ls, t0, x, y, z);
                    double th = wrap_pi(P0[idx] + U[4 * s + 0] - P1[idx]);
                    sc += cos(th); ss += sin(th);
                }
            }
        }
        chi_sum += (sc*sc + ss*ss) / (double)V;
    }
    free(P0); free(P1);
    return 0.5 * chi_sum;
}

static double o2_seam_chi_spin(const lat_t *L, const o2_t *U) {
    int Nt = L->Nt, Ls = L->Ls, V = Ls * Ls * Ls;
    o2_t *P0 = (o2_t *)malloc((size_t)V * sizeof(o2_t));
    o2_t *P1 = (o2_t *)malloc((size_t)V * sizeof(o2_t));
    int slabs[2] = {0, L->t1};
    double chi_sum = 0.0;

    for (int si = 0; si < 2; si++) {
        int t0 = slabs[si];
        int t1 = (t0 + 1) % Nt;
        for (int pass = 0; pass < 2; pass++) {
            int t = (pass == 0) ? t0 : t1;
            o2_t *P = (pass == 0) ? P0 : P1;
            for (int x = 0; x < Ls; x++) {
                for (int y = 0; y < Ls; y++) {
                    for (int z = 0; z < Ls; z++) {
                        int idx = (x * Ls + y) * Ls + z;
                        if (x == 0 && y == 0 && z == 0) {
                            P[idx] = (o2_t){0, 0.0};
                        } else if (z > 0) {
                            int prev = (x * Ls + y) * Ls + (z - 1);
                            int s_prev = site_idx(Nt, Ls, t, x, y, z - 1);
                            P[idx] = o2_mul(P[prev], U[4 * s_prev + 3]);
                        } else if (y > 0) {
                            int prev = (x * Ls + (y - 1)) * Ls + 0;
                            int s_prev = site_idx(Nt, Ls, t, x, y - 1, 0);
                            P[idx] = o2_mul(P[prev], U[4 * s_prev + 2]);
                        } else {
                            int prev = ((x - 1) * Ls + 0) * Ls + 0;
                            int s_prev = site_idx(Nt, Ls, t, x - 1, 0, 0);
                            P[idx] = o2_mul(P[prev], U[4 * s_prev + 1]);
                        }
                    }
                }
            }
        }
        double sc0 = 0.0, ss0 = 0.0, sc1 = 0.0, ss1 = 0.0;
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int idx = (x * Ls + y) * Ls + z;
                    int s = site_idx(Nt, Ls, t0, x, y, z);
                    o2_t ut = o2_mul(o2_mul(P0[idx], U[4 * s + 0]), o2_inv(P1[idx]));
                    if (ut.s == 0) { sc0 += cos(ut.th); ss0 += sin(ut.th); }
                    else           { sc1 += cos(ut.th); ss1 += sin(ut.th); }
                }
            }
        }
        chi_sum += (sc0*sc0 + ss0*ss0 + sc1*sc1 + ss1*ss1) / (double)V;
    }
    free(P0); free(P1);
    return 0.5 * chi_sum;
}

/* ---------- Self-Test: Exact Gauge Invariance of chi_spin == V_3 on Pure-Gauge Flat Bulk ---------- */
void wave42_st1_chi_gauge_invariance(double *out) {
    lat_t L; lat_init(&L, 6, 3);
    int N = L.Nsites, E = L.Nlinks, V = 27;
    rng_t rng; rng_seed(&rng, 424242ULL);

    /* 1. SU(2) */
    {
        quat_t *g = (quat_t *)malloc((size_t)N * sizeof(quat_t));
        quat_t *U = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        for (int s = 0; s < N; s++) {
            quat_t q = {rng_normal(&rng), rng_normal(&rng), rng_normal(&rng), rng_normal(&rng)};
            g[s] = q_norm(q);
        }
        quat_t u0 = q_norm((quat_t){0.6, -0.3, 0.5, 0.5});
        for (int s = 0; s < N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp = L.nbr_p[mu][s];
                quat_t mid = (mu == 0 && is_seam_slab(&L, site_t(&L, s))) ? u0 : (quat_t){1,0,0,0};
                U[4 * s + mu] = q_mul(q_mul(g[s], mid), q_conj(g[sp]));
            }
        }
        out[0] = fabs(su2_seam_chi_spin(&L, U) - (double)V);
        free(g); free(U);
    }
    /* 2. U(1) */
    {
        double *g = (double *)malloc((size_t)N * sizeof(double));
        double *U = (double *)malloc((size_t)E * sizeof(double));
        for (int s = 0; s < N; s++) g[s] = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        double u0 = 1.2345;
        for (int s = 0; s < N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp = L.nbr_p[mu][s];
                double mid = (mu == 0 && is_seam_slab(&L, site_t(&L, s))) ? u0 : 0.0;
                U[4 * s + mu] = wrap_pi(g[s] + mid - g[sp]);
            }
        }
        out[1] = fabs(u1_seam_chi_spin(&L, U) - (double)V);
        free(g); free(U);
    }
    /* 3. TRUE O(2) with random s_g in {0,1} AND reflection u0! */
    {
        o2_t *g = (o2_t *)malloc((size_t)N * sizeof(o2_t));
        o2_t *U = (o2_t *)malloc((size_t)E * sizeof(o2_t));
        for (int s = 0; s < N; s++) {
            g[s].s = (rng_uniform(&rng) < 0.5) ? 1 : 0;
            g[s].th = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        }
        o2_t u0 = {1, -0.777};
        for (int s = 0; s < N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp = L.nbr_p[mu][s];
                o2_t mid = (mu == 0 && is_seam_slab(&L, site_t(&L, s))) ? u0 : (o2_t){0, 0.0};
                U[4 * s + mu] = o2_mul(o2_mul(g[s], mid), o2_inv(g[sp]));
            }
        }
        out[2] = fabs(o2_seam_chi_spin(&L, U) - (double)V);
        free(g); free(U);
    }
    lat_free(&L);
}

/* ---------- Exported Wave 42 Chain Runner (Outputs obs_series[n_samples*8] + chi_series[n_samples] + stats[12]) ---------- */
void run_mala_chain_w42(
    int grp, int Nt, int Ls, double b, double seam_s, double h,
    int n_metro, int n_burn_mala, int n_samples, int stride,
    uint64_t seed, double *obs_series_out, double *chi_series_out, double *stats_out
) {
    lat_t L;
    lat_init(&L, Nt, Ls);
    int E = L.Nlinks;
    rng_t rng;
    rng_seed(&rng, seed);

    double sum_gn2[4] = {0.0, 0.0, 0.0, 0.0};
    double max_gH0_sq = 0.0;
    double sum_alice = 0.0, sum_td = 0.0, sum_F = 0.0, sum_chi = 0.0;
    long n_acc = 0, n_steps = (long)n_samples * (long)stride;
    long sp_warm = 0, sa_warm = 0;

    if (grp == 0) {
        quat_t *U = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        quat_t *Up = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        double *g = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *gp = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *v = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *gbuf = (double *)malloc((size_t)(3 * E) * sizeof(double));
        for (int e = 0; e < E; e++) { U[e].w = 1.0; U[e].x = U[e].y = U[e].z = 0.0; }
        su2_metro_warmup(&L, U, b, seam_s, n_metro, &rng);
        double F = su2_action_and_grad(&L, U, b, seam_s, g);
        for (int k = 0; k < n_burn_mala; k++) {
            (void)su2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
        }
        for (int s_idx = 0; s_idx < n_samples; s_idx++) {
            for (int k = 0; k < stride; k++) {
                n_acc += su2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            double obs[8], gn2[5];
            su2_measure_obs(&L, U, b, gbuf, obs, gn2);
            double chi = su2_seam_chi_spin(&L, U);
            memcpy(obs_series_out + 8 * s_idx, obs, 8 * sizeof(double));
            chi_series_out[s_idx] = chi;
            sum_chi += chi;
            for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
            if (gn2[4] > max_gH0_sq) max_gH0_sq = gn2[4];
            sum_F += F;
            sum_td += 1.0;
        }
        free(U); free(Up); free(g); free(gp); free(v); free(gbuf);
    } else if (grp == 1) {
        double *U = (double *)calloc((size_t)E, sizeof(double));
        double *Up = (double *)malloc((size_t)E * sizeof(double));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gp = (double *)malloc((size_t)E * sizeof(double));
        double *v = (double *)malloc((size_t)E * sizeof(double));
        double *gbuf = (double *)malloc((size_t)E * sizeof(double));
        u1_metro_warmup(&L, U, b, seam_s, n_metro, &rng);
        double F = u1_action_and_grad(&L, U, b, seam_s, g);
        for (int k = 0; k < n_burn_mala; k++) {
            (void)u1_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
        }
        for (int s_idx = 0; s_idx < n_samples; s_idx++) {
            for (int k = 0; k < stride; k++) {
                n_acc += u1_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            double obs[8], gn2[5];
            u1_measure_obs(&L, U, b, gbuf, obs, gn2);
            double chi = u1_seam_chi_spin(&L, U);
            memcpy(obs_series_out + 8 * s_idx, obs, 8 * sizeof(double));
            chi_series_out[s_idx] = chi;
            sum_chi += chi;
            for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
            if (gn2[4] > max_gH0_sq) max_gH0_sq = gn2[4];
            sum_F += F;
            sum_td += 1.0;
        }
        free(U); free(Up); free(g); free(gp); free(v); free(gbuf);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)E, sizeof(o2_t));
        o2_t *Up = (o2_t *)malloc((size_t)E * sizeof(o2_t));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gp = (double *)malloc((size_t)E * sizeof(double));
        double *v = (double *)malloc((size_t)E * sizeof(double));
        double *gbuf = (double *)malloc((size_t)E * sizeof(double));
        o2_metro_warmup(&L, U, b, seam_s, n_metro, &rng, &sp_warm, &sa_warm);
        double F = o2_action_and_grad(&L, U, b, seam_s, g);
        for (int k = 0; k < n_burn_mala; k++) {
            (void)o2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
        }
        for (int s_idx = 0; s_idx < n_samples; s_idx++) {
            for (int k = 0; k < stride; k++) {
                n_acc += o2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            double obs[8], gn2[5], af = 0.0, td = 1.0;
            o2_measure_obs(&L, U, b, gbuf, obs, gn2, &af, &td);
            double chi = o2_seam_chi_spin(&L, U);
            memcpy(obs_series_out + 8 * s_idx, obs, 8 * sizeof(double));
            chi_series_out[s_idx] = chi;
            sum_chi += chi;
            for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
            if (gn2[4] > max_gH0_sq) max_gH0_sq = gn2[4];
            sum_alice += af;
            sum_td += td;
            sum_F += F;
        }
        free(U); free(Up); free(g); free(gp); free(v); free(gbuf);
    }

    double inv_ns = 1.0 / (double)n_samples;
    stats_out[0] = (double)n_acc / (double)n_steps;
    for (int j = 0; j < 4; j++) stats_out[1 + j] = sum_gn2[j] * inv_ns;
    stats_out[5] = max_gH0_sq;
    stats_out[6] = sum_alice * inv_ns;
    stats_out[7] = sum_td * inv_ns;
    stats_out[8] = (sp_warm > 0) ? ((double)sa_warm / (double)sp_warm) : 0.0;
    stats_out[9] = sum_F * inv_ns / (6.0 * (double)L.Nsites);
    stats_out[10] = sum_chi * inv_ns;
    stats_out[11] = 0.0;
    lat_free(&L);
}
