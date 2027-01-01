// Dimension-generic causal dynamical triangulations Monte Carlo (D = 3 or 4).
//
// Written from scratch for this repo (2026-11-23).  One engine for 2+1 and
// 3+1 so that the 2+1 case can be validated against the public code of
// Brunekreef-Goerlich-Loll (arXiv:2310.16744) before 3+1 is trusted.
//
// CONFIGURATIONS.  Simplicial manifolds S^{D-1} x S^1 with a foliation:
// every vertex carries an integer time (periodic, T slices); every
// D-simplex has its vertices in two adjacent slices t, t+1, with c >= 1 at
// t and D+1-c >= 1 at t+1 (type (c, D+1-c)).
//
// ACTION (Ambjorn-Jurkiewicz-Loll; 3D is the case delta = 0):
//   S = -(k0 + 6 delta) N0 + kvol (N_A + N_B) + delta (2 N_A + N_B)
//       + eps (N_A - target)^2
//   N_A = #simplices of type (D,1) or (1,D);  N_B = all the others.
//
// MOVES.  Every move replaces the star of a face sigma by a new ball with
// the same boundary.  Two families cover the standard CDT move sets:
//  bulk:      sigma non-spatial, dim k in 1..D-1, star = sigma * bd(tau),
//             tau = the D-k+1 link vertices; requires tau non-spatial, tau
//             not already present, all new simplices of a legal type.
//             (3D: (2,3),(3,2).   4D: (2,4),(4,2),(3,3).)
//  suspended: sigma spatial, dim k in 0..D-1, in slice t; link =
//             {u,d} * bd(tau), u in slice t+1, d in slice t-1, tau spatial
//             with D-k vertices (a NEW vertex when k = D-1); requires tau
//             not already present.  This is a Pachner move of the spatial
//             slice, suspended to the slabs above and below.
//             (3D: (2,6),(6,2),(4,4).   4D: (2,8),(8,2),(4,6),(6,4).)
//
// DETAILED BALANCE.  Proposal: uniform random D-simplex, face dimension k
// with probability q_k, uniform random k-face of that simplex.  A given
// face sigma is proposed with probability q_k |star(sigma)| / (N C(D+1,k+1)).
// The inverse move acts on tau (dimension k' = D-k for bulk, D-1-k for
// suspended) whose star is exactly the new ball.  Metropolis-Hastings
// acceptance min(1, P_rev/P_fwd * exp(-dS)).
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>

static int D = 4, T = 8;
struct Sx { int v[5]; int n[5]; };
static std::vector<Sx> S;
static std::vector<int> alive, apos, freeS, mark, markO;
static std::vector<int> vtime, vsimp, freeV;
static std::vector<char> valive;
static std::vector<long> sliceVol;
static long N0 = 0, NA = 0, NB = 0;
static int stamp = 0, stampO = 0;
static double K0 = 2.2, DELTA = 0.6, KVOL = 0.9, EPS = 0.00002;
static long TARGET = 0;
static int LOOSE = 0;
static long nExistLocal = 0, nExistGlobalOnly = 0, nExistPass = 0;
static double q[4] = {1, 1, 1, 1};
static double binom[4];
static std::vector<std::vector<std::array<int, 5>>> SUB;  // SUB[k] = list of (k+1)-subsets of positions
static std::mt19937_64 rng(1);
static long nProp[2][4], nAcc[2][4];

static inline int tmod(int x) { x %= T; return x < 0 ? x + T : x; }
static inline double urand() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }

// type of a simplex given by its vertices: false if not a legal type.
static inline bool census(const int* v, int& tlow, int& c) {
	int t0 = vtime[v[0]], c0 = 1, c1 = 0, t1 = -1;
	for (int i = 1; i <= D; i++) {
		int t = vtime[v[i]];
		if (t == t0) c0++;
		else if (t1 == -1 || t == t1) { t1 = t; c1++; }
		else return false;
	}
	if (c1 == 0) return false;
	if (tmod(t1 - t0) == 1) { tlow = t0; c = c0; return true; }
	if (tmod(t0 - t1) == 1) { tlow = t1; c = c1; return true; }
	return false;
}
static inline bool isA(int c) { return c == D || c == 1; }

static int allocS() {
	int id;
	if (!freeS.empty()) { id = freeS.back(); freeS.pop_back(); }
	else { id = (int)S.size(); S.push_back(Sx()); apos.push_back(-1); mark.push_back(0); markO.push_back(0); }
	apos[id] = (int)alive.size(); alive.push_back(id);
	return id;
}
static void freeSx(int id) {
	int p = apos[id], last = alive.back();
	alive[p] = last; apos[last] = p; alive.pop_back(); apos[id] = -1;
	freeS.push_back(id);
}
static int allocV(int t) {
	int id;
	if (!freeV.empty()) { id = freeV.back(); freeV.pop_back(); }
	else { id = (int)vtime.size(); vtime.push_back(0); vsimp.push_back(-1); valive.push_back(0); }
	vtime[id] = t; valive[id] = 1; N0++;
	return id;
}
static void freeVx(int id) { valive[id] = 0; freeV.push_back(id); N0--; }

static void account(const int* v, int sign) {
	int tl, c; bool ok = census(v, tl, c);
	if (!ok) { fprintf(stderr, "FATAL: illegal simplex in account\n"); exit(2); }
	if (isA(c)) NA += sign; else NB += sign;
	if (c == D) sliceVol[tl] += sign;
}

// star of the face sg (ns vertices) starting from a simplex s containing it.
// returns the size, or -1 if it exceeds cap.
static int gather(int s, const int* sg, int ns, int cap, int* out) {
	++stamp; int cnt = 0; out[cnt++] = s; mark[s] = stamp;
	for (int h = 0; h < cnt; h++) {
		int xid = out[h];
		for (int i = 0; i <= D; i++) {
			int vv = S[xid].v[i]; bool in = false;
			for (int j = 0; j < ns; j++) if (vv == sg[j]) { in = true; break; }
			if (in) continue;
			int y = S[xid].n[i];
			if (mark[y] != stamp) { if (cnt >= cap) return -1; mark[y] = stamp; out[cnt++] = y; }
		}
	}
	return cnt;
}

// does the simplex tau (nt >= 2 vertices) already exist?  start must contain
// tau minus its last vertex.
static std::vector<int> buf;
static bool exists(const int* tau, int nt, int start) {
	int ns = nt - 1, w = tau[nt - 1];
	++stamp; buf.clear(); buf.push_back(start); mark[start] = stamp;
	for (size_t h = 0; h < buf.size(); h++) {
		int xid = buf[h];
		for (int i = 0; i <= D; i++) if (S[xid].v[i] == w) return true;
		for (int i = 0; i <= D; i++) {
			int vv = S[xid].v[i]; bool in = false;
			for (int j = 0; j < ns; j++) if (vv == tau[j]) { in = true; break; }
			if (in) continue;
			int y = S[xid].n[i];
			if (mark[y] != stamp) { mark[y] = stamp; buf.push_back(y); }
		}
	}
	return false;
}

// replace the ball of old simplices by new ones with the same boundary.
static void replaceBall(const int* oldIds, int nOld, int newV[][5], int nNew) {
	struct BF { int f[4]; int nb; };
	BF bf[48]; int nbf = 0;
	++stampO;
	for (int a = 0; a < nOld; a++) markO[oldIds[a]] = stampO;
	for (int a = 0; a < nOld; a++) {
		int o = oldIds[a];
		for (int i = 0; i <= D; i++) {
			int nb = S[o].n[i];
			if (markO[nb] == stampO) continue;
			int m = 0;
			for (int j = 0; j <= D; j++) if (j != i) bf[nbf].f[m++] = S[o].v[j];
			std::sort(bf[nbf].f, bf[nbf].f + D);
			bf[nbf].nb = nb; nbf++;
		}
	}
	for (int a = 0; a < nOld; a++) { account(S[oldIds[a]].v, -1); freeSx(oldIds[a]); }
	int ids[8];
	for (int a = 0; a < nNew; a++) {
		ids[a] = allocS();
		for (int i = 0; i <= D; i++) { S[ids[a]].v[i] = newV[a][i]; S[ids[a]].n[i] = -1; }
		account(newV[a], +1);
	}
	for (int a = 0; a < nNew; a++) {
		for (int i = 0; i <= D; i++) {
			int f[4], m = 0;
			for (int j = 0; j <= D; j++) if (j != i) f[m++] = newV[a][j];
			int found = -1;
			for (int b = 0; b < nNew && found < 0; b++) {
				if (b == a) continue;
				bool all = true;
				for (int x = 0; x < D && all; x++) {
					bool in = false;
					for (int y = 0; y <= D; y++) if (newV[b][y] == f[x]) { in = true; break; }
					all = in;
				}
				if (all) found = ids[b];
			}
			if (found >= 0) { S[ids[a]].n[i] = found; continue; }
			std::sort(f, f + D);
			for (int b = 0; b < nbf; b++) {
				bool eq = true;
				for (int x = 0; x < D; x++) if (bf[b].f[x] != f[x]) { eq = false; break; }
				if (!eq) continue;
				int nb = bf[b].nb; S[ids[a]].n[i] = nb;
				int idx = -1;
				for (int y = 0; y <= D; y++) {
					bool in = false;
					for (int x = 0; x < D; x++) if (S[nb].v[y] == f[x]) { in = true; break; }
					if (!in) { idx = y; break; }
				}
				S[nb].n[idx] = ids[a]; found = nb; break;
			}
			if (found < 0) { fprintf(stderr, "FATAL: unmatched facet in replaceBall\n"); exit(2); }
		}
	}
	for (int a = 0; a < nNew; a++) for (int i = 0; i <= D; i++) vsimp[newV[a][i]] = ids[a];
}

static inline double actionDiff(long dN0, long dNA, long dNB) {
	double d = -(K0 + 6 * DELTA) * dN0 + KVOL * (dNA + dNB) + DELTA * (2 * dNA + dNB);
	double a = (double)(NA - TARGET), b = (double)(NA + dNA - TARGET);
	return d + EPS * (b * b - a * a);
}

static bool attempt() {
	long N = (long)alive.size();
	int s = alive[rng() % N];
	double r = urand() * (q[0] + q[1] + q[2] + (D == 4 ? q[3] : 0.0));
	int k = 0;
	while (k < D - 1 && r >= q[k]) { r -= q[k]; k++; }
	const std::array<int, 5>& sub = SUB[k][rng() % SUB[k].size()];
	int sg[5];
	for (int i = 0; i <= k; i++) sg[i] = S[s].v[sub[i]];
	int t0 = vtime[sg[0]];
	bool spatial = true;
	for (int i = 1; i <= k; i++) if (vtime[sg[i]] != t0) { spatial = false; break; }

	int oldIds[8], tau[5], nt = 0, newV[8][5], nNew = 0, nOld = 0, kp;
	long dN0 = 0, dNA = 0, dNB = 0;
	int u = -1, d = -1;

	if (!spatial) {                                   // ---------------- bulk
		nProp[0][k]++;
		int E = D - k + 1;
		nOld = gather(s, sg, k + 1, E, oldIds);
		if (nOld != E) return false;
		for (int a = 0; a < nOld; a++) for (int i = 0; i <= D; i++) {
			int vv = S[oldIds[a]].v[i]; bool in = false;
			for (int j = 0; j <= k; j++) if (vv == sg[j]) { in = true; break; }
			for (int j = 0; j < nt && !in; j++) if (vv == tau[j]) in = true;
			if (!in) { if (nt >= E) return false; tau[nt++] = vv; }
		}
		if (nt != E) return false;
		bool tsp = true;
		for (int j = 1; j < nt; j++) if (vtime[tau[j]] != vtime[tau[0]]) { tsp = false; break; }
		if (tsp) return false;
		for (int a = 0; a < nOld; a++) { int tl, c; census(S[oldIds[a]].v, tl, c); if (isA(c)) dNA--; else dNB--; }
		for (int j = 0; j <= k; j++) {
			int m = 0;
			for (int i = 0; i <= k; i++) if (i != j) newV[nNew][m++] = sg[i];
			for (int i = 0; i < nt; i++) newV[nNew][m++] = tau[i];
			int tl, c;
			if (!census(newV[nNew], tl, c)) return false;
			if (isA(c)) dNA++; else dNB++;
			nNew++;
		}
		kp = D - k;
	} else {                                          // ----------- suspended
		nProp[1][k]++;
		int E = 2 * (D - k);
		nOld = gather(s, sg, k + 1, E, oldIds);
		if (nOld != E) return false;
		int up = tmod(t0 + 1), dn = tmod(t0 - 1);
		for (int a = 0; a < nOld; a++) for (int i = 0; i <= D; i++) {
			int vv = S[oldIds[a]].v[i]; bool in = false;
			for (int j = 0; j <= k; j++) if (vv == sg[j]) { in = true; break; }
			if (in) continue;
			int tt = vtime[vv];
			if (tt == t0) {
				for (int j = 0; j < nt; j++) if (vv == tau[j]) { in = true; break; }
				if (!in) { if (nt >= D - k) return false; tau[nt++] = vv; }
			} else if (tt == up) { if (u == -1) u = vv; else if (u != vv) return false; }
			else if (tt == dn) { if (d == -1) d = vv; else if (d != vv) return false; }
			else return false;
		}
		if (u < 0 || d < 0) return false;
		if (k == D - 1) { if (nt != 0) return false; dN0 = 1; }
		else if (nt != D - k) return false;
		if (k == 0) dN0 = -1;
		dNA = 2 * (k + 1) - 2 * (D - k);
		nNew = 2 * (k + 1);
		kp = D - 1 - k;
	}

	long Np = N - nOld + nNew;
	double ratio = (q[kp] * nNew / (Np * binom[kp])) / (q[k] * nOld / (N * binom[k]));
	double w = ratio * std::exp(-actionDiff(dN0, dNA, dNB));
	if (w < 1.0 && urand() >= w) return false;

	if (LOOSE && !spatial && k == D - 1) {
		// comparison mode: only the local test used by the public 2+1 code for its
		// (2,3) move - the new edge may already exist elsewhere (not a strict
		// simplicial manifold).  For cross-validation only.
		for (int a = 0; a < nOld; a++) for (int i = 0; i <= D; i++) {
			int nb = S[oldIds[a]].n[i];
			if (nb == oldIds[0] || nb == oldIds[1]) continue;
			bool h0 = false, h1 = false;
			for (int j = 0; j <= D; j++) { if (S[nb].v[j] == tau[0]) h0 = true; if (S[nb].v[j] == tau[1]) h1 = true; }
			if (h0 && h1) return false;
		}
	} else
	if (!spatial || k < D - 1) {                       // tau must be new
		int ns = nt - 1, start = -1;
		for (int a = 0; a < nOld && start < 0; a++) {
			bool all = true;
			for (int j = 0; j < ns && all; j++) {
				bool in = false;
				for (int i = 0; i <= D; i++) if (S[oldIds[a]].v[i] == tau[j]) { in = true; break; }
				all = in;
			}
			if (all) start = oldIds[a];
		}
		if (start < 0) { fprintf(stderr, "FATAL: no start simplex for existence test\n"); exit(2); }
		if (exists(tau, nt, start)) {
			if (!spatial && k == D - 1) {                 // diagnostic: would a purely local test have caught it?
				bool local = false;
				for (int a2 = 0; a2 < nOld; a2++) for (int i = 0; i <= D; i++) {
					int nb = S[oldIds[a2]].n[i];
					if (nb == oldIds[0] || nb == oldIds[1]) continue;
					bool h0 = false, h1 = false;
					for (int j = 0; j <= D; j++) { if (S[nb].v[j] == tau[0]) h0 = true; if (S[nb].v[j] == tau[1]) h1 = true; }
					if (h0 && h1) local = true;
				}
				if (local) nExistLocal++; else nExistGlobalOnly++;
			}
			return false;
		}
		if (!spatial && k == D - 1) nExistPass++;
	}

	if (spatial) {
		if (k == D - 1) { tau[0] = allocV(t0); nt = 1; }
		int a = 0;
		for (int j = 0; j <= k; j++) for (int ww = 0; ww < 2; ww++) {
			int m = 0;
			for (int i = 0; i <= k; i++) if (i != j) newV[a][m++] = sg[i];
			for (int i = 0; i < nt; i++) newV[a][m++] = tau[i];
			newV[a][m++] = ww == 0 ? u : d;
			a++;
		}
	}
	replaceBall(oldIds, nOld, newV, nNew);
	if (spatial && k == 0) freeVx(sg[0]);
	nAcc[spatial ? 1 : 0][k]++;
	return true;
}

// ------------------------------------------------------------ initial state
static void initMinimal() {
	// slice = boundary of a D-simplex (D+1 vertices); slab = staircase prisms.
	for (int t = 0; t < T; t++) for (int j = 0; j <= D; j++) allocV(t);
	std::map<std::array<int, 4>, std::pair<int, int>> fm;
	for (int t = 0; t < T; t++) {
		int t1 = (t + 1) % T;
		for (int omit = 0; omit <= D; omit++) {
			int base[4], m = 0;
			for (int j = 0; j <= D; j++) if (j != omit) base[m++] = j;
			for (int i = 0; i < D; i++) {
				int id = allocS(), p = 0;
				for (int j = 0; j <= i; j++) S[id].v[p++] = t * (D + 1) + base[j];
				for (int j = i; j < D; j++) S[id].v[p++] = t1 * (D + 1) + base[j];
				for (int j = 0; j <= D; j++) S[id].n[j] = -1;
				account(S[id].v, +1);
			}
		}
	}
	for (int id : alive) for (int i = 0; i <= D; i++) {
		std::array<int, 4> f = {-1, -1, -1, -1}; int m = 0;
		for (int j = 0; j <= D; j++) if (j != i) f[m++] = S[id].v[j];
		std::sort(f.begin(), f.begin() + D);
		auto it = fm.find(f);
		if (it == fm.end()) fm[f] = {id, i};
		else { S[id].n[i] = it->second.first; S[it->second.first].n[it->second.second] = id; fm.erase(it); }
	}
	if (!fm.empty()) { fprintf(stderr, "FATAL: initial complex has unpaired facets\n"); exit(2); }
	for (int id : alive) for (int i = 0; i <= D; i++) vsimp[S[id].v[i]] = id;
}

// --------------------------------------------------------------- integrity
static bool check(bool verbose) {
	bool ok = true;
	long a = 0, b = 0, n0 = 0; std::vector<long> sv(T, 0);
	std::map<std::array<int, 5>, int> dup;
	std::set<std::array<int, 2>> e1; std::set<std::array<int, 3>> e2; std::set<std::array<int, 4>> e3;
	std::map<std::array<int, 4>, int> spUp, spDn;
	for (int id : alive) {
		int tl, c;
		if (!census(S[id].v, tl, c)) { ok = false; if (verbose) printf("CHECK illegal type %d\n", id); continue; }
		if (isA(c)) a++; else b++;
		if (c == D) sv[tl]++;
		std::array<int, 5> key = {-1, -1, -1, -1, -1};
		for (int i = 0; i <= D; i++) key[i] = S[id].v[i];
		std::sort(key.begin(), key.begin() + D + 1);
		for (int i = 0; i < D; i++) if (key[i] == key[i + 1]) ok = false;
		if (dup[key]++) { ok = false; if (verbose) printf("CHECK duplicate simplex\n"); }
		for (int i = 0; i <= D; i++) {
			int nb = S[id].n[i];
			if (nb < 0 || apos[nb] < 0 || nb == id) { ok = false; if (verbose) printf("CHECK bad neighbour\n"); continue; }
			int shared = 0, back = -1;
			for (int x = 0; x <= D; x++) {
				bool in = false;
				for (int y = 0; y <= D; y++) if (y != i && S[id].v[y] == S[nb].v[x]) in = true;
				if (in) shared++; else back = x;
			}
			if (shared != D || S[nb].n[back] != id) { ok = false; if (verbose) printf("CHECK asymmetric adjacency\n"); }
			if (!valive[S[id].v[i]]) ok = false;
		}
		for (int i = 0; i <= D; i++) for (int j = i + 1; j <= D; j++) {
			e1.insert({key[i], key[j]});
			for (int l = j + 1; l <= D; l++) {
				e2.insert({key[i], key[j], key[l]});
				if (D == 4) for (int m2 = l + 1; m2 <= D; m2++) e3.insert({key[i], key[j], key[l], key[m2]});
			}
		}
		if (c == D || c == 1) {                           // spatial facet (D vertices in one slice)
			int ts = (c == D) ? tl : tmod(tl + 1);
			std::array<int, 4> f = {-1, -1, -1, -1}; int m = 0;
			for (int i = 0; i <= D; i++) if (vtime[key[i]] == ts) f[m++] = key[i];
			if (c == D) spUp[f]++; else spDn[f]++;
		}
	}
	for (size_t v = 0; v < valive.size(); v++) if (valive[v]) {
		n0++;
		bool in = false; int sx = vsimp[v];
		if (sx >= 0 && apos[sx] >= 0) for (int i = 0; i <= D; i++) if (S[sx].v[i] == (int)v) in = true;
		if (!in) { ok = false; if (verbose) printf("CHECK vertex pointer\n"); }
	}
	if (a != NA || b != NB || n0 != N0) { ok = false; if (verbose) printf("CHECK counters\n"); }
	for (int t = 0; t < T; t++) if (sv[t] != sliceVol[t]) { ok = false; if (verbose) printf("CHECK slice volumes\n"); }
	if (spUp.size() != spDn.size()) { ok = false; if (verbose) printf("CHECK spatial facets up/down mismatch\n"); }
	for (auto& kv : spUp) { if (kv.second != 1 || spDn.count(kv.first) != 1 || spDn[kv.first] != 1) { ok = false; if (verbose) printf("CHECK spatial facet multiplicity\n"); break; } }
	long N = (long)alive.size(), n1 = (long)e1.size(), n2 = (long)e2.size();
	long chi, ds;
	if (D == 3) { chi = n0 - n1 + n2 - N; ds = n2 - 2 * N; }
	else { long n3 = (long)e3.size(); chi = n0 - n1 + n2 - n3 + N; ds = (2 * n3 - 5 * N) * 1000 + (2 * n1 - 3 * n2 + 4 * n3 - 5 * N); }
	if (chi != 0 || ds != 0) { ok = false; if (verbose) printf("CHECK Euler/Dehn-Sommerville chi=%ld ds=%ld\n", chi, ds); }
	if (verbose) printf("CHECK %s  N0=%ld N1=%ld N2=%ld N=%ld NA=%ld NB=%ld\n", ok ? "ok" : "FAILED", n0, n1, n2, N, NA, NB);
	return ok;
}

// ------------------------------------------------------------------- files
static void save(const std::string& fn) {
	FILE* f = fopen(fn.c_str(), "w");
	if (!f) { fprintf(stderr, "cannot write %s\n", fn.c_str()); return; }
	std::vector<int> vmap(vtime.size(), -1), smap(S.size(), -1);
	int nv = 0;
	for (size_t v = 0; v < valive.size(); v++) if (valive[v]) vmap[v] = nv++;
	for (size_t i = 0; i < alive.size(); i++) smap[alive[i]] = (int)i;
	fprintf(f, "%d %d\n%d\n", D, T, nv);
	for (size_t v = 0; v < valive.size(); v++) if (valive[v]) fprintf(f, "%d\n", vtime[v]);
	fprintf(f, "%zu\n", alive.size());
	for (int id : alive) {
		for (int i = 0; i <= D; i++) fprintf(f, "%d ", vmap[S[id].v[i]]);
		for (int i = 0; i <= D; i++) fprintf(f, "%d%c", smap[S[id].n[i]], i == D ? '\n' : ' ');
	}
	fclose(f);
}
static void load(const std::string& fn) {
	FILE* f = fopen(fn.c_str(), "r");
	if (!f) { fprintf(stderr, "cannot read %s\n", fn.c_str()); exit(2); }
	int d, t, nv; long ns;
	if (fscanf(f, "%d %d %d", &d, &t, &nv) != 3 || d != D) { fprintf(stderr, "bad header / dimension mismatch\n"); exit(2); }
	T = t; sliceVol.assign(T, 0);
	for (int v = 0; v < nv; v++) { int tt; if (fscanf(f, "%d", &tt) != 1) exit(2); allocV(tt); }
	if (fscanf(f, "%ld", &ns) != 1) exit(2);
	for (long i = 0; i < ns; i++) {
		int id = allocS();
		for (int j = 0; j <= D; j++) if (fscanf(f, "%d", &S[id].v[j]) != 1) exit(2);
		for (int j = 0; j <= D; j++) if (fscanf(f, "%d", &S[id].n[j]) != 1) exit(2);
		account(S[id].v, +1);
		for (int j = 0; j <= D; j++) vsimp[S[id].v[j]] = id;
	}
	fclose(f);
}

int main(int argc, char** argv) {
	std::map<std::string, std::string> P;
	for (int i = 1; i < argc; i++) {
		std::string a(argv[i]); size_t e = a.find('=');
		if (e == std::string::npos) { fprintf(stderr, "arguments are key=value\n"); return 1; }
		P[a.substr(0, e)] = a.substr(e + 1);
	}
	auto geti = [&](const char* k, long def) { return P.count(k) ? atol(P[k].c_str()) : def; };
	auto getd = [&](const char* k, double def) { return P.count(k) ? atof(P[k].c_str()) : def; };
	D = (int)geti("D", 4); T = (int)geti("T", 8);
	if (D != 3 && D != 4) { fprintf(stderr, "D must be 3 or 4\n"); return 1; }
	K0 = getd("k0", 2.2); DELTA = getd("delta", D == 4 ? 0.6 : 0.0); KVOL = getd("kvol", 1.0);
	EPS = getd("eps", 0.00002); TARGET = geti("target", 2000);
	long thermal = geti("thermal", 100), measure = geti("measure", 100), ksteps = geti("ksteps", 100);
	long exportEvery = geti("export_every", 0), checkEvery = geti("check_every", 0);
	int tune = (int)geti("tune", 1);
	LOOSE = (int)geti("loose", 0);
	rng.seed((unsigned long long)geti("seed", 1));
	for (int k = 0; k < 4; k++) q[k] = getd((std::string("q") + char('0' + k)).c_str(), 1.0);
	std::string in = P.count("in") ? P["in"] : "", out = P.count("out") ? P["out"] : "";
	SUB.assign(D, {});
	for (int k = 0; k < D; k++) {
		for (int m = 0; m < (1 << (D + 1)); m++) if (__builtin_popcount(m) == k + 1) {
			std::array<int, 5> a = {0, 0, 0, 0, 0}; int p = 0;
			for (int i = 0; i <= D; i++) if (m >> i & 1) a[p++] = i;
			SUB[k].push_back(a);
		}
		binom[k] = (double)SUB[k].size();
	}
	if (in.empty()) { sliceVol.assign(T, 0); initMinimal(); } else load(in);
	printf("D=%d T=%d k0=%g delta=%g kvol=%g eps=%g target=%ld  start: N0=%ld NA=%ld NB=%ld\n",
	       D, T, K0, DELTA, KVOL, EPS, TARGET, N0, NA, NB);
	if (!check(true)) return 3;

	double sumA = 0;
	long ramp = geti("ramp", 0), finalTarget = TARGET, startNA = NA;   // grow gently: a fast ramp inflates the stalk
	for (long sw = 1; sw <= thermal + measure; sw++) {
		bool th = sw <= thermal;
		if (ramp > 0) TARGET = sw >= ramp ? finalTarget : startNA + (finalTarget - startNA) * sw / ramp;
		sumA = 0; long steps = ksteps * 1000;
		for (long i = 0; i < steps; i++) { attempt(); if ((i & 1023) == 0) sumA += (double)NA; }
		double meanA = sumA / ((steps + 1023) / 1024);
		if (th && tune) {
			double dk = EPS * (meanA - (double)TARGET);       // half of the mismatch implied by the volume term
			if (dk > 0.01) dk = 0.01; if (dk < -0.01) dk = -0.01;
			KVOL += dk;
		}
		if (checkEvery && sw % checkEvery == 0 && !check(false)) { check(true); return 3; }
		if (th) {
			if (sw % std::max(1L, thermal / 20) == 0 || sw <= 5)
				printf("THERMAL %ld kvol %.5f N0 %ld NA %ld NB %ld <NA> %.0f\n", sw, KVOL, N0, NA, NB, meanA);
		} else {
			printf("MEASURE %ld kvol %.5f N0 %ld NA %ld NB %ld\nPROFILE", sw - thermal, KVOL, N0, NA, NB);
			for (int t = 0; t < T; t++) printf(" %ld", sliceVol[t]);
			printf("\n");
			if (exportEvery && !out.empty() && (sw - thermal) % exportEvery == 0)
				save(out + "." + std::to_string(sw - thermal));
		}
		fflush(stdout);
	}
	if (!check(true)) return 3;
	if (!out.empty()) save(out);
	printf("EDGE-TEST (2->D move): new edge free %ld; already present and seen by local test %ld; already present, global test only %ld\n", nExistPass, nExistLocal, nExistGlobalOnly);
	const char* fam[2] = {"bulk", "suspended"};
	for (int a = 0; a < 2; a++) for (int k = 0; k < D; k++) if (nProp[a][k])
		printf("MOVES %s k=%d proposed %ld accepted %ld (%.4f)\n", fam[a], k, nProp[a][k], nAcc[a][k], (double)nAcc[a][k] / nProp[a][k]);
	return 0;
}
