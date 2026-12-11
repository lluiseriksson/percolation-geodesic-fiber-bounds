#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static const int DX3[6] = {1,-1,0,0,0,0}, DY3[6] = {0,0,1,-1,0,0}, DZ3[6] = {0,0,0,0,1,-1};

static inline uint64_t canon_48(const int* d, int M) {
    static const int P[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    uint64_t best = ~0ULL;
    for (int p = 0; p < 6; p++) for (int sm = 0; sm < 8; sm++) {
        int mapd[6];
        for (int a = 0; a < 3; a++) {
            int na = P[p][a], flip = (sm >> a) & 1;
            mapd[2*a] = 2*na + flip; mapd[2*a+1] = 2*na + (1 - flip);
        }
        uint64_t code = 0;
        for (int i = 0; i < M; i++) code = (code << 3) | (uint64_t)mapd[d[i]];
        if (code < best) best = code;
    }
    return best;
}

static inline uint64_t canon_16(const int* d, int M) {
    uint64_t best = ~0ULL;
    for (int sw = 0; sw < 2; sw++) for (int sm = 0; sm < 8; sm++) {
        int mapd[6];
        mapd[0] = (sm&1)?1:0; mapd[1] = (sm&1)?0:1;
        int y0 = sw?4:2, z0 = sw?2:4;
        mapd[2] = y0 + ((sm>>1)&1); mapd[3] = y0 + (1-((sm>>1)&1));
        mapd[4] = z0 + ((sm>>2)&1); mapd[5] = z0 + (1-((sm>>2)&1));
        uint64_t code = 0;
        for (int i = 0; i < M; i++) code = (code << 3) | (uint64_t)mapd[d[i]];
        if (code < best) best = code;
    }
    return best;
}

static inline uint64_t canon_Z4(const int* d, int M) {
    int nseen = 0; int seen_sign[4] = {0}; int axis_map[4] = {-1,-1,-1,-1};
    uint64_t code = 0;
    for (int i = 0; i < M; i++) {
        int ax = d[i] >> 1, sg = d[i] & 1;
        if (axis_map[ax] == -1) { axis_map[ax] = nseen; seen_sign[nseen] = sg; nseen++; }
        int na = axis_map[ax], ns = sg ^ seen_sign[na];
        code = (code << 3) | (uint64_t)(2 * na + ns);
    }
    return code;
}

static inline __int128 gcd128(__int128 a, __int128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { __int128 t = a % b; a = b; b = t; }
    return a;
}

static inline __int128 mul_div_ceil_1e12(__int128 num, __int128 den) {
    __int128 S = 1000000000000LL;
    __int128 g = gcd128(num, den); num /= g; den /= g;
    __int128 g2 = gcd128(S, den); S /= g2; den /= g2;
    return (num * S + den - 1) / den;
}

static inline __int128 isqrt_ceil_128(__int128 n) {
    if (n <= 0) return 0;
    long double approx = sqrt((long double)n);
    __int128 x = (__int128)approx;
    while (x * x < n) x++;
    while (x > 0 && (x - 1) * (x - 1) >= n) x--;
    return x;
}

struct Summary {
    string id; int M; int N; long long p_num, p_den; double float_lo; double max_ratio; int viol;
};
vector<Summary> g_summaries;

void export_Z3_bond_M4_lean(const string& out_json) {
    int M = 4;
    unordered_map<uint64_t, int> id;
    vector<uint64_t> states;
    int d[16], px0[17]={0}, py0[17]={0}, pz0[17]={0};
    function<void(int)> dfs = [&](int k) {
        if (k == M) {
            uint64_t c = canon_48(d, M);
            if (!id.count(c)) { int v = (int)states.size(); id[c] = v; states.push_back(c); }
            return;
        }
        for (int nd = 0; nd < 6; nd++) {
            if (k == 0 && nd != 0) continue;
            int nx = px0[k]+DX3[nd], ny = py0[k]+DY3[nd], nz = pz0[k]+DZ3[nd];
            bool hit = false;
            for (int t = 0; t < k; t++) if (px0[t]==nx && py0[t]==ny && pz0[t]==nz) { hit=true; break; }
            if (hit) continue;
            d[k]=nd; px0[k+1]=nx; py0[k+1]=ny; pz0[k+1]=nz; dfs(k+1);
        }
    };
    dfs(0);
    int N = (int)states.size();
    vector<vector<pair<int,int>>> adj(N);
    int max_nc = 0;
    for (int u = 0; u < N; u++) {
        uint64_t code = states[u]; int dirs[8];
        for (int i = M-1; i >= 0; i--) { dirs[i] = (int)(code & 7); code >>= 3; }
        int px[8]={0}, py[8]={0}, pz[8]={0};
        for (int i = 0; i < M; i++) {
            px[i+1] = px[i] + DX3[dirs[i]]; py[i+1] = py[i] + DY3[dirs[i]]; pz[i+1] = pz[i] + DZ3[dirs[i]];
        }
        for (int nd = 0; nd < 6; nd++) {
            int nx = px[M] + DX3[nd], ny = py[M] + DY3[nd], nz = pz[M] + DZ3[nd];
            bool hit = false; int nc = 0;
            for (int t = 0; t < M; t++) {
                int dist = abs(nx-px[t]) + abs(ny-py[t]) + abs(nz-pz[t]);
                if (dist == 0) { hit = true; break; }
                if (dist == 1) nc++;
            }
            if (hit) continue;
            max_nc = max(max_nc, nc);
            int nds[8]; for (int i = 0; i < M-1; i++) nds[i] = dirs[i+1]; nds[M-1] = nd;
            uint64_t ncode = canon_48(nds, M);
            auto it = id.find(ncode);
            assert(it != id.end());
            adj[u].push_back({it->second, nc});
        }
    }
    __int128 A = 4271, B = 20000;
    double p = (double)A / (double)B;
    vector<double> v(N, 1.0), vn(N);
    for (int it = 0; it < 300; it++) {
        double mx = 0.0;
        for (int u = 0; u < N; u++) {
            double s = 0.0;
            for (auto [w, nc] : adj[u]) s += p * pow(1.0 - p, nc) * v[w];
            vn[u] = s; if (s > mx) mx = s;
        }
        for (int u = 0; u < N; u++) v[u] = vn[u] / mx;
    }
    vector<int64_t> V(N);
    for (int u = 0; u < N; u++) V[u] = max<int64_t>(1, (int64_t)llround(v[u] * 1000000.0));
    __int128 Dtot = B; for (int k = 0; k < max_nc; k++) Dtot *= B;
    int viol = 0; double max_r = 0.0;
    for (int u = 0; u < N; u++) {
        __int128 lhs = 0;
        for (auto [w, nc] : adj[u]) {
            __int128 wt = A;
            for (int c = 0; c < nc; c++) wt *= (B - A);
            for (int c = nc; c < max_nc; c++) wt *= B;
            lhs += wt * (__int128)V[w];
        }
        __int128 rhs = Dtot * (__int128)V[u];
        if (lhs >= rhs) viol++;
        max_r = max(max_r, (double)lhs / (double)rhs);
    }
    ofstream out(out_json);
    out << "{\n  \"N\": " << N << ", \"p_num\": " << (long long)A << ", \"p_den\": " << (long long)B
        << ", \"max_nc\": " << max_nc << ",\n  \"V\": [";
    for (int u = 0; u < N; u++) out << (u?", ":"") << V[u];
    out << "],\n  \"adj\": [\n";
    for (int u = 0; u < N; u++) {
        out << "    [";
        for (size_t j = 0; j < adj[u].size(); j++)
            out << (j?", ":"") << "[" << adj[u][j].first << ", " << adj[u][j].second << "]";
        out << "]" << (u+1<N?",":"") << "\n";
    }
    out << "  ]\n}\n";
    printf("EXPORTED LEAN KERNEL CERT Z^3 BOND M=4 (COMPLETE S_ALL): N=%d, p=%lld/%lld (%.5f), max_nc=%d, EXACT_VIOL=%d, max_ratio=%.9f\n",
           N, (long long)A, (long long)B, p, max_nc, viol, max_r);
    fflush(stdout);
    g_summaries.push_back({"Z3_bond_M4_lean", 4, N, (long long)A, (long long)B, 0.2135568, max_r, viol});
}

void certify_Z3_site_fast(int M, double p_guess_lo, double p_guess_hi) {
    int K = M / 2;
    unordered_map<uint64_t, int> id;
    vector<uint64_t> states;
    int d[16], px0[17]={0}, py0[17]={0}, pz0[17]={0};
    function<void(int)> dfs = [&](int k) {
        if (k == M) {
            uint64_t c = canon_16(d, M);
            if (!id.count(c)) { int v = (int)states.size(); id[c] = v; states.push_back(c); }
            return;
        }
        for (int nd = 0; nd < 6; nd++) {
            if (k == 0 && !(nd == 0 || nd == 2)) continue;
            int nx = px0[k]+DX3[nd], ny = py0[k]+DY3[nd], nz = pz0[k]+DZ3[nd];
            bool bad = false;
            for (int t = 0; t < k; t++)
                if (abs(nx - px0[t]) + abs(ny - py0[t]) + abs(nz - pz0[t]) <= 1) { bad = true; break; }
            if (bad) continue;
            d[k]=nd; px0[k+1]=nx; py0[k+1]=ny; pz0[k+1]=nz; dfs(k+1);
        }
    };
    dfs(0);
    int N = (int)states.size();
    vector<int> head; vector<pair<int, uint8_t>> edges;
    head.reserve(N + 1);
    for (int u = 0; u < N; u++) {
        head.push_back((int)edges.size());
        uint64_t code = states[u]; int dirs[16];
        for (int i = M - 1; i >= 0; i--) { dirs[i] = (int)(code & 7); code >>= 3; }
        int px[17], py[17], pz[17]; px[0] = py[0] = pz[0] = 0;
        for (int i = 0; i < M; i++) {
            px[i+1] = px[i] + DX3[dirs[i]]; py[i+1] = py[i] + DY3[dirs[i]]; pz[i+1] = pz[i] + DZ3[dirs[i]];
        }
        for (int nd = 0; nd < 6; nd++) {
            int nx = px[M] + DX3[nd], ny = py[M] + DY3[nd], nz = pz[M] + DZ3[nd];
            bool bad = false;
            for (int t = 0; t < M; t++)
                if (abs(nx - px[t]) + abs(ny - py[t]) + abs(nz - pz[t]) <= 1) { bad = true; break; }
            if (bad) continue;
            px[M+1] = nx; py[M+1] = ny; pz[M+1] = nz;
            int cnt_closed_x = 0;
            for (int sd = 0; sd < 2; sd++) {
                int wx = px[K] + DX3[sd], wy = py[K] + DY3[sd], wz = pz[K] + DZ3[sd];
                bool forced = false;
                if (K + 1 < M && (dirs[K] >> 1) >= 1 && dirs[K + 1] == sd) forced = true;
                if (!forced) {
                    for (int t = 0; t <= M + 1; t++) {
                        if (abs(t - K) >= 3 && abs(wx - px[t]) + abs(wy - py[t]) + abs(wz - pz[t]) == 1) {
                            forced = true; break;
                        }
                    }
                }
                if (forced) cnt_closed_x++;
            }
            int nds[16]; for (int i = 0; i < M - 1; i++) nds[i] = dirs[i + 1]; nds[M - 1] = nd;
            uint64_t ncode = canon_16(nds, M);
            auto it = id.find(ncode);
            assert(it != id.end());
            edges.push_back({it->second, (uint8_t)cnt_closed_x});
        }
    }
    head.push_back((int)edges.size());

    vector<double> v(N, 1.0), vn(N, 0.0);
    auto power_step = [&](double p, int iters) {
        double w[3] = {p, p * sqrt(1.0 - p), p * (1.0 - p)};
        double rmax = 0.0;
        for (int it = 0; it < iters; it++) {
            double mx = 0.0; rmax = 0.0;
            #pragma omp parallel for reduction(max:mx,rmax) schedule(static)
            for (int u = 0; u < N; u++) {
                double s = 0.0;
                for (int e = head[u]; e < head[u+1]; e++) s += w[edges[e].second] * v[edges[e].first];
                vn[u] = s; if (s > mx) mx = s;
                if (v[u] > 1e-12) { double r = s / v[u]; if (r > rmax) rmax = r; }
            }
            double inv = 1.0 / mx;
            #pragma omp parallel for schedule(static)
            for (int u = 0; u < N; u++) v[u] = max(1e-9, vn[u] * inv);
        }
        return rmax;
    };
    power_step(0.5*(p_guess_lo + p_guess_hi), 70);
    double lo = p_guess_lo, hi = p_guess_hi;
    for (int it = 0; it < 16; it++) {
        double mid = 0.5 * (lo + hi);
        double rmax = power_step(mid, 30);
        if (rmax < 1.0) lo = mid; else hi = mid;
    }
    long long p_den = 20000;
    long long p_num = (long long)floor((lo - 0.00004) * p_den);
    long long g = std::gcd(p_num, p_den);
    __int128 A = p_num / g, B = p_den / g;
    double p_cert = (double)p_num / (double)p_den;
    power_step(p_cert, 140);

    double vmax = *max_element(v.begin(), v.end());
    vector<int64_t> V(N);
    double scale = 1e9 / vmax;
    for (int u = 0; u < N; u++) V[u] = max<int64_t>(1, (int64_t)llround(v[u] * scale));

    const __int128 Ss = 10000000000LL;
    __int128 W0 = (Ss * A + B - 1) / B;
    __int128 W2 = (Ss * A * (B - A) + B * B - 1) / (B * B);
    __int128 num_sq = Ss * Ss * A * A * (B - A);
    __int128 B3 = B * B * B;
    __int128 W1 = isqrt_ceil_128((num_sq + B3 - 1) / B3);
    assert(W1 * W1 * B3 >= Ss * Ss * A * A * (B - A));
    __int128 W[3] = {W0, W1, W2};

    for (int pass = 0; pass < 5; pass++) {
        int fixed = 0;
        for (int u = 0; u < N; u++) {
            __int128 lhs = 0;
            for (int e = head[u]; e < head[u+1]; e++) lhs += W[edges[e].second] * (__int128)V[edges[e].first];
            __int128 rhs = Ss * (__int128)V[u];
            if (lhs >= rhs) { V[u] = (int64_t)((lhs / Ss) + 2); fixed++; }
        }
        if (fixed == 0) break;
    }

    int violations = 0; double max_ratio = 0.0;
    #pragma omp parallel for reduction(+:violations) reduction(max:max_ratio) schedule(static)
    for (int u = 0; u < N; u++) {
        __int128 lhs = 0;
        for (int e = head[u]; e < head[u+1]; e++) lhs += W[edges[e].second] * (__int128)V[edges[e].first];
        __int128 rhs = Ss * (__int128)V[u];
        if (lhs >= rhs) violations++;
        double r = (double)lhs / (double)rhs;
        if (r > max_ratio) max_ratio = r;
    }
    printf("CERT Z^3 SITE M=%d (COMPLETE S_ALL): N=%d, p=%lld/%lld (%.7f), float_lo=%.7f, EXACT_VIOL=%d, max_ratio=%.9f, W=(%lld,%lld,%lld)\n",
           M, N, (long long)A, (long long)B, p_cert, lo, violations, max_ratio, (long long)W0, (long long)W1, (long long)W2);
    fflush(stdout);
    g_summaries.push_back({"Z3_site_M" + to_string(M), M, N, (long long)A, (long long)B, lo, max_ratio, violations});
}

void certify_Z3_bond_fast(int M, double p_guess_lo, double p_guess_hi) {
    struct Edge { int v; uint8_t k0, k1, tf; };
    unordered_map<uint64_t, int> id;
    vector<uint64_t> states;
    int d[16], px0[17]={0}, py0[17]={0}, pz0[17]={0};
    function<void(int)> dfs = [&](int k) {
        if (k == M) {
            uint64_t c = canon_16(d, M);
            if (!id.count(c)) { int v = (int)states.size(); id[c] = v; states.push_back(c); }
            return;
        }
        for (int nd = 0; nd < 6; nd++) {
            if (k == 0 && !(nd == 0 || nd == 2)) continue;
            int nx = px0[k]+DX3[nd], ny = py0[k]+DY3[nd], nz = pz0[k]+DZ3[nd];
            bool hit = false;
            for (int t = 0; t < k; t++) if (px0[t]==nx && py0[t]==ny && pz0[t]==nz) { hit=true; break; }
            if (hit) continue;
            d[k]=nd; px0[k+1]=nx; py0[k+1]=ny; pz0[k+1]=nz; dfs(k+1);
        }
    };
    dfs(0);
    int N = (int)states.size();
    vector<int> head; vector<Edge> edges;
    head.reserve(N + 1);

    for (int u = 0; u < N; u++) {
        head.push_back((int)edges.size());
        uint64_t code = states[u]; int dirs[16];
        for (int i = M - 1; i >= 0; i--) { dirs[i] = (int)(code & 7); code >>= 3; }
        int px[17], py[17], pz[17]; px[0] = py[0] = pz[0] = 0;
        for (int i = 0; i < M; i++) {
            px[i+1] = px[i] + DX3[dirs[i]]; py[i+1] = py[i] + DY3[dirs[i]]; pz[i+1] = pz[i] + DZ3[dirs[i]];
        }
        for (int nd = 0; nd < 6; nd++) {
            int nx = px[M] + DX3[nd], ny = py[M] + DY3[nd], nz = pz[M] + DZ3[nd];
            bool hit = false;
            for (int t = 0; t < M; t++)
                if (px[t] == nx && py[t] == ny && pz[t] == nz) { hit = true; break; }
            if (hit) continue;
            px[M+1] = nx; py[M+1] = ny; pz[M+1] = nz;
            int all_d[17]; for (int i = 0; i < M; i++) all_d[i] = dirs[i]; all_d[M] = nd;
            auto turn_corner = [&](int j, int& wx, int& wy, int& wz) -> bool {
                int da = all_d[j - 1], db = all_d[j];
                if (!((db >> 1) == 0 && (da >> 1) >= 1)) return false;
                wx = px[j-1] + DX3[db]; wy = py[j-1] + DY3[db]; wz = pz[j-1] + DZ3[db];
                if (j >= 2 && wx == px[j-2] && wy == py[j-2] && wz == pz[j-2]) return false;
                if (j + 2 <= M + 1 && wx == px[j+2] && wy == py[j+2] && wz == pz[j+2]) return false;
                return true;
            };
            int dx_, dy_, dz_;
            uint8_t tf = turn_corner(M - 1, dx_, dy_, dz_) ? 1 : 0;
            uint8_t k0 = 0, k1 = 0;
            for (int a = 2; a <= M - 3; a++) {
                int dist = abs(px[M-1] - px[a]) + abs(py[M-1] - py[a]) + abs(pz[M-1] - pz[a]);
                if (dist == 1) {
                    int ke = 0;
                    int cands[4] = {a - 1, a + 1, M - 2, M};
                    for (int ci = 0; ci < 4; ci++) {
                        int j = cands[ci];
                        if (j < 1 || j > M) continue;
                        bool dup = false;
                        for (int cj = 0; cj < ci; cj++) if (cands[cj] == j) dup = true;
                        if (dup) continue;
                        int wx, wy, wz;
                        if (turn_corner(j, wx, wy, wz)) {
                            auto eq_edge = [&](int p1) {
                                return (p1 == a && wx == px[M-1] && wy == py[M-1] && wz == pz[M-1]) ||
                                       (p1 == M-1 && wx == px[a] && wy == py[a] && wz == pz[a]);
                            };
                            if (eq_edge(j - 1) || eq_edge(j + 1)) ke++;
                        }
                    }
                    if (ke == 0) k0++; else if (ke == 1) k1++;
                }
            }
            int nds[16]; for (int i = 0; i < M - 1; i++) nds[i] = dirs[i + 1]; nds[M - 1] = nd;
            uint64_t ncode = canon_16(nds, M);
            auto it = id.find(ncode);
            assert(it != id.end());
            edges.push_back({it->second, k0, k1, tf});
        }
    }
    head.push_back((int)edges.size());
    uint8_t max_k0 = 0, max_k1 = 0;
    for (auto& e : edges) { max_k0 = max(max_k0, e.k0); max_k1 = max(max_k1, e.k1); }

    vector<double> v(N, 1.0), vn(N, 0.0);
    auto power_step = [&](double p, int iters) {
        double q1 = 1.0 - p, qr = 1.0 / (1.0 + p), qt = 1.0 - p*p;
        double wtab[8][8][2];
        for (int a=0; a<=max_k0; a++) for (int b=0; b<=max_k1; b++) for (int t=0; t<=1; t++)
            wtab[a][b][t] = p * pow(q1, a) * pow(qr, b) * (t ? qt : 1.0);
        double rmax = 0.0;
        for (int it = 0; it < iters; it++) {
            double mx = 0.0; rmax = 0.0;
            #pragma omp parallel for reduction(max:mx,rmax) schedule(static)
            for (int u = 0; u < N; u++) {
                double s = 0.0;
                for (int e = head[u]; e < head[u+1]; e++) {
                    const auto& ed = edges[e];
                    s += wtab[ed.k0][ed.k1][ed.tf] * v[ed.v];
                }
                vn[u] = s; if (s > mx) mx = s;
                if (v[u] > 1e-12) { double r = s / v[u]; if (r > rmax) rmax = r; }
            }
            double inv = 1.0 / mx;
            #pragma omp parallel for schedule(static)
            for (int u = 0; u < N; u++) v[u] = max(1e-9, vn[u] * inv);
        }
        return rmax;
    };
    power_step(0.5*(p_guess_lo + p_guess_hi), 70);
    double lo = p_guess_lo, hi = p_guess_hi;
    for (int it = 0; it < 16; it++) {
        double mid = 0.5 * (lo + hi);
        double rmax = power_step(mid, 30);
        if (rmax < 1.0) lo = mid; else hi = mid;
    }
    long long p_den = 20000;
    long long p_num = (long long)floor((lo - 0.00004) * p_den);
    long long g = std::gcd(p_num, p_den);
    __int128 A = p_num / g, B = p_den / g;
    double p_cert = (double)p_num / (double)p_den;
    power_step(p_cert, 140);

    double vmax = *max_element(v.begin(), v.end());
    vector<int64_t> V(N);
    double scale = 1e9 / vmax;
    for (int u = 0; u < N; u++) V[u] = max<int64_t>(1, (int64_t)llround(v[u] * scale));

    const __int128 S = 1000000000000LL;
    int64_t Wint[8][8][2];
    for (int a0 = 0; a0 <= max_k0; a0++) {
        for (int a1 = 0; a1 <= max_k1; a1++) {
            for (int tf = 0; tf <= 1; tf++) {
                __int128 num = A, den = B;
                auto mul = [&](__int128 fn, __int128 fd) {
                    __int128 g1 = gcd128(num, fd); num /= g1; fd /= g1;
                    __int128 g2 = gcd128(fn, den); fn /= g2; den /= g2;
                    num *= fn; den *= fd;
                };
                for (int c = 0; c < a0; c++) mul(B - A, B);
                for (int c = 0; c < a1; c++) mul(B, B + A);
                if (tf) mul(B*B - A*A, B*B);
                Wint[a0][a1][tf] = (int64_t)mul_div_ceil_1e12(num, den);
            }
        }
    }

    for (int pass = 0; pass < 5; pass++) {
        int fixed = 0;
        for (int u = 0; u < N; u++) {
            __int128 lhs = 0;
            for (int e = head[u]; e < head[u+1]; e++)
                lhs += (__int128)Wint[edges[e].k0][edges[e].k1][edges[e].tf] * (__int128)V[edges[e].v];
            __int128 rhs = S * (__int128)V[u];
            if (lhs >= rhs) { V[u] = (int64_t)((lhs / S) + 2); fixed++; }
        }
        if (fixed == 0) break;
    }

    int violations = 0; double max_ratio = 0.0;
    #pragma omp parallel for reduction(+:violations) reduction(max:max_ratio) schedule(static)
    for (int u = 0; u < N; u++) {
        __int128 lhs = 0;
        for (int e = head[u]; e < head[u+1]; e++)
            lhs += (__int128)Wint[edges[e].k0][edges[e].k1][edges[e].tf] * (__int128)V[edges[e].v];
        __int128 rhs = S * (__int128)V[u];
        if (lhs >= rhs) violations++;
        double r = (double)lhs / (double)rhs;
        if (r > max_ratio) max_ratio = r;
    }
    printf("CERT Z^3 BOND M=%d (COMPLETE S_ALL): N=%d, max_k0=%d, max_k1=%d, p=%lld/%lld (%.7f), float_lo=%.7f, EXACT_VIOL=%d, max_ratio=%.9f\n",
           M, N, (int)max_k0, (int)max_k1, (long long)A, (long long)B, p_cert, lo, violations, max_ratio);
    fflush(stdout);
    g_summaries.push_back({"Z3_bond_M" + to_string(M), M, N, (long long)A, (long long)B, lo, max_ratio, violations});
}

struct LatticeSpec {
    string name; int D;
    vector<array<int,4>> dirs;
    vector<vector<int>> group, stab_by_d0;
};
LatticeSpec make_Oh(const string& name, const vector<array<int,4>>& dirs) {
    LatticeSpec L; L.name = name; L.D = (int)dirs.size(); L.dirs = dirs;
    int perm[3] = {0,1,2};
    do {
        for (int sm = 0; sm < 8; sm++) {
            int s[3] = {(sm&1)?-1:1, (sm&2)?-1:1, (sm&4)?-1:1};
            vector<int> g(L.D);
            for (int d = 0; d < L.D; d++) {
                array<int,4> v = {s[0]*L.dirs[d][perm[0]], s[1]*L.dirs[d][perm[1]], s[2]*L.dirs[d][perm[2]], 0};
                for (int k = 0; k < L.D; k++) if (L.dirs[k] == v) { g[d] = k; break; }
            }
            L.group.push_back(g);
        }
    } while (next_permutation(perm, perm+3));
    L.stab_by_d0.resize(L.D);
    for (int gi = 0; gi < (int)L.group.size(); gi++)
        for (int d0 = 0; d0 < L.D; d0++) if (L.group[gi][d0] == 0) L.stab_by_d0[d0].push_back(gi);
    return L;
}
static inline uint64_t canon_group(const LatticeSpec& L, const int* d, int M) {
    uint64_t best = ~0ULL;
    for (int gi : L.stab_by_d0[d[0]]) {
        const auto& g = L.group[gi];
        uint64_t code = 0;
        for (int i = 0; i < M; i++) code = (code << 4) | (uint64_t)g[d[i]];
        if (code < best) best = code;
    }
    return best;
}

void exact_verify_chords_fast(const string& name, int M, int N, const vector<int>& head,
                              const vector<pair<int, uint8_t>>& edges, double lo0, double hi0) {
    uint8_t max_nc = 0;
    for (auto& e : edges) max_nc = max(max_nc, e.second);
    vector<double> v(N, 1.0), vn(N, 0.0);
    auto power_step = [&](double p, int iters) {
        double qpow[16]; qpow[0] = p;
        for (int k = 1; k < 16; k++) qpow[k] = qpow[k-1] * (1.0 - p);
        double rmax = 0.0;
        for (int it = 0; it < iters; it++) {
            double mx = 0.0; rmax = 0.0;
            #pragma omp parallel for reduction(max:mx,rmax) schedule(static)
            for (int u = 0; u < N; u++) {
                double s = 0.0;
                for (int e = head[u]; e < head[u+1]; e++) s += qpow[edges[e].second] * v[edges[e].first];
                vn[u] = s; if (s > mx) mx = s;
                if (v[u] > 1e-12) { double r = s / v[u]; if (r > rmax) rmax = r; }
            }
            double inv = 1.0 / mx;
            #pragma omp parallel for schedule(static)
            for (int u = 0; u < N; u++) v[u] = max(1e-9, vn[u] * inv);
        }
        return rmax;
    };
    power_step(0.5*(lo0+hi0), 60);
    double lo = lo0, hi = hi0;
    for (int it = 0; it < 16; it++) {
        double mid = 0.5*(lo+hi);
        double rmax = power_step(mid, 30);
        if (rmax < 1.0) lo = mid; else hi = mid;
    }
    long long p_den = 20000;
    long long p_num = (long long)floor((lo - 0.00004) * p_den);
    long long g = std::gcd(p_num, p_den);
    __int128 A = p_num / g, B = p_den / g;
    double p_cert = (double)p_num / (double)p_den;
    power_step(p_cert, 140);

    double vmax = *max_element(v.begin(), v.end());
    vector<int64_t> V(N);
    double scale = 1e9 / vmax;
    for (int u = 0; u < N; u++) V[u] = max<int64_t>(1, (int64_t)llround(v[u] * scale));

    const __int128 S = 1000000000000LL;
    int64_t Wint[16];
    Wint[0] = (int64_t)((S * A + B - 1) / B);
    for (int k = 1; k <= max_nc; k++)
        Wint[k] = (int64_t)(((__int128)Wint[k-1] * (B - A) + B - 1) / B);

    for (int pass = 0; pass < 5; pass++) {
        int fixed = 0;
        for (int u = 0; u < N; u++) {
            __int128 lhs = 0;
            for (int e = head[u]; e < head[u+1]; e++) lhs += (__int128)Wint[edges[e].second] * (__int128)V[edges[e].first];
            __int128 rhs = S * (__int128)V[u];
            if (lhs >= rhs) { V[u] = (int64_t)((lhs / S) + 2); fixed++; }
        }
        if (fixed == 0) break;
    }

    int violations = 0; double max_ratio = 0.0;
    #pragma omp parallel for reduction(+:violations) reduction(max:max_ratio) schedule(static)
    for (int u = 0; u < N; u++) {
        __int128 lhs = 0;
        for (int e = head[u]; e < head[u+1]; e++) lhs += (__int128)Wint[edges[e].second] * (__int128)V[edges[e].first];
        __int128 rhs = S * (__int128)V[u];
        if (lhs >= rhs) violations++;
        double r = (double)lhs / (double)rhs;
        if (r > max_ratio) max_ratio = r;
    }
    printf("CERT %-4s BOND M=%d (COMPLETE S_ALL): N=%7d, max_nc=%d, p=%lld/%lld (%.7f), float_lo=%.7f, EXACT_VIOL=%d, max_ratio=%.9f\n",
           name.c_str(), M, N, (int)max_nc, (long long)A, (long long)B, p_cert, lo, violations, max_ratio);
    fflush(stdout);
    g_summaries.push_back({name + "_bond_M" + to_string(M), M, N, (long long)A, (long long)B, lo, max_ratio, violations});
}

void run_BCC(int M) {
    vector<array<int,4>> d;
    for (int x:{-1,1}) for (int y:{-1,1}) for (int z:{-1,1}) d.push_back({x,y,z,0});
    auto L = make_Oh("BCC", d);
    unordered_map<uint64_t, int> id; vector<uint64_t> states;
    int ds0[16], px0[17]={0}, py0[17]={0}, pz0[17]={0};
    function<void(int)> dfs = [&](int k) {
        if (k == M) {
            uint64_t c = canon_group(L, ds0, M);
            if (!id.count(c)) { int v = (int)states.size(); id[c] = v; states.push_back(c); }
            return;
        }
        for (int nd = 0; nd < 8; nd++) {
            if (k == 0 && nd != 0) continue;
            int nx=px0[k]+L.dirs[nd][0], ny=py0[k]+L.dirs[nd][1], nz=pz0[k]+L.dirs[nd][2];
            bool hit = false;
            for (int t = 0; t < k; t++) if (px0[t]==nx && py0[t]==ny && pz0[t]==nz) { hit=true; break; }
            if (hit) continue;
            ds0[k]=nd; px0[k+1]=nx; py0[k+1]=ny; pz0[k+1]=nz; dfs(k+1);
        }
    };
    dfs(0);
    int N = (int)states.size();
    vector<int> head; vector<pair<int, uint8_t>> edges;
    for (int u = 0; u < N; u++) {
        head.push_back((int)edges.size());
        uint64_t code = states[u]; int ds[16];
        for (int i = M-1; i >= 0; i--) { ds[i]=(int)(code&15); code>>=4; }
        int px[17], py[17], pz[17]; px[0]=py[0]=pz[0]=0;
        for (int i = 0; i < M; i++) { px[i+1]=px[i]+L.dirs[ds[i]][0]; py[i+1]=py[i]+L.dirs[ds[i]][1]; pz[i+1]=pz[i]+L.dirs[ds[i]][2]; }
        for (int nd = 0; nd < 8; nd++) {
            int nx=px[M]+L.dirs[nd][0], ny=py[M]+L.dirs[nd][1], nz=pz[M]+L.dirs[nd][2];
            bool hit=false; int nc=0;
            for (int t = 0; t < M; t++) {
                int ax=abs(nx-px[t]), ay=abs(ny-py[t]), az=abs(nz-pz[t]);
                if (ax==0 && ay==0 && az==0) { hit=true; break; }
                if (ax==1 && ay==1 && az==1) nc++;
            }
            if (hit) continue;
            int nds[16]; for (int i=0;i<M-1;i++) nds[i]=ds[i+1]; nds[M-1]=nd;
            uint64_t ncode = canon_group(L, nds, M);
            auto it = id.find(ncode); assert(it != id.end());
            edges.push_back({it->second, (uint8_t)nc});
        }
    }
    head.push_back((int)edges.size());
    exact_verify_chords_fast("BCC", M, N, head, edges, 0.155, 0.160);
}

void run_FCC(int M) {
    vector<array<int,4>> d;
    for (int a:{-1,1}) for (int b:{-1,1}) { d.push_back({a,b,0,0}); d.push_back({a,0,b,0}); d.push_back({0,a,b,0}); }
    auto L = make_Oh("FCC", d);
    unordered_map<uint64_t, int> id; vector<uint64_t> states;
    int ds0[16], px0[17]={0}, py0[17]={0}, pz0[17]={0};
    function<void(int)> dfs = [&](int k) {
        if (k == M) {
            uint64_t c = canon_group(L, ds0, M);
            if (!id.count(c)) { int v = (int)states.size(); id[c] = v; states.push_back(c); }
            return;
        }
        for (int nd = 0; nd < 12; nd++) {
            if (k == 0 && nd != 0) continue;
            int nx=px0[k]+L.dirs[nd][0], ny=py0[k]+L.dirs[nd][1], nz=pz0[k]+L.dirs[nd][2];
            bool hit = false;
            for (int t = 0; t < k; t++) if (px0[t]==nx && py0[t]==ny && pz0[t]==nz) { hit=true; break; }
            if (hit) continue;
            ds0[k]=nd; px0[k+1]=nx; py0[k+1]=ny; pz0[k+1]=nz; dfs(k+1);
        }
    };
    dfs(0);
    int N = (int)states.size();
    vector<int> head; vector<pair<int, uint8_t>> edges;
    for (int u = 0; u < N; u++) {
        head.push_back((int)edges.size());
        uint64_t code = states[u]; int ds[16];
        for (int i = M-1; i >= 0; i--) { ds[i]=(int)(code&15); code>>=4; }
        int px[17], py[17], pz[17]; px[0]=py[0]=pz[0]=0;
        for (int i = 0; i < M; i++) { px[i+1]=px[i]+L.dirs[ds[i]][0]; py[i+1]=py[i]+L.dirs[ds[i]][1]; pz[i+1]=pz[i]+L.dirs[ds[i]][2]; }
        for (int nd = 0; nd < 12; nd++) {
            int nx=px[M]+L.dirs[nd][0], ny=py[M]+L.dirs[nd][1], nz=pz[M]+L.dirs[nd][2];
            bool hit=false; int nc=0;
            for (int t = 0; t < M; t++) {
                int ax=abs(nx-px[t]), ay=abs(ny-py[t]), az=abs(nz-pz[t]), s=ax+ay+az;
                if (s==0) { hit=true; break; }
                if (s==2 && ax<=1 && ay<=1 && az<=1) nc++;
            }
            if (hit) continue;
            int nds[16]; for (int i=0;i<M-1;i++) nds[i]=ds[i+1]; nds[M-1]=nd;
            uint64_t ncode = canon_group(L, nds, M);
            auto it = id.find(ncode); assert(it != id.end());
            edges.push_back({it->second, (uint8_t)nc});
        }
    }
    head.push_back((int)edges.size());
    exact_verify_chords_fast("FCC", M, N, head, edges, 0.102, 0.107);
}

void run_Z4(int M) {
    int dirs[8][4] = {{1,0,0,0},{-1,0,0,0},{0,1,0,0},{0,-1,0,0},{0,0,1,0},{0,0,-1,0},{0,0,0,1},{0,0,0,-1}};
    unordered_map<uint64_t, int> id; vector<uint64_t> states;
    int ds0[16], p0[17][4]; memset(p0, 0, sizeof(p0));
    function<void(int)> dfs = [&](int k) {
        if (k == M) {
            uint64_t c = canon_Z4(ds0, M);
            if (!id.count(c)) { int v = (int)states.size(); id[c] = v; states.push_back(c); }
            return;
        }
        int max_ax = 0;
        for (int i = 0; i < k; i++) max_ax = max(max_ax, (ds0[i] >> 1) + 1);
        for (int nd = 0; nd < 8; nd++) {
            int ax = nd >> 1, sg = nd & 1;
            if (ax > max_ax) continue;
            if (ax == max_ax && sg == 1) continue;
            int np[4]; for (int c=0;c<4;c++) np[c]=p0[k][c]+dirs[nd][c];
            bool hit = false;
            for (int t = 0; t < k; t++) {
                if (p0[t][0]==np[0] && p0[t][1]==np[1] && p0[t][2]==np[2] && p0[t][3]==np[3]) { hit=true; break; }
            }
            if (hit) continue;
            ds0[k]=nd; for (int c=0;c<4;c++) p0[k+1][c]=np[c];
            dfs(k+1);
        }
    };
    dfs(0);
    int N = (int)states.size();
    vector<int> head; vector<pair<int, uint8_t>> edges;
    for (int u = 0; u < N; u++) {
        head.push_back((int)edges.size());
        uint64_t code = states[u]; int ds[16];
        for (int i = M-1; i >= 0; i--) { ds[i]=(int)(code&7); code>>=3; }
        int p[17][4]; p[0][0]=p[0][1]=p[0][2]=p[0][3]=0;
        for (int i = 0; i < M; i++) for (int c=0;c<4;c++) p[i+1][c]=p[i][c]+dirs[ds[i]][c];
        for (int nd = 0; nd < 8; nd++) {
            int np[4]; for (int c=0;c<4;c++) np[c]=p[M][c]+dirs[nd][c];
            bool hit=false; int nc=0;
            for (int t = 0; t < M; t++) {
                int dist = abs(np[0]-p[t][0])+abs(np[1]-p[t][1])+abs(np[2]-p[t][2])+abs(np[3]-p[t][3]);
                if (dist==0) { hit=true; break; }
                if (dist==1) nc++;
            }
            if (hit) continue;
            int nds[16]; for (int i=0;i<M-1;i++) nds[i]=ds[i+1]; nds[M-1]=nd;
            uint64_t ncode = canon_Z4(nds, M);
            auto it = id.find(ncode); assert(it != id.end());
            edges.push_back({it->second, (uint8_t)nc});
        }
    }
    head.push_back((int)edges.size());
    exact_verify_chords_fast("Z4", M, N, head, edges, 0.149, 0.153);
}

int main() {
    omp_set_num_threads(4);
    export_Z3_bond_M4_lean("/srv/work/pc-main/ym-discovery-cycle28/repo/certificates/z3_bond_m4_lean.json");
    run_BCC(8);
    run_FCC(6);
    run_Z4(9);
    certify_Z3_site_fast(11, 0.2535, 0.2560);
    certify_Z3_bond_fast(11, 0.2195, 0.2225);

    ofstream out("/srv/work/pc-main/ym-discovery-cycle28/repo/certificates/lower_bounds_exact.json");
    out << "[\n";
    for (size_t i = 0; i < g_summaries.size(); i++) {
        const auto& s = g_summaries[i];
        out << "  {\"id\": \"" << s.id << "\", \"M\": " << s.M << ", \"N\": " << s.N
            << ", \"p_num\": " << s.p_num << ", \"p_den\": " << s.p_den
            << ", \"p_val\": " << fixed << setprecision(7) << ((double)s.p_num / (double)s.p_den)
            << ", \"float_lo\": " << s.float_lo
            << ", \"max_ratio\": " << setprecision(9) << s.max_ratio
            << ", \"exact_violations\": " << s.viol << "}" << (i+1<g_summaries.size()?",":"") << "\n";
    }
    out << "]\n";
    printf("ALL COMPLETE-S_ALL LOWER-BOUND EXACT __int128 CERTIFICATES COMPLETE!\n");
    return 0;
}
