#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <chrono>
#include <omp.h>
using namespace std;

static inline int modinv(int a, int p) {
    int res = 1, b = p - 2; long long base = a % p;
    while (b) { if (b & 1) res = (res * base) % p; base = (base * base) % p; b >>= 1; }
    return res;
}

int main(int argc, char** argv) {
    // Reads augmented matrix [M_{>=1} | b] with (ncols_var + 1) columns (last col = constant term b).
    // Verifies rank(M_{>=1}) == ncols_var, verifies consistency (last col has no pivot!),
    // and back-substitutes to output the unique solution for the last 15 variables (X_0..X_14)!
    if (argc < 2) { cerr << "Usage: gf_rank_verify <augmented_matrix_file>\n"; return 1; }
    auto t0 = chrono::steady_clock::now();
    ifstream in(argv[1]);
    int nrows, ncols_var, P;
    in >> nrows >> ncols_var >> P;
    int ncols = ncols_var + 1;
    vector<vector<pair<int,uint16_t>>> input_rows(nrows);
    for (int r = 0; r < nrows; r++) {
        int nnz; in >> nnz;
        input_rows[r].resize(nnz);
        for (int j = 0; j < nnz; j++) {
            int c, v; in >> c >> v;
            input_rows[r][j] = {c, (uint16_t)v};
        }
    }

    const int BLOCK = 64;
    vector<vector<uint16_t>> piv(ncols);
    vector<int> piv_len(ncols, 0);
    vector<bool> has_piv(ncols, false);
    int rank_var = 0;

    vector<vector<int64_t>> buf(BLOCK, vector<int64_t>(ncols, 0));
    vector<int> min_c(BLOCK, ncols);

    for (int base = 0; base < nrows; base += BLOCK) {
        int bsz = min(BLOCK, nrows - base);
        #pragma omp parallel for schedule(static)
        for (int b = 0; b < bsz; b++) {
            auto& row = buf[b];
            fill(row.begin(), row.end(), 0);
            int mc = ncols;
            for (auto& kv : input_rows[base + b]) {
                row[kv.first] = kv.second;
                if (kv.first < mc) mc = kv.first;
            }
            for (int c = mc; c < ncols; c++) {
                int64_t v = row[c] % P;
                if (v < 0) v += P;
                row[c] = v;
                if (v != 0 && has_piv[c]) {
                    const uint16_t* pv = piv[c].data();
                    int len = piv_len[c];
                    int64_t* dst = row.data() + c;
                    for (int k = 0; k < len; k++) dst[k] -= v * pv[k];
                    row[c] = 0;
                }
            }
            int fnz = ncols;
            for (int c = mc; c < ncols; c++) if (row[c] != 0) { fnz = c; break; }
            min_c[b] = fnz;
        }
        for (int b = 0; b < bsz; b++) {
            auto& row = buf[b];
            int c = min_c[b];
            while (c < ncols) {
                int64_t v = row[c] % P;
                if (v < 0) v += P;
                row[c] = v;
                if (v == 0) { c++; continue; }
                if (has_piv[c]) {
                    const uint16_t* pv = piv[c].data();
                    int len = piv_len[c];
                    int64_t* dst = row.data() + c;
                    for (int k = 0; k < len; k++) dst[k] -= v * pv[k];
                    row[c] = 0;
                    c++;
                } else {
                    int inv = modinv((int)v, P);
                    int len = ncols - c;
                    piv[c].resize(len);
                    for (int k = 0; k < len; k++) {
                        int64_t val = row[c + k] % P;
                        if (val < 0) val += P;
                        piv[c][k] = (uint16_t)((val * inv) % P);
                    }
                    piv_len[c] = len;
                    has_piv[c] = true;
                    if (c < ncols_var) rank_var++;
                    break;
                }
            }
        }
    }

    bool consistent = !has_piv[ncols_var];
    auto dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "Exact GF(" << P << ") elimination: rank = " << rank_var << " / " << ncols_var
         << " (corank = " << (ncols_var - rank_var) << ", consistent = " << (consistent ? "true" : "false")
         << ") in " << dt << "s\n";

    if (rank_var == ncols_var && consistent) {
        // Back-substitute to recover the unique solution v[0..ncols_var-1] satisfying M_{>=1} * v + b = 0!
        vector<int> sol(ncols_var, 0);
        for (int c = ncols_var - 1; c >= 0; c--) {
            const auto& pv = piv[c];
            // pv[0] == 1, pv[ncols_var - c] is the constant term b_c;
            // equation: sol[c] + sum_{k=1..ncols_var-1-c} pv[k]*sol[c+k] + pv[ncols_var-c] = 0 (mod P)
            int64_t s = pv[ncols_var - c];
            for (int k = 1; k < ncols_var - c; k++) {
                if (pv[k]) s += (int64_t)pv[k] * sol[c + k];
            }
            s %= P;
            sol[c] = (int)((P - s) % P);
        }
        cout << "Recovered X_0..X_14:";
        for (int i = ncols_var - 15; i < ncols_var; i++) cout << " " << sol[i];
        cout << "\n";
        return 0;
    }
    return 2;
}
