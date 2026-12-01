#!/usr/bin/env python3
"""
Independent zero-dependency verification script for the odd-order connected
refutation of Conjectures 9.2 and 10.2 of Buratti, Nakić, and Wassermann
(J. Combin. Des. 29 (2021), 141-162; arXiv:1907.03194v2).

Reproduces every claim from first principles:
  1. Constructs F_16 = F_2[a]/(a^4 + a + 1) and the Singer (15, 7, 3)
     trace-zero hyperplane difference set D_15 = {0, 1, 2, 4, 5, 8, 10}.
  2. Exhaustively enumerates all C(15, 7) = 6,435 subsets of Z_15 to find
     every (15, 7, 3) difference set (exactly 30: 15 translates of D_15
     and 15 translates of -D_15).
  3. Verifies Complement Duality and exhaustively checks all 7! = 5,040
     bijections onto D_15 for C_3 u C_4, comp(C_3 u C_4), C_7, and comp(C_7),
     confirming 0 graceful labelings of connected 4-regular comp(C_3 u C_4)
     over ALL 30 (15, 7, 3) difference sets in Z_15.
  4. Exhaustively checks the odd-prime Paley (19, 9, 4) difference set D_19
     (mod symmetry f(0) = 1, 8! = 40,320 permutations) for C_3 u C_6, C_4 u C_5,
     and 3C_3, confirming connected 6-regular comp(C_3 u C_6) and comp(C_4 u C_5)
     are NOT D_19-graceful while comp(3C_3) IS D_19-graceful.
  5. Checks Mella-Pasotti (2021) parity contrast: v = 15 and v = 19 are odd,
     outside the v = 2 (mod 4) Eulerian parity obstruction.
"""
import itertools
import sys


def mul_alpha_16(x: int) -> int:
    shifted = (x << 1) & 0xF
    return shifted ^ 0x3 if (x & 0x8) else shifted


def mul_16(x: int, y: int) -> int:
    res = 0
    cur = x
    for bit in range(4):
        if (y >> bit) & 1:
            res ^= cur
        cur = mul_alpha_16(cur)
    return res


def trace_16(x: int) -> int:
    x2 = mul_16(x, x)
    x4 = mul_16(x2, x2)
    x8 = mul_16(x4, x4)
    return x ^ x2 ^ x4 ^ x8


def is_diff_set(v: int, mu: int, D: tuple[int, ...]) -> bool:
    counts = [0] * v
    for a in D:
        for b in D:
            if a != b:
                counts[(a - b) % v] += 1
    return all(counts[d] == mu for d in range(1, v))


def complement_edges(k: int, edges: list[tuple[int, int]]) -> list[tuple[int, int]]:
    edge_set = {tuple(sorted(e)) for e in edges}
    return [(u, w) for u in range(k) for w in range(u + 1, k) if (u, w) not in edge_set]


def is_connected(k: int, edges: list[tuple[int, int]]) -> bool:
    adj = [set() for _ in range(k)]
    for u, w in edges:
        adj[u].add(w)
        adj[w].add(u)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == k


def degrees(k: int, edges: list[tuple[int, int]]) -> list[int]:
    deg = [0] * k
    for u, w in edges:
        deg[u] += 1
        deg[w] += 1
    return deg


def count_graceful_labelings(v: int, lam: int, D: list[int], edges: list[tuple[int, int]], fix_first: int | None = None) -> tuple[int, tuple[int, ...] | None]:
    total = 0
    witness = None
    for perm in itertools.permutations(D):
        if fix_first is not None and perm[0] != fix_first:
            continue
        counts = [0] * v
        ok = True
        for u, w in edges:
            d1 = (perm[u] - perm[w]) % v
            d2 = (perm[w] - perm[u]) % v
            counts[d1] += 1
            if counts[d1] > lam:
                ok = False
                break
            counts[d2] += 1
            if counts[d2] > lam:
                ok = False
                break
        if ok and all(counts[d] == lam for d in range(1, v)):
            total += 1
            if witness is None:
                witness = perm
    return total, witness


def main() -> int:
    # 1. Construct F_16 and Singer hyperplane D_15
    powers = [1]
    for _ in range(15):
        powers.append(mul_alpha_16(powers[-1]))
    assert powers[15] == 1 and all(powers[j] != 1 for j in range(1, 15)), "alpha not primitive"
    D15 = [j for j in range(15) if trace_16(powers[j]) == 0]
    assert D15 == [0, 1, 2, 4, 5, 8, 10], f"Unexpected D15: {D15}"
    assert is_diff_set(15, 3, tuple(D15)), "D15 is not a (15,7,3) difference set"
    print(f"[PASS] F_16 Singer trace-zero hyperplane D_15 = {D15} is a (15, 7, 3) difference set")

    # 2. Exhaustively enumerate ALL (15, 7, 3) difference sets in Z_15
    all_ds_15 = [D for D in itertools.combinations(range(15), 7) if is_diff_set(15, 3, D)]
    expected_30 = {tuple(sorted((x + t) % 15 for x in D15)) for t in range(15)} | {
        tuple(sorted((-x + t) % 15 for x in D15)) for t in range(15)
    }
    assert len(all_ds_15) == 30 and set(all_ds_15) == expected_30
    print(f"[PASS] Exhaustive check of all C(15,7)=6,435 subsets: exactly {len(all_ds_15)} (15,7,3) difference sets (all translates of +-D_15)")

    # 3. Counterexample comp(C_3 u C_4) and complete q=2, v=4 classification
    C3_C4 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 3)]
    comp_C3_C4 = complement_edges(7, C3_C4)
    assert is_connected(7, comp_C3_C4) and degrees(7, comp_C3_C4) == [4] * 7
    n_c3c4, _ = count_graceful_labelings(15, 1, D15, C3_C4)
    n_comp_c3c4, _ = count_graceful_labelings(15, 2, D15, comp_C3_C4)
    assert n_c3c4 == 0 and n_comp_c3c4 == 0
    # Directly double-check all 30 difference sets (without even invoking translation/negation invariance!)
    for D in all_ds_15:
        n_d, _ = count_graceful_labelings(15, 2, list(D), comp_C3_C4)
        assert n_d == 0
    print("[PASS] Connected 4-regular comp(C_3 u C_4): 0/5,040 graceful labelings across ALL 30 (15,7,3) difference sets in Z_15")

    C7 = [(i, (i + 1) % 7) for i in range(7)]
    comp_C7 = complement_edges(7, C7)
    n_c7, w_c7 = count_graceful_labelings(15, 1, D15, C7)
    n_comp_c7, w_comp_c7 = count_graceful_labelings(15, 2, D15, comp_C7)
    assert n_c7 == 112 and n_comp_c7 == 112 and w_c7 == w_comp_c7
    print(f"[PASS] C_7 and comp(C_7) each have {n_c7} graceful D_15-labelings (witness {w_c7})")

    # 4. Odd-prime Paley (19, 9, 4) connected 6-regular counterexamples
    D19 = sorted({(x * x) % 19 for x in range(1, 19)})
    assert D19 == [1, 4, 5, 6, 7, 9, 11, 16, 17] and is_diff_set(19, 4, tuple(D19))
    C3_C6 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 3)]
    C4_C5 = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 8), (8, 4)]
    three_C3 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (6, 7), (7, 8), (8, 6)]
    for name, edges in [("C_3 u C_6", C3_C6), ("C_4 u C_5", C4_C5)]:
        comp = complement_edges(9, edges)
        assert is_connected(9, comp) and degrees(9, comp) == [6] * 9
        cnt, _ = count_graceful_labelings(19, 1, D19, edges, fix_first=1)
        assert cnt == 0, f"Unexpected labeling for {name}"
        print(f"[PASS] Paley (19,9,4): connected 6-regular comp({name}) has 0 graceful D_19-labelings (all 9*8!=362,880 via Q_19 symmetry)")
    cnt_3c3, w_3c3 = count_graceful_labelings(19, 1, D19, three_C3, fix_first=1)
    assert cnt_3c3 > 0
    print(f"[PASS] Paley (19,9,4): 3C_3 and comp(3C_3) ARE D_19-graceful ({9 * cnt_3c3} total labelings; witness {w_3c3})")

    # 5. Parity contrast with Mella-Pasotti (2021)
    assert 15 % 4 == 3 and 19 % 4 == 3
    print("[PASS] Both v = 15 (Singer q=2, v=4) and v = 19 (Paley prime) are odd (v = 3 mod 4), strictly outside Mella-Pasotti's v = 2 (mod 4) parity obstruction")
    return 0


if __name__ == "__main__":
    sys.exit(main())
