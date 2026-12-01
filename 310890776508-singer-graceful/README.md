# Odd-Order Connected Counterexamples to Buratti–Nakić–Wassermann Conjectures 9.2 and 10.2

Machine-verified (stock **Lean 4.36.0**, zero external dependencies, zero `sorry`, zero `native_decide`, independently verified by `leanchecker` and a standalone Python script) refutation of **Conjectures 9.2 and 10.2** of:

> Marco Buratti, Anamari Nakić, and Alfred Wassermann, *Graph decompositions in projective geometries*, Journal of Combinatorial Designs **29** (2021), 141–162 ([arXiv:1907.03194v2](https://arxiv.org/abs/1907.03194v2)).

Tracked on [openproblems.space (`pid=310890776508`)](https://openproblems.space/work/case/310890776508).

## Main Results (Proved in Stock Lean 4.36.0)

1. **General Complement Duality Theorem (`SingerGraceful.complement_duality_iff`):**
   For any $(v, k, \mu)$ difference set $D \subseteq \mathbb{Z}_v$, any simple $k$-vertex graph $\Gamma$, and any $0 \le \lambda \le \mu$, a bijection $f : V(\Gamma) \to D$ is a graceful $(D, \lambda)$-labeling of $\Gamma$ if and only if $f$ is a graceful $(D, \mu - \lambda)$-labeling of the complement graph $\overline{\Gamma}$. Moreover, if $\Gamma$ is disconnected then $\overline{\Gamma}$ is connected of diameter at most $2$ (`SingerGraceful.SGraph.compl_connected_of_disconnected`).

2. **Smallest Odd-Order Connected Counterexample to Both Conjecture 9.2 and Conjecture 10.2 (`SingerGraceful.comp_C3_u_C4_not_graceful_for_all_diff_sets_15`):**
   At the smallest non-trivial Singer parameters $(q, v, i) = (2, 4, 2)$—giving $([4]_2, [3]_2, [2]_2) = (15, 7, 3)$, degree $qi = 4$, and multiplicity $\lambda_2 = 2$:
   - In $\mathbb{F}_{16} = \mathbb{F}_2[\alpha]/(\alpha^4 + \alpha + 1)$, the trace-zero hyperplane is $D_{15} = \{0, 1, 2, 4, 5, 8, 10\} \subset \mathbb{Z}_{15}$ (`D15_eq_singer_trace_zero`, `D15_is_diff_set`).
   - Exhaustively over all $\binom{15}{7} = 6{,}435$ subsets of $\mathbb{Z}_{15}$, **every** $(15, 7, 3)$ difference set in $\mathbb{Z}_{15}$ is a translate of $D_{15}$ or $-D_{15}$ (`30` total, all Singer).
   - The graph $\Gamma = \overline{C_3 \sqcup C_4}$ is a **connected, 4-regular, 7-vertex graph** (14 edges) (`comp_C3_u_C4_is_regular_4`, `comp_C3_u_C4_is_connected`).
   - $\Gamma = \overline{C_3 \sqcup C_4}$ admits **zero** $(D, 2)$-graceful labelings for **every** $(15, 7, 3)$ difference set $D \subset \mathbb{Z}_{15}$ (`comp_C3_u_C4_not_graceful_for_all_diff_sets_15`), proved via Complement Duality from the non-existence of any $(D_{15}, 1)$-graceful labeling of $C_3 \sqcup C_4$.

3. **Complete Classification at $(q, v) = (2, 4)$:**
   In contrast to $C_3 \sqcup C_4$ and $\overline{C_3 \sqcup C_4}$, the 7-cycle $C_7$ ($i=1$) and its connected 4-regular complement $\overline{C_7}$ ($i=2$) **are** $D_{15}$-graceful (`C7_is_D15_graceful`, `comp_C7_is_D15_graceful`, explicit witness `[0, 1, 8, 4, 10, 5, 2]`, `112` labelings each).

4. **Odd-Prime Paley $(19, 9, 4)$ Connected 6-Regular Counterexamples to Conjecture 9.2 (`comp_C3_u_C6_not_D19_graceful`, `comp_C4_u_C5_not_D19_graceful`):**
   For the Paley $(19, 9, 4)$ difference set $D_{19} = \{1, 4, 5, 6, 7, 9, 11, 16, 17\} \subset \mathbb{Z}_{19}$ (prime order $v = 19$, $i = 3$, degree $6$, $\lambda_3 = 3$), both connected 6-regular 9-vertex graphs $\overline{C_3 \sqcup C_6}$ and $\overline{C_4 \sqcup C_5}$ admit **zero** $(D_{19}, 3)$-graceful labelings, whereas $3C_3$ and $\overline{3C_3}$ **are** $D_{19}$-graceful (`comp_three_C3_is_D19_graceful`, explicit witness `[1, 4, 5, 6, 11, 17, 7, 9, 16]`).

## Relationship to Prior Art (Mella & Pasotti, 2021)

Lorenzo Mella and Anita Pasotti, *A note on a conjecture on the existence of $(v, \Gamma, \lambda)$-difference graphs*, Examples and Counterexamples **1** (2021), 100002 ([doi:10.1016/j.exco.2020.100002](https://doi.org/10.1016/j.exco.2020.100002)), previously disproved Conjectures 9.2 and 10.2 in the even-order regime **$v \equiv 2 \pmod 4$** via an Eulerian edge-count parity obstruction (e.g., for Singer parameters $q \equiv 1 \pmod 4$, $v \equiv 2 \pmod 4$, $i \equiv 2 \pmod 4$, starting at $q = 5, v = 6, i = 2$).

Our results establish that **no parity restriction suffices to repair Conjectures 9.2 or 10.2**:
- For $q = 2$, $[v]_2 = 2^v - 1$ is always odd (`singer_q2_not_two_mod_four`), so Mella–Pasotti's $v \equiv 2 \pmod 4$ obstruction never applies.
- Both our Singer $(15, 7, 3)$ counterexample $\overline{C_3 \sqcup C_4}$ (order $v = 15 \equiv 3 \pmod 4$) and our Paley $(19, 9, 4)$ counterexamples $\overline{C_3 \sqcup C_6}, \overline{C_4 \sqcup C_5}$ (prime order $v = 19 \equiv 3 \pmod 4$) are odd-order connected counterexamples caused by structural graph-theoretic obstructions via Complement Duality rather than parity.

## Independent Verification

```bash
# 1. Build all Lean 4.36.0 proofs (pure kernel reduction; zero sorry, zero native_decide)
lake build

# 2. Independently re-check the compiled environment with Lean's external kernel checker
lake env leanchecker SingerGraceful

# 3. Run the zero-dependency Python verifier
python3 scripts/verify_all.py
```

## Module Structure

- `SingerGraceful/Basic.lean` — General simple graphs, Complement Duality Theorem, connectivity of complements of disconnected graphs, translation/negation invariance, oddness of $[v]_2$, and kernel-verified sound backtracking (`noGracefulBT_sound`).
- `SingerGraceful/D15Refutation.lean` — $\mathbb{F}_{16}$ trace-zero Singer set $D_{15}$, exhaustive classification of all 30 $(15, 7, 3)$ difference sets in $\mathbb{Z}_{15}$, refutation for $\overline{C_3 \sqcup C_4}$ across all 30 difference sets, and positive witnesses for $C_7, \overline{C_7}$.
- `SingerGraceful/Paley19Refutation.lean` — Paley $(19, 9, 4)$ difference set $D_{19}$, multiplicative subgroup symmetry (`paley19_wlog_first_one`), refutations for $\overline{C_3 \sqcup C_6}$ and $\overline{C_4 \sqcup C_5}$, and positive witnesses for $3C_3, \overline{3C_3}$.
- `SingerGraceful.lean` — Root module and `#print axioms` audit for every headline theorem.
- `scripts/verify_all.py` — Independent zero-dependency Python verification script.

## Relation to prior work (read this first)

- The paper itself (Buratti–Nakić–Wassermann, Example after Def. 9.1) states that C3 ∪ C4 is not D15-graceful, by exhaustive search. The counterexample here is that fact plus an elementary complement-duality lemma (proved in Lean), which gives a connected 4-regular counterexample.
- Mella & Pasotti (Examples and Counterexamples 1, 2021, doi:10.1016/j.exco.2020.100002) previously disproved the conjectures for v ≡ 2 (mod 4). I have not checked whether they or others already use complement duality.
- What is proved: the specific statements listed in `SingerGraceful.lean`. What is not claimed: that no repair of the conjectures exists.
