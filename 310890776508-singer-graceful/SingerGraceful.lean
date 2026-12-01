/-
  SingerGraceful.lean
  Root module collecting all machine-verified theorems refuting Conjectures 9.2
  and 10.2 of Buratti, Nakić, and Wassermann (J. Combin. Des. 29 (2021), 141-162;
  arXiv:1907.03194v2) at odd orders (immune to Mella & Pasotti's 2021 v ≡ 2 mod 4
  parity obstruction).
-/

import SingerGraceful.Basic
import SingerGraceful.D15Refutation
import SingerGraceful.Paley19Refutation

/-! ### Summary of Verified Main Theorems and Axiom Audit -/

#print axioms SingerGraceful.complement_duality_iff
#print axioms SingerGraceful.SGraph.compl_connected_of_disconnected
#print axioms SingerGraceful.singer_q2_not_two_mod_four
#print axioms SingerGraceful.D15_eq_singer_trace_zero
#print axioms SingerGraceful.comp_C3_u_C4_is_regular_4
#print axioms SingerGraceful.comp_C3_u_C4_is_connected
#print axioms SingerGraceful.comp_C3_u_C4_not_D15_graceful
#print axioms SingerGraceful.comp_C3_u_C4_not_graceful_for_all_diff_sets_15
#print axioms SingerGraceful.C7_is_D15_graceful
#print axioms SingerGraceful.comp_C7_is_D15_graceful
#print axioms SingerGraceful.comp_C3_u_C6_not_D19_graceful
#print axioms SingerGraceful.comp_C4_u_C5_not_D19_graceful
#print axioms SingerGraceful.comp_three_C3_is_D19_graceful
