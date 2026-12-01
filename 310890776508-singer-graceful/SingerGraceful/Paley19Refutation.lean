/-
  SingerGraceful/Paley19Refutation.lean
  Odd-prime Paley (19, 9, 4) connected 6-regular counterexamples to Conjecture 9.2
  of Buratti, Nakić, and Wassermann (J. Combin. Des. 2021, arXiv:1907.03194v2).

  Proves (zero sorry, zero native_decide, pure Lean 4.36.0 kernel):
    1. D19 = [1, 4, 5, 6, 7, 9, 11, 16, 17] (nonzero squares mod 19) is a (19, 9, 4)
       difference set in Z_19 (prime order 19, outside Mella-Pasotti v ≡ 2 mod 4).
    2. Multiplicative invariance: multiplying a labeling by any a ∈ D19 preserves
       D19 and (D19, lam)-gracefulness; hence WLOG f 0 = 1.
    3. Both connected 6-regular 9-vertex graphs compl(C_3 ⊔ C_6) and compl(C_4 ⊔ C_5)
       admit NO (D19, 3)-graceful labeling (refuting Conjecture 9.2 at i = 3).
    4. Contrast: 3C_3 is (D19, 1)-graceful and compl(3C_3) is (D19, 3)-graceful
       (explicit verified witnesses).
-/

import SingerGraceful.Basic

namespace SingerGraceful

/-- The Paley `(19, 9, 4)` difference set of nonzero quadratic residues modulo `19`. -/
def D19 : List Nat := [1, 4, 5, 6, 7, 9, 11, 16, 17]

theorem D19_is_squares :
    (List.range 19).filter (fun x => x != 0 && (List.range 19).any (fun y => (y * y) % 19 == x)) = D19 := by
  decide

theorem D19_is_diff_set : IsDiffSet 19 9 4 D19 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x hx
    have : D19.all (fun a => a < 19) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp this) x hx)
  · intro d hd1 hd19
    have hall : (List.range 18).all (fun i =>
        (D19.flatMap (fun a => D19.map (fun b => (a, b)))).countP
          (fun p => !(p.1 == p.2) && (zsub 19 p.1 p.2 == i + 1)) == 4) = true := by
      decide
    have hmem : d - 1 ∈ List.range 18 := List.mem_range.mpr (by omega)
    have hstep := beq_iff_eq.mp (List.all_eq_true.mp hall (d - 1) hmem)
    have heq : d - 1 + 1 = d := by omega
    rwa [heq] at hstep

/-- Multiplicative inverse inside `D19` modulo `19`. -/
def invD19 (x : Nat) : Nat :=
  match x with
  | 1 => 1
  | 4 => 5
  | 5 => 4
  | 6 => 16
  | 7 => 11
  | 9 => 17
  | 11 => 7
  | 16 => 6
  | 17 => 9
  | _ => 1

private theorem D19_mul_closed :
    D19.all (fun a => D19.all (fun x => D19.contains ((a * x) % 19))) = true := by
  decide

private theorem D19_inv_mem :
    D19.all (fun a => D19.contains (invD19 a) && ((invD19 a * a) % 19 == 1)) = true := by
  decide

private theorem zsub19_mul :
    D19.all (fun a =>
      (List.range 19).all (fun x =>
        (List.range 19).all (fun y =>
          zsub 19 ((a * x) % 19) ((a * y) % 19) == (a * zsub 19 x y) % 19))) = true := by
  decide

private theorem mul19_inj_check :
    D19.all (fun a =>
      (List.range 19).all (fun x =>
        (List.range 19).all (fun y =>
          !((a * x) % 19 == (a * y) % 19) || (x == y)))) = true := by
  decide

private theorem mul19_inv_left_check :
    D19.all (fun a =>
      (List.range 19).all (fun d =>
        ((a * ((invD19 a * d) % 19)) % 19 == d) &&
        (if d == 0 then true else (invD19 a * d) % 19 != 0))) = true := by
  decide

/-- Multiplication by any `a ∈ D19` preserves `(D19, lam)`-gracefulness! -/
theorem graceful_mul_D19 {k : Nat} {lam : Nat} {G : SGraph k} {f : Fin k → Nat}
    (hf : IsGracefulLabeling 19 lam D19 G f) (a : Nat) (ha : a ∈ D19) :
    IsGracefulLabeling 19 lam D19 G (fun u => (a * f u) % 19) := by
  rcases hf with ⟨⟨hin, hinj⟩, hdiff⟩
  have hDlt : ∀ x ∈ D19, x < 19 := D19_is_diff_set.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u
    have h1 := List.all_eq_true.mp D19_mul_closed a ha
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 (f u) (hin u))
  · intro u w heq
    have hfu : f u < 19 := hDlt (f u) (hin u)
    have hfw : f w < 19 := hDlt (f w) (hin w)
    have h1 := List.all_eq_true.mp mul19_inj_check a ha
    have h2 := List.all_eq_true.mp h1 (f u) (List.mem_range.mpr hfu)
    have h3 := List.all_eq_true.mp h2 (f w) (List.mem_range.mpr hfw)
    have heqb : ((a * f u) % 19 == (a * f w) % 19) = true := beq_iff_eq.mpr heq
    rw [heqb] at h3
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h3
    exact hinj u w h3
  · intro d hd1 hd19
    let d0 := (invD19 a * d) % 19
    have hd0_lt : d0 < 19 := Nat.mod_lt _ (by decide)
    have hinv_d := List.all_eq_true.mp (List.all_eq_true.mp mul19_inv_left_check a ha) d (List.mem_range.mpr hd19)
    have hmul_d : (a * d0) % 19 = d := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hinv_d).1
    have hd0_ne0 : d0 ≠ 0 := by
      have h2 := ((Bool.and_eq_true _ _).mp hinv_d).2
      have hdne0 : (d == 0) = false := beq_false_of_ne (by omega)
      rw [hdne0] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h2
      exact h2
    have hcnt : graphDiffCount 19 G (fun u => (a * f u) % 19) d = graphDiffCount 19 G f d0 := by
      unfold graphDiffCount
      apply List.countP_congr
      intro p _
      have hp1 : f p.1 < 19 := hDlt (f p.1) (hin p.1)
      have hp2 : f p.2 < 19 := hDlt (f p.2) (hin p.2)
      have hmul_sub : zsub 19 ((a * f p.1) % 19) ((a * f p.2) % 19) = (a * zsub 19 (f p.1) (f p.2)) % 19 := by
        have h1 := List.all_eq_true.mp zsub19_mul a ha
        have h2 := List.all_eq_true.mp h1 (f p.1) (List.mem_range.mpr hp1)
        exact beq_iff_eq.mp (List.all_eq_true.mp h2 (f p.2) (List.mem_range.mpr hp2))
      rw [hmul_sub]
      have heq_iff : ((a * zsub 19 (f p.1) (f p.2)) % 19 == d) = (zsub 19 (f p.1) (f p.2) == d0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro heq
          have hzlt : zsub 19 (f p.1) (f p.2) < 19 := Nat.mod_lt _ (by decide)
          have h1 := List.all_eq_true.mp mul19_inj_check a ha
          have h2 := List.all_eq_true.mp h1 (zsub 19 (f p.1) (f p.2)) (List.mem_range.mpr hzlt)
          have h3 := List.all_eq_true.mp h2 d0 (List.mem_range.mpr hd0_lt)
          have heq' : ((a * zsub 19 (f p.1) (f p.2)) % 19 == (a * d0) % 19) = true :=
            beq_iff_eq.mpr (heq.trans hmul_d.symm)
          rw [heq'] at h3
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h3
          exact h3
        · intro heq; rw [heq, hmul_d]
      rw [heq_iff]
    rw [hcnt]
    exact hdiff d0 (by omega) hd0_lt

/-- Symmetry reduction: if `G` is `(D19, lam)`-graceful, it has a `(D19, lam)`-graceful labeling with `f 0 = 1`. -/
theorem paley19_wlog_first_one {k : Nat} {lam : Nat} {G : SGraph k} (hk : 0 < k)
    (h : IsDGraceful 19 lam D19 G) :
    ∃ f : Fin k → Nat, f ⟨0, hk⟩ = 1 ∧ IsGracefulLabeling 19 lam D19 G f := by
  rcases h with ⟨f, hf⟩
  have hf0 : f ⟨0, hk⟩ ∈ D19 := hf.1.1 ⟨0, hk⟩
  have hinv := List.all_eq_true.mp D19_inv_mem (f ⟨0, hk⟩) hf0
  have ha_mem : invD19 (f ⟨0, hk⟩) ∈ D19 := List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hinv).1
  have hprod1 : (invD19 (f ⟨0, hk⟩) * f ⟨0, hk⟩) % 19 = 1 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hinv).2
  exact ⟨fun u => (invD19 (f ⟨0, hk⟩) * f u) % 19, hprod1, graceful_mul_D19 hf _ ha_mem⟩

/-! ### 2-Regular 9-Vertex Graphs and Their Connected 6-Regular Complements -/

/-- Fast direct adjacency check for `C_3 ⊔ C_6` on `Fin 9`: triangle `0-1-2-0` and 6-cycle `3-4-5-6-7-8-3`. -/
def adjC3C6 (a b : Nat) : Bool :=
  match a, b with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5
  | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 3 | 3, 8 => true
  | _, _ => false

def C3_u_C6 : SGraph 9 where
  adj u w := adjC3C6 u.val w.val
  loopless u := by
    have hall : (List.finRange 9).all (fun v => !(adjC3C6 v.val v.val)) = true := by decide
    simpa using List.all_eq_true.mp hall u (List.mem_finRange u)
  symm u w := by
    have hall : (allPairs 9).all (fun p => adjC3C6 p.1.val p.2.val == adjC3C6 p.2.val p.1.val) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall (u, w) (mem_allPairs (u, w)))

/-- Fast direct adjacency check for `C_4 ⊔ C_5` on `Fin 9`: 4-cycle `0-1-2-3-0` and 5-cycle `4-5-6-7-8-4`. -/
def adjC4C5 (a b : Nat) : Bool :=
  match a, b with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 0 | 0, 3
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 4 | 4, 8 => true
  | _, _ => false

def C4_u_C5 : SGraph 9 where
  adj u w := adjC4C5 u.val w.val
  loopless u := by
    have hall : (List.finRange 9).all (fun v => !(adjC4C5 v.val v.val)) = true := by decide
    simpa using List.all_eq_true.mp hall u (List.mem_finRange u)
  symm u w := by
    have hall : (allPairs 9).all (fun p => adjC4C5 p.1.val p.2.val == adjC4C5 p.2.val p.1.val) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall (u, w) (mem_allPairs (u, w)))

/-- Fast direct adjacency check for `3C_3` on `Fin 9`: triangles `0-1-2`, `3-4-5`, `6-7-8`. -/
def adjThreeC3 (a b : Nat) : Bool :=
  match a, b with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 3 | 3, 5
  | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 6 | 6, 8 => true
  | _, _ => false

def three_C3 : SGraph 9 where
  adj u w := adjThreeC3 u.val w.val
  loopless u := by
    have hall : (List.finRange 9).all (fun v => !(adjThreeC3 v.val v.val)) = true := by decide
    simpa using List.all_eq_true.mp hall u (List.mem_finRange u)
  symm u w := by
    have hall : (allPairs 9).all (fun p => adjThreeC3 p.1.val p.2.val == adjThreeC3 p.2.val p.1.val) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall (u, w) (mem_allPairs (u, w)))

def comp_C3_u_C6 : SGraph 9 := C3_u_C6.compl
def comp_C4_u_C5 : SGraph 9 := C4_u_C5.compl
def comp_three_C3 : SGraph 9 := three_C3.compl

theorem comp_C3_u_C6_is_regular_6 : comp_C3_u_C6.IsRegular 6 := by
  intro u
  have hall : (List.finRange 9).all (fun v => comp_C3_u_C6.deg v == 6) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall u (List.mem_finRange u))

theorem comp_C4_u_C5_is_regular_6 : comp_C4_u_C5.IsRegular 6 := by
  intro u
  have hall : (List.finRange 9).all (fun v => comp_C4_u_C5.deg v == 6) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall u (List.mem_finRange u))

theorem comp_C3_u_C6_is_connected : comp_C3_u_C6.IsConnected := by
  apply SGraph.compl_connected_of_disconnected (fun u : Fin 9 => decide (u.val ≥ 3))
  · exact ⟨⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨3, by decide⟩, by decide⟩
  · intro u w hne
    have hall : (allPairs 9).all (fun p =>
      (decide (p.1.val ≥ 3) == decide (p.2.val ≥ 3)) || !(C3_u_C6.adj p.1 p.2)) = true := by decide
    have h := List.all_eq_true.mp hall (u, w) (mem_allPairs (u, w))
    have hneq : (decide (u.val ≥ 3) == decide (w.val ≥ 3)) = false := beq_false_of_ne hne
    rw [hneq] at h
    simpa using h

theorem comp_C4_u_C5_is_connected : comp_C4_u_C5.IsConnected := by
  apply SGraph.compl_connected_of_disconnected (fun u : Fin 9 => decide (u.val ≥ 4))
  · exact ⟨⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨4, by decide⟩, by decide⟩
  · intro u w hne
    have hall : (allPairs 9).all (fun p =>
      (decide (p.1.val ≥ 4) == decide (p.2.val ≥ 4)) || !(C4_u_C5.adj p.1 p.2)) = true := by decide
    have h := List.all_eq_true.mp hall (u, w) (mem_allPairs (u, w))
    have hneq : (decide (u.val ≥ 4) == decide (w.val ≥ 4)) = false := beq_false_of_ne hne
    rw [hneq] at h
    simpa using h

/-! ### Kernel-Verified Paley (19, 9, 4) Refutations -/

set_option maxHeartbeats 2000000 in
theorem noGracefulBT_C3_u_C6_D19 : noGracefulBT 19 1 C3_u_C6 D19 [1] = true := by
  decide

set_option maxHeartbeats 2000000 in
theorem noGracefulBT_C4_u_C5_D19 : noGracefulBT 19 1 C4_u_C5 D19 [1] = true := by
  decide

/-- **PALEY (19, 9, 4) COUNTEREXAMPLE 1 (Conjecture 9.2 at prime `v = 19, i = 3`):**
    Connected 6-regular 9-vertex graph `compl(C_3 ⊔ C_6)` is NOT `(D19, 3)`-graceful. -/
theorem comp_C3_u_C6_not_D19_graceful : ¬ IsDGraceful 19 3 D19 comp_C3_u_C6 := by
  intro h
  have h1 : IsDGraceful 19 1 D19 C3_u_C6 :=
    (complement_isDGraceful_iff D19_is_diff_set (lam := 1) (by decide)).mpr h
  rcases paley19_wlog_first_one (by decide) h1 with ⟨f, hf0, hf⟩
  exact noGracefulBT_sound (by decide) (by decide) (by decide) (by decide) D19_is_diff_set.2.2.1
    noGracefulBT_C3_u_C6_D19 f (by rw [List.mem_singleton]; exact hf0) hf

/-- **PALEY (19, 9, 4) COUNTEREXAMPLE 2 (Conjecture 9.2 at prime `v = 19, i = 3`):**
    Connected 6-regular 9-vertex graph `compl(C_4 ⊔ C_5)` is NOT `(D19, 3)`-graceful. -/
theorem comp_C4_u_C5_not_D19_graceful : ¬ IsDGraceful 19 3 D19 comp_C4_u_C5 := by
  intro h
  have h1 : IsDGraceful 19 1 D19 C4_u_C5 :=
    (complement_isDGraceful_iff D19_is_diff_set (lam := 1) (by decide)).mpr h
  rcases paley19_wlog_first_one (by decide) h1 with ⟨f, hf0, hf⟩
  exact noGracefulBT_sound (by decide) (by decide) (by decide) (by decide) D19_is_diff_set.2.2.1
    noGracefulBT_C4_u_C5_D19 f (by rw [List.mem_singleton]; exact hf0) hf

/-! ### Positive Contrast: `3C_3` and `compl(3C_3)` ARE `D19`-Graceful -/

def three_C3_witness (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 11
  | 5 => 17
  | 6 => 7
  | 7 => 9
  | _ => 16

theorem three_C3_witness_graceful : IsGracefulLabeling 19 1 D19 three_C3 three_C3_witness := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u
    have hall : (List.finRange 9).all (fun v => D19.contains (three_C3_witness v)) = true := by decide
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hall u (List.mem_finRange u))
  · intro u w heq
    have hall : (allPairs 9).all (fun p =>
      !(three_C3_witness p.1 == three_C3_witness p.2) || (p.1 == p.2)) = true := by decide
    have h := List.all_eq_true.mp hall (u, w) (mem_allPairs (u, w))
    have heqb : (three_C3_witness u == three_C3_witness w) = true := beq_iff_eq.mpr heq
    rw [heqb] at h
    simpa using h
  · intro d hd1 hd19
    have hall : (List.range 18).all (fun i => graphDiffCount 19 three_C3 three_C3_witness (i + 1) == 1) = true := by
      decide
    have hmem : d - 1 ∈ List.range 18 := List.mem_range.mpr (by omega)
    have hstep := beq_iff_eq.mp (List.all_eq_true.mp hall (d - 1) hmem)
    have heq : d - 1 + 1 = d := by omega
    rwa [heq] at hstep

theorem three_C3_is_D19_graceful : IsDGraceful 19 1 D19 three_C3 :=
  ⟨three_C3_witness, three_C3_witness_graceful⟩

theorem comp_three_C3_is_D19_graceful : IsDGraceful 19 3 D19 comp_three_C3 :=
  (complement_isDGraceful_iff D19_is_diff_set (lam := 1) (by decide)).mp three_C3_is_D19_graceful

end SingerGraceful
