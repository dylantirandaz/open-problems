/-
  SingerGraceful/D15Refutation.lean
  Complete machine-verified refutation of Conjectures 9.2 and 10.2 of
  Buratti, Nakić, and Wassermann (J. Combin. Des. 2021, arXiv:1907.03194v2)
  at Singer parameters (q = 2, v = 4, i = 2) -> (15, 7, 3) difference sets in Z_15.

  Proves (zero sorry, zero native_decide, pure Lean 4.36.0 kernel):
    1. Exact F_16 = F_2[a]/(a^4 + a + 1) construction and trace-zero Singer hyperplane
       D15 = [0, 1, 2, 4, 5, 8, 10].
    2. Connected 4-regular 7-vertex graph comp_C3_u_C4 = compl(C_3 ⊔ C_4) has
       ZERO (D15, 2)-graceful labelings (refuting Conjecture 10.2 at q=2, v=4, i=2).
    3. Complete classification of ALL (15, 7, 3) difference sets in Z_15:
       every one has the same elements as a translate of D15 or -D15 (30 total, all Singer).
    4. Therefore comp_C3_u_C4 admits NO (D, 2)-graceful labeling for ANY (15, 7, 3)
       difference set D in Z_15 (refuting Conjecture 9.2 and Conjecture 10.2 unconditionally).
    5. Complete classification for q = 2, v = 4: explicit verified (D15, 1)-graceful
       witness for C_7 and (D15, 2)-graceful witness for compl(C_7).
-/

import SingerGraceful.Basic

namespace SingerGraceful

/-! ### Finite Field F_16 = F_2[alpha]/(alpha^4 + alpha + 1) and Singer Difference Set D_15 -/

/-- Multiplication by primitive root `alpha` in F_16 = F_2[alpha]/(alpha^4 + alpha + 1). -/
def mulAlpha16 (x : Nat) : Nat :=
  let shifted := (x * 2) % 16
  if x / 8 == 1 then shifted ^^^ 3 else shifted

/-- Multiplication in F_16 = F_2[alpha]/(alpha^4 + alpha + 1). -/
def mul16 (x y : Nat) : Nat :=
  let b0 := if y % 2 == 1 then x else 0
  let x1 := mulAlpha16 x
  let b1 := if (y / 2) % 2 == 1 then x1 else 0
  let x2 := mulAlpha16 x1
  let b2 := if (y / 4) % 2 == 1 then x2 else 0
  let x3 := mulAlpha16 x2
  let b3 := if (y / 8) % 2 == 1 then x3 else 0
  b0 ^^^ b1 ^^^ b2 ^^^ b3

/-- Exponentiation `alpha^n` in F_16. -/
def powAlpha16 : Nat → Nat
  | 0 => 1
  | n + 1 => mulAlpha16 (powAlpha16 n)

/-- Absolute trace `Tr_{F_16/F_2}(x) = x + x^2 + x^4 + x^8` in F_16. -/
def trace16 (x : Nat) : Nat :=
  let x2 := mul16 x x
  let x4 := mul16 x2 x2
  let x8 := mul16 x4 x4
  x ^^^ x2 ^^^ x4 ^^^ x8

/-- The canonical Singer `(15, 7, 3)` difference set in `Z_15`:
    `{j ∈ {0..14} : Tr_{F_16/F_2}(alpha^j) = 0}`. -/
def D15 : List Nat := [0, 1, 2, 4, 5, 8, 10]

theorem alpha16_primitive_order_15 :
    powAlpha16 15 = 1 ∧ (List.range 14).all (fun j => powAlpha16 (j + 1) != 1) = true := by
  decide

theorem D15_eq_singer_trace_zero :
    (List.range 15).filter (fun j => trace16 (powAlpha16 j) == 0) = D15 := by
  decide

theorem D15_is_diff_set : IsDiffSet 15 7 3 D15 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x hx
    have : D15.all (fun a => a < 15) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp this) x hx)
  · intro d hd1 hd15
    have hall : (List.range 14).all (fun i =>
        (D15.flatMap (fun a => D15.map (fun b => (a, b)))).countP
          (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == i + 1)) == 3) = true := by
      decide
    have hmem : d - 1 ∈ List.range 14 := List.mem_range.mpr (by omega)
    have hstep := beq_iff_eq.mp (List.all_eq_true.mp hall (d - 1) hmem)
    have heq : d - 1 + 1 = d := by omega
    rwa [heq] at hstep

/-! ### Graphs of Order 7: `C_3 ⊔ C_4`, its Connected 4-Regular Complement, `C_7`, and `compl(C_7)` -/

/-- `C_3 ⊔ C_4` on `Fin 7`: triangle `0-1-2-0` and 4-cycle `3-4-5-6-3`. -/
def C3_u_C4 : SGraph 7 where
  adj u w :=
    let a := u.val; let b := w.val
    (a == 0 && b == 1) || (a == 1 && b == 0) ||
    (a == 1 && b == 2) || (a == 2 && b == 1) ||
    (a == 2 && b == 0) || (a == 0 && b == 2) ||
    (a == 3 && b == 4) || (a == 4 && b == 3) ||
    (a == 4 && b == 5) || (a == 5 && b == 4) ||
    (a == 5 && b == 6) || (a == 6 && b == 5) ||
    (a == 6 && b == 3) || (a == 3 && b == 6)
  loopless u := by
    rcases u with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  symm u w := by
    rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
    match u, hu, w, hw with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
    | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ => rfl

/-- The connected 4-regular 7-vertex counterexample graph `Γ = compl(C_3 ⊔ C_4)`. -/
def comp_C3_u_C4 : SGraph 7 := C3_u_C4.compl

theorem comp_C3_u_C4_is_regular_4 : comp_C3_u_C4.IsRegular 4 := by
  intro u
  rcases u with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem comp_C3_u_C4_is_connected : comp_C3_u_C4.IsConnected := by
  apply SGraph.compl_connected_of_disconnected (fun u : Fin 7 => decide (u.val ≥ 3))
  · exact ⟨⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨3, by decide⟩, by decide⟩
  · intro u w hne
    rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
    match u, hu, w, hw with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
    | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ =>
      first | rfl | (exfalso; exact hne rfl)

/-- The 7-cycle `C_7` on `Fin 7`. -/
def C7 : SGraph 7 where
  adj u w := ((u.val + 1) % 7 == w.val) || ((w.val + 1) % 7 == u.val)
  loopless u := by
    have hlt := u.isLt
    have hne : (u.val + 1) % 7 ≠ u.val := by omega
    simp [hne]
  symm u w := Bool.or_comm _ _

/-- Complement of `C_7` (connected 4-regular 7-vertex graph). -/
def comp_C7 : SGraph 7 := C7.compl

theorem comp_C7_is_regular_4 : comp_C7.IsRegular 4 := by
  intro u
  have hall : (List.finRange 7).all (fun v => comp_C7.deg v == 4) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall u (List.mem_finRange u))

/-! ### Kernel-Verified Non-Existence of Graceful `D15`-Labeling for `C_3 ⊔ C_4` and `compl(C_3 ⊔ C_4)` -/

theorem noGracefulBT_C3_u_C4_D15 : noGracefulBT 15 1 C3_u_C4 D15 D15 = true := by
  decide

theorem C3_u_C4_not_D15_graceful : ¬ IsDGraceful 15 1 D15 C3_u_C4 := by
  rintro ⟨f, hf⟩
  have hDlt : ∀ x ∈ D15, x < 15 := D15_is_diff_set.2.2.1
  exact noGracefulBT_sound (by decide) (by decide) (by decide) (by decide) hDlt
    noGracefulBT_C3_u_C4_D15 f (hf.1.1 ⟨0, by decide⟩) hf

/-- **MAIN SINGER REFUTATION (Conjecture 10.2 at `q = 2, v = 4, i = 2`):**
    The connected 4-regular 7-vertex graph `compl(C_3 ⊔ C_4)` admits NO `(D15, 2)`-graceful labeling. -/
theorem comp_C3_u_C4_not_D15_graceful : ¬ IsDGraceful 15 2 D15 comp_C3_u_C4 := by
  intro h
  have h1 : IsDGraceful 15 1 D15 C3_u_C4 :=
    (complement_isDGraceful_iff D15_is_diff_set (lam := 1) (by decide)).mpr h
  exact C3_u_C4_not_D15_graceful h1

/-! ### Complete Classification of ALL (15, 7, 3) Difference Sets in Z_15 -/

/-- Exact pairwise difference count of a list `L` for difference `d` in `Z_15`. -/
def listDiffCount15 (L : List Nat) (d : Nat) : Nat :=
  (L.flatMap (fun a => L.map (fun b => (a, b)))).countP
    (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d))

/-- Check if `D` has the same elements as `D15 + t` or `-D15 + t` for some `t ∈ {0..14}`. -/
def isSingerOrNegTranslate15 (D : List Nat) : Bool :=
  (List.range 15).any (fun t =>
    let Dt := D15.map (fun x => zadd 15 x t)
    let Nt := D15.map (fun x => zadd 15 (zneg 15 x) t)
    (D.all (fun x => Dt.contains x) && Dt.all (fun x => D.contains x)) ||
    (D.all (fun x => Nt.contains x) && Nt.all (fun x => D.contains x)))

/-- Update difference counts in `Z_15` when adding element `x` to `chosen`, pruning if any count > 3. -/
def addDiffs15 (x : Nat) : List Nat → List Nat → Option (List Nat)
  | [], cur => some cur
  | a :: rest, cur =>
    let d1 := zsub 15 x a
    let d2 := zsub 15 a x
    let c1 := (cur[d1]?.getD 0) + 1
    if c1 > 3 then none
    else
      let cur1 := cur.set d1 c1
      let c2 := (cur1[d2]?.getD 0) + 1
      if c2 > 3 then none
      else addDiffs15 x rest (cur1.set d2 c2)

/-- Fuel-indexed pruned generator over all strictly increasing 6-element subsets of `{1..14}`
    verifying that every `(15, 7, 3)` difference set containing `0` satisfies `isSingerOrNegTranslate15`. -/
def checkDiffSetsGo15 : Nat → Nat → Nat → List Nat → List Nat → Bool
  | _, 0, _, chosen, counts =>
    if (List.range 14).all (fun i => (counts[i + 1]?.getD 0) == 3) then
      isSingerOrNegTranslate15 chosen
    else true
  | 0, _ + 1, _, _, _ => true
  | fuel + 1, need' + 1, next, chosen, counts =>
    if fuel + 1 < need' + 1 then true
    else
      let okInclude :=
        match addDiffs15 next chosen counts with
        | none => true
        | some counts' => checkDiffSetsGo15 fuel need' (next + 1) (next :: chosen) counts'
      let okSkip := checkDiffSetsGo15 fuel (need' + 1) (next + 1) chosen counts
      okInclude && okSkip

set_option maxHeartbeats 800000 in
theorem checkDiffSetsGo15_true :
    checkDiffSetsGo15 14 6 1 [0] (List.replicate 15 0) = true := by
  decide

/-! Soundness of `checkDiffSetsGo15`: every `(15, 7, 3)` difference set in `Z_15`
    is equivalent (same element set) to a translate of `D15` or `-D15`. -/

private theorem getD_set_eq_15 (l : List Nat) (i j x : Nat) (hi : i < l.length) :
    (l.set i x)[j]?.getD 0 = if i == j then x else l[j]?.getD 0 := by
  by_cases hij : i = j
  · subst hij
    have hi' : i < (l.set i x).length := by simp [hi]
    simp [List.getElem?_eq_getElem hi', List.getElem_set_self]
  · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j < l.length
    · have hj' : j < (l.set i x).length := by simp [hj]
      rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
      simp [List.getElem_set_ne hij]
    · have hj' : ¬ j < (l.set i x).length := by simp [hj]
      rw [List.getElem?_eq_none (Nat.not_lt.mp hj'), List.getElem?_eq_none (Nat.not_lt.mp hj)]

private theorem addDiffs15_spec (x : Nat) (L : List Nat) (counts : List Nat)
    (hlen : counts.length = 15)
    (hbound : ∀ d : Nat, d < 15 →
      counts[d]?.getD 0 + L.countP (fun a => zsub 15 x a == d) + L.countP (fun a => zsub 15 a x == d) ≤ 3) :
    ∃ counts',
      addDiffs15 x L counts = some counts' ∧
      counts'.length = 15 ∧
      (∀ d : Nat, d < 15 →
        counts'[d]?.getD 0 =
          counts[d]?.getD 0 + L.countP (fun a => zsub 15 x a == d) + L.countP (fun a => zsub 15 a x == d)) := by
  induction L generalizing counts with
  | nil =>
    exact ⟨counts, rfl, hlen, fun d _ => by simp⟩
  | cons a rest ih =>
    simp only [addDiffs15]
    let d1 := zsub 15 x a
    let d2 := zsub 15 a x
    have hd1 : d1 < 15 := Nat.mod_lt _ (by decide)
    have hd2 : d2 < 15 := Nat.mod_lt _ (by decide)
    have hc1_le : counts[d1]?.getD 0 + 1 ≤ 3 := by
      have hb := hbound d1 hd1
      simp only [List.countP_cons, d1, beq_self_eq_true, ↓reduceIte] at hb
      dsimp only [d1]; omega
    have hc1_ng : ¬ (counts[d1]?.getD 0 + 1 > 3) := by omega
    rw [ite_eq_right hc1_ng]
    let cur1 := counts.set d1 (counts[d1]?.getD 0 + 1)
    have hlen1 : cur1.length = 15 := by simp [cur1, hlen]
    have hc2_le : cur1[d2]?.getD 0 + 1 ≤ 3 := by
      have hb := hbound d2 hd2
      simp only [List.countP_cons] at hb
      simp only [cur1]
      rw [getD_set_eq_15 counts d1 d2 (counts[d1]?.getD 0 + 1) (by omega)]
      by_cases h12 : d1 = d2
      · have hb' : counts[d2]?.getD 0 + (rest.countP (fun b => zsub 15 x b == d2) + 1) +
            (rest.countP (fun b => zsub 15 b x == d2) + 1) ≤ 3 := by
          simpa [d1, d2, h12] using hb
        simp only [h12, beq_self_eq_true, ↓reduceIte]
        omega
      · have hb' : counts[d2]?.getD 0 + rest.countP (fun b => zsub 15 x b == d2) +
            (rest.countP (fun b => zsub 15 b x == d2) + 1) ≤ 3 := by
          simpa [d1, d2, h12] using hb
        simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte]
        omega
    have hc2_ng : ¬ (cur1[d2]?.getD 0 + 1 > 3) := by omega
    rw [ite_eq_right hc2_ng]
    let cur2 := cur1.set d2 (cur1[d2]?.getD 0 + 1)
    have hlen2 : cur2.length = 15 := by simp [cur2, hlen1]
    have hcur2 : ∀ d : Nat, d < 15 →
        cur2[d]?.getD 0 = counts[d]?.getD 0 + (if d1 == d then 1 else 0) + (if d2 == d then 1 else 0) := by
      intro d hdv
      simp only [cur2]
      rw [getD_set_eq_15 cur1 d2 d (cur1[d2]?.getD 0 + 1) (by omega)]
      simp only [cur1]
      rw [getD_set_eq_15 counts d1 d (counts[d1]?.getD 0 + 1) (by omega)]
      rw [getD_set_eq_15 counts d1 d2 (counts[d1]?.getD 0 + 1) (by omega)]
      by_cases h1 : d1 = d <;> by_cases h2 : d2 = d <;> simp [h1, h2]
    have hbound' : ∀ d : Nat, d < 15 →
        cur2[d]?.getD 0 + rest.countP (fun b => zsub 15 x b == d) + rest.countP (fun b => zsub 15 b x == d) ≤ 3 := by
      intro d hdv
      rw [hcur2 d hdv]
      have hb := hbound d hdv
      simp only [List.countP_cons] at hb
      dsimp only [d1, d2]
      by_cases h1 : zsub 15 x a = d <;> by_cases h2 : zsub 15 a x = d <;> simp_all <;> omega
    rcases ih cur2 hlen2 hbound' with ⟨counts', hgo, hlen', hval'⟩
    refine ⟨counts', hgo, hlen', fun d hdv => ?_⟩
    rw [hval' d hdv, hcur2 d hdv]
    simp only [List.countP_cons]
    dsimp only [d1, d2]
    by_cases h1 : zsub 15 x a = d <;> by_cases h2 : zsub 15 a x = d <;> simp_all <;> omega

private theorem flatMap_cons_countP (x : Nat) (A B : List Nat) (hxA : x ∉ A) (d : Nat) :
    (A.flatMap (fun a => (a, x) :: B.map (fun b => (a, b)))).countP
      (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d)) =
    (A.flatMap (fun a => B.map (fun b => (a, b)))).countP
      (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d)) +
    A.countP (fun a => zsub 15 a x == d) := by
  induction A with
  | nil => simp
  | cons a t ih =>
    have hxt : x ∉ t := fun h => hxA (List.Mem.tail a h)
    have hne : a ≠ x := fun h => hxA (h ▸ List.Mem.head t)
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, beq_false_of_ne hne,
      Bool.not_false, Bool.true_and]
    have iht := ih hxt
    omega

private theorem listDiffCount15_cons (x : Nat) (L : List Nat) (hx : x ∉ L) (d : Nat) :
    listDiffCount15 (x :: L) d =
      listDiffCount15 L d +
      L.countP (fun a => zsub 15 x a == d) +
      L.countP (fun a => zsub 15 a x == d) := by
  unfold listDiffCount15
  simp only [List.flatMap_cons, List.map_cons, List.countP_append, List.countP_cons]
  have hxx : (!(x == x) && (zsub 15 x x == d)) = false := by simp
  rw [hxx]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have h1 : (L.map (fun b => (x, b))).countP (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d)) =
            L.countP (fun a => zsub 15 x a == d) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro a ha
    have hne : x ≠ a := fun h => hx (h ▸ ha)
    simp [beq_false_of_ne hne]
  rw [h1, flatMap_cons_countP x L L hx d]
  omega

private theorem listDiffCount15_sub_le (A B : List Nat) (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hsub : ∀ x ∈ A, x ∈ B) (d : Nat) :
    listDiffCount15 A d ≤ listDiffCount15 B d := by
  -- Every pair in `A × A` appears in `B × B`, both nodup, so countP over A×A ≤ countP over B×B
  -- Easier: prove by induction on `A`? No, just prove `A` is a perm of `B.filter (A.contains ·)`!
  have hBfilt : (B.filter (fun x => A.contains x)).Perm A := by
    apply (List.perm_ext_iff_of_nodup (hBnd.filter _) hAnd).mpr
    intro x
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun hx => ⟨hsub x hx, hx⟩⟩
  have hperm_eq : ∀ {L1 L2 : List Nat}, L1.Perm L2 → listDiffCount15 L1 d = listDiffCount15 L2 d := by
    intro L1 L2 hp
    unfold listDiffCount15
    rw [List.countP_flatMap, List.countP_flatMap]
    have hinner : ∀ a : Nat,
        (L1.map (fun b => (a, b))).countP (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d)) =
        (L2.map (fun b => (a, b))).countP (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d)) :=
      fun a => (hp.map _).countP_eq _
    have hmap : L1.map ((List.countP (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d))) ∘ fun a => L1.map (fun b => (a, b))) =
                L1.map ((List.countP (fun p => !(p.1 == p.2) && (zsub 15 p.1 p.2 == d))) ∘ fun a => L2.map (fun b => (a, b))) := by
      apply List.map_congr_left; intro a _; exact hinner a
    rw [hmap]
    -- perm preserves sum
    have hsum : ∀ {u w : List Nat}, u.Perm w → u.sum = w.sum := by
      intro u w hpw
      induction hpw with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap _ _ _ => simp; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact hsum (hp.map _)
  rw [← hperm_eq hBfilt]
  -- Now prove `listDiffCount15 (B.filter p) d ≤ listDiffCount15 B d` by induction on `B`!
  clear hBfilt hperm_eq hsub hAnd
  induction B with
  | nil => simp [listDiffCount15]
  | cons x rest ih =>
    rw [List.nodup_cons] at hBnd
    have hrest := ih hBnd.2
    rw [listDiffCount15_cons x rest hBnd.1 d]
    simp only [List.filter_cons]
    split
    · have hxfilt : x ∉ rest.filter (fun y => A.contains y) := fun h => hBnd.1 (List.mem_filter.mp h).1
      rw [listDiffCount15_cons x (rest.filter (fun y => A.contains y)) hxfilt d]
      have hfilt_le : ∀ (L : List Nat) (q r : Nat → Bool), (L.filter r).countP q ≤ L.countP q := by
        intro L q r
        induction L with
        | nil => simp
        | cons a t ihl =>
          simp only [List.filter_cons, List.countP_cons]
          cases r a <;> cases hq : q a <;> simp [hq] <;> omega
      have h1 := hfilt_le rest (fun a => zsub 15 x a == d) (fun y => A.contains y)
      have h2 := hfilt_le rest (fun a => zsub 15 a x == d) (fun y => A.contains y)
      omega
    · omega

private theorem listDiffCount15_zero_of_lt (L : List Nat) (hL : ∀ x ∈ L, x < 15) :
    listDiffCount15 L 0 = 0 := by
  unfold listDiffCount15
  rw [List.countP_eq_zero]
  intro ⟨a, b⟩ hmem
  rcases List.mem_flatMap.mp hmem with ⟨a', ha', hmem2⟩
  rcases List.mem_map.mp hmem2 with ⟨b', hb', heq⟩
  cases heq
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
  rintro ⟨hne, hz⟩
  have ha15 : a < 15 := hL a ha'
  have hb15 : b < 15 := hL b hb'
  unfold zsub at hz
  rw [Nat.mod_eq_of_lt hb15] at hz
  by_cases hlt : a < b
  · have : a + 15 - b < 15 := by omega
    rw [Nat.mod_eq_of_lt this] at hz; omega
  · have : a + 15 - b = (a - b) + 15 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - b < 15)] at hz
    omega

/-- Key soundness lemma: any strictly sorted 7-element `(15, 7, 3)` difference set `0 :: rest`
    satisfies `isSingerOrNegTranslate15`. -/
private theorem diffSet_zero_is_singer (S : List Nat)
    (hDS : IsDiffSet 15 7 3 S) (h0 : 0 ∈ S) :
    isSingerOrNegTranslate15 S = true := by
  -- Build canonical sorted list `C := (List.range 15).filter (S.contains ·)` with same elements as `S`
  have hC_mem : ∀ x : Nat, x ∈ (List.range 15).filter (fun y => S.contains y) ↔ x ∈ S := by
    intro x
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun hx => ⟨hDS.2.2.1 x hx, hx⟩⟩
  have hC_nd : ((List.range 15).filter (fun y => S.contains y)).Nodup :=
    (List.nodup_range).filter _
  have hC_perm : ((List.range 15).filter (fun y => S.contains y)).Perm S :=
    (List.perm_ext_iff_of_nodup hC_nd hDS.2.1).mpr hC_mem
  -- For any `chosen` that is a subset of `S`, trace `checkDiffSetsGo15` along `next = 1..14`:
  have hbound_S : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x ∈ S) → ∀ d : Nat, d < 15 → listDiffCount15 L d ≤ 3 := by
    intro L hLnd hLsub d hd15
    by_cases hd0 : d = 0
    · subst hd0
      rw [listDiffCount15_zero_of_lt L (fun x hx => hDS.2.2.1 x (hLsub x hx))]
      omega
    · have hle := listDiffCount15_sub_le L S hLnd hDS.2.1 hLsub d
      have hS3 : listDiffCount15 S d = 3 := hDS.2.2.2 d (by omega) hd15
      omega
  -- Inductive step on `fuel` from `next` to `15`:
  -- Let `rem(next)` be the elements of `S` that are `≥ next`.
  have htrace : ∀ (fuel next need : Nat) (chosen counts : List Nat),
      fuel + next = 15 →
      1 ≤ next →
      chosen.Nodup →
      (∀ x ∈ chosen, x < next ∧ x ∈ S) →
      (∀ x ∈ S, x < next → x ∈ chosen) →
      chosen.length + need = 7 →
      counts.length = 15 →
      (∀ d : Nat, d < 15 → counts[d]?.getD 0 = listDiffCount15 chosen d) →
      checkDiffSetsGo15 fuel need next chosen counts = true →
      isSingerOrNegTranslate15 S = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro next need chosen counts hfn _ hnd hch_sub hch_cov hlen _ hcnt hgo
      have hnext15 : next = 15 := by omega
      subst hnext15
      -- Every element of `S` is `< 15`, hence in `chosen`; so `chosen.Perm S` and `chosen.length = 7`!
      have hperm : chosen.Perm S :=
        (List.perm_ext_iff_of_nodup hnd hDS.2.1).mpr
          (fun x => ⟨fun hx => (hch_sub x hx).2, fun hx => hch_cov x hx (hDS.2.2.1 x hx)⟩)
      have hclen7 : chosen.length = 7 := by rw [hperm.length_eq, hDS.1]
      have hneed0 : need = 0 := by omega
      subst hneed0
      simp only [checkDiffSetsGo15] at hgo
      have hall : (List.range 14).all (fun i => (counts[i + 1]?.getD 0) == 3) = true := by
        rw [List.all_eq_true]
        intro i hi
        have hilt : i < 14 := List.mem_range.mp hi
        rw [beq_iff_eq, hcnt (i + 1) (by omega)]
        -- `listDiffCount15 chosen = listDiffCount15 S = 3`
        have h1 := listDiffCount15_sub_le chosen S hnd hDS.2.1 (fun x hx => (hch_sub x hx).2) (i + 1)
        have h2 := listDiffCount15_sub_le S chosen hDS.2.1 hnd (fun x hx => hch_cov x hx (hDS.2.2.1 x hx)) (i + 1)
        have h3 : listDiffCount15 S (i + 1) = 3 := hDS.2.2.2 (i + 1) (by omega) (by omega)
        omega
      simp only [hall, ↓reduceIte] at hgo
      -- Transfer `isSingerOrNegTranslate15 chosen = true` to `S` since `chosen` and `S` have the same elements!
      unfold isSingerOrNegTranslate15 at hgo ⊢
      rw [List.any_eq_true] at hgo ⊢
      rcases hgo with ⟨t, ht, hmatch⟩
      refine ⟨t, ht, ?_⟩
      have hsame : ∀ (L : List Nat),
          (chosen.all (fun x => L.contains x) && L.all (fun x => chosen.contains x)) =
          (S.all (fun x => L.contains x) && L.all (fun x => S.contains x)) := by
        intro L
        have ha : chosen.all (fun x => L.contains x) = S.all (fun x => L.contains x) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.contains_iff_mem]
          exact ⟨fun h x hx => h x (hperm.mem_iff.mpr hx), fun h x hx => h x (hperm.mem_iff.mp hx)⟩
        have hb : L.all (fun x => chosen.contains x) = L.all (fun x => S.contains x) := by
          apply List.all_congr rfl
          intro x
          exact Bool.eq_iff_iff.mpr (by simp [hperm.mem_iff])
        rw [ha, hb]
      dsimp only at hmatch ⊢
      rwa [hsame, hsame] at hmatch
    | succ fuel' ih =>
      intro next need chosen counts hfn hnext1 hnd hch_sub hch_cov hlen hclen hcnt hgo
      cases need with
      | zero =>
        -- Already chose 7 elements of `S` (and `S.length = 7`), so `chosen.Perm S`!
        have hclen7 : chosen.length = 7 := by omega
        -- Every element of `S` must be in `chosen` (pigeonhole: both nodup, length 7, `chosen ⊆ S`)
        have hSsub : ∀ x ∈ S, x ∈ chosen := by
          intro x hxS
          by_cases hxC : x ∈ chosen
          · exact hxC
          · exfalso
            have hle : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ y ∈ A, y ∈ B) → A.length ≤ B.length := by
              intro A
              induction A with
              | nil => intro _ _ _ _; exact Nat.zero_le _
              | cons a rest iha =>
                intro B hAn hBn hAB
                rw [List.nodup_cons] at hAn
                have haB : a ∈ B := hAB a (List.Mem.head rest)
                have herase := List.length_erase_of_mem haB
                have hpos := List.length_pos_of_mem haB
                have hsub' : ∀ y ∈ rest, y ∈ B.erase a := by
                  intro y hy
                  have hne : y ≠ a := fun h => hAn.1 (h ▸ hy)
                  exact (List.mem_erase_of_ne hne).mpr (hAB y (List.Mem.tail a hy))
                have h := iha (B.erase a) hAn.2 (hBn.erase a) hsub'
                simp only [List.length_cons]; omega
            have h8 := hle (x :: chosen) S (List.nodup_cons.mpr ⟨hxC, hnd⟩) hDS.2.1 (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hyC
              · exact hxS
              · exact (hch_sub y hyC).2)
            simp only [List.length_cons, hclen7, hDS.1] at h8
            omega
        have hperm : chosen.Perm S :=
          (List.perm_ext_iff_of_nodup hnd hDS.2.1).mpr (fun x => ⟨fun hx => (hch_sub x hx).2, hSsub x⟩)
        simp only [checkDiffSetsGo15] at hgo
        have hall : (List.range 14).all (fun i => (counts[i + 1]?.getD 0) == 3) = true := by
          rw [List.all_eq_true]
          intro i hi
          have hilt : i < 14 := List.mem_range.mp hi
          rw [beq_iff_eq, hcnt (i + 1) (by omega)]
          have h1 := listDiffCount15_sub_le chosen S hnd hDS.2.1 (fun x hx => (hch_sub x hx).2) (i + 1)
          have h2 := listDiffCount15_sub_le S chosen hDS.2.1 hnd hSsub (i + 1)
          have h3 : listDiffCount15 S (i + 1) = 3 := hDS.2.2.2 (i + 1) (by omega) (by omega)
          omega
        simp only [hall, ↓reduceIte] at hgo
        unfold isSingerOrNegTranslate15 at hgo ⊢
        rw [List.any_eq_true] at hgo ⊢
        rcases hgo with ⟨t, ht, hmatch⟩
        refine ⟨t, ht, ?_⟩
        have hsame : ∀ (L : List Nat),
            (chosen.all (fun x => L.contains x) && L.all (fun x => chosen.contains x)) =
            (S.all (fun x => L.contains x) && L.all (fun x => S.contains x)) := by
          intro L
          have ha : chosen.all (fun x => L.contains x) = S.all (fun x => L.contains x) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, List.contains_iff_mem]
            exact ⟨fun h x hx => h x (hperm.mem_iff.mpr hx), fun h x hx => h x (hperm.mem_iff.mp hx)⟩
          have hb : L.all (fun x => chosen.contains x) = L.all (fun x => S.contains x) := by
            apply List.all_congr rfl
            intro x
            exact Bool.eq_iff_iff.mpr (by simp [hperm.mem_iff])
          rw [ha, hb]
        dsimp only at hmatch ⊢
        rwa [hsame, hsame] at hmatch
      | succ need' =>
        -- Show `¬ (fuel' + 1 < need' + 1)` because the remaining `need' + 1` elements of `S` all lie in `{next .. 14}`!
        have hnot_lt : ¬ (fuel' + 1 < need' + 1) := by
          intro hlt
          -- `S.filter (· ≥ next)` is nodup, every element is in `[next..14]`, and its length is ≥ `need' + 1`!
          have hSrem_len : (S.filter (fun x => decide (next ≤ x))).length + chosen.length = S.length := by
            have hpart : S.countP (fun x => decide (next ≤ x)) + S.countP (fun x => decide (x < next)) = S.length := by
              have hlen_split := List.length_eq_countP_add_countP (p := fun x => decide (next ≤ x)) (l := S)
              have h2 : S.countP (fun a => decide (¬ decide (next ≤ a) = true)) = S.countP (fun x => decide (x < next)) := by
                apply List.countP_congr
                intro x _
                simp only [decide_eq_true_eq]
                omega
              omega
            have hlt_perm : (S.filter (fun x => decide (x < next))).Perm chosen := by
              apply (List.perm_ext_iff_of_nodup (hDS.2.1.filter _) hnd).mpr
              intro x
              simp only [List.mem_filter, decide_eq_true_eq]
              exact ⟨fun ⟨hxS, hxlt⟩ => hch_cov x hxS hxlt, fun hxC => ⟨(hch_sub x hxC).2, (hch_sub x hxC).1⟩⟩
            have hc1 : (S.filter (fun x => decide (next ≤ x))).length = S.countP (fun x => decide (next ≤ x)) :=
              List.countP_eq_length_filter.symm
            have hc2 : (S.filter (fun x => decide (x < next))).length = S.countP (fun x => decide (x < next)) :=
              List.countP_eq_length_filter.symm
            have hpeq := hlt_perm.length_eq
            omega
          -- Every element of `S.filter (· ≥ next)` is in `(List.range (fuel' + 1)).map (· + next)`!
          let box := (List.range (fuel' + 1)).map (fun j => j + next)
          have hbox_len : box.length = fuel' + 1 := by simp [box]
          have hbox_nd : box.Nodup := by
            have haux : ∀ (L : List Nat), L.Nodup → (L.map (fun j => j + next)).Nodup := by
              intro L
              induction L with
              | nil => intro _; simp
              | cons a t ihl =>
                intro hLnd; rw [List.nodup_cons] at hLnd
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihl hLnd.2⟩
                rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
                exact hLnd.1 ((by omega : b = a) ▸ hb)
            exact haux (List.range (fuel' + 1)) List.nodup_range
          have hle_nodup : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ y ∈ A, y ∈ B) → A.length ≤ B.length := by
            intro A
            induction A with
            | nil => intro _ _ _ _; exact Nat.zero_le _
            | cons a rest iha =>
              intro B hAn hBn hAB
              rw [List.nodup_cons] at hAn
              have haB : a ∈ B := hAB a (List.Mem.head rest)
              have herase := List.length_erase_of_mem haB
              have hpos := List.length_pos_of_mem haB
              have hsub' : ∀ y ∈ rest, y ∈ B.erase a := by
                intro y hy
                have hne : y ≠ a := fun h => hAn.1 (h ▸ hy)
                exact (List.mem_erase_of_ne hne).mpr (hAB y (List.Mem.tail a hy))
              have h := iha (B.erase a) hAn.2 (hBn.erase a) hsub'
              simp only [List.length_cons]; omega
          have hle_box := hle_nodup (S.filter (fun x => decide (next ≤ x))) box (hDS.2.1.filter _) hbox_nd (by
            intro y hy
            rcases List.mem_filter.mp hy with ⟨hyS, hyle⟩
            have hyle' : next ≤ y := of_decide_eq_true hyle
            have hylt : y < 15 := hDS.2.2.1 y hyS
            exact List.mem_map.mpr ⟨y - next, List.mem_range.mpr (by omega), by omega⟩)
          rw [hbox_len] at hle_box
          have hS7 := hDS.1
          omega
        simp only [checkDiffSetsGo15, ite_eq_right hnot_lt, Bool.and_eq_true] at hgo
        rcases hgo with ⟨hokInc, hokSkip⟩
        by_cases hmem : next ∈ S
        · -- Take the include branch!
          have hnotmem : next ∉ chosen := fun h => Nat.lt_irrefl next (hch_sub next h).1
          have hnd' : (next :: chosen).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
          have hsub' : ∀ x ∈ next :: chosen, x < next + 1 ∧ x ∈ S := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxC
            · exact ⟨Nat.lt_succ_self _, hmem⟩
            · exact ⟨Nat.lt_trans (hch_sub x hxC).1 (Nat.lt_succ_self _), (hch_sub x hxC).2⟩
          have hbound : ∀ d : Nat, d < 15 →
              counts[d]?.getD 0 + chosen.countP (fun a => zsub 15 next a == d) +
                chosen.countP (fun a => zsub 15 a next == d) ≤ 3 := by
            intro d hd15
            rw [hcnt d hd15, ← listDiffCount15_cons next chosen hnotmem d]
            exact hbound_S (next :: chosen) hnd' (fun x hx => (hsub' x hx).2) d hd15
          rcases addDiffs15_spec next chosen counts hclen hbound with ⟨counts', hadd, hclen', hval'⟩
          rw [hadd] at hokInc
          exact ih (next + 1) need' (next :: chosen) counts' (by omega) (by omega) hnd' hsub'
            (fun x hxS hxlt => by
              by_cases hxn : x = next
              · subst hxn; exact List.Mem.head _
              · exact List.Mem.tail _ (hch_cov x hxS (by omega)))
            (by simp; omega) hclen'
            (fun d hd15 => by rw [hval' d hd15, hcnt d hd15, listDiffCount15_cons next chosen hnotmem d])
            hokInc
        · -- Take the skip branch!
          exact ih (next + 1) (need' + 1) chosen counts (by omega) (by omega) hnd
            (fun x hx => ⟨Nat.lt_trans (hch_sub x hx).1 (Nat.lt_succ_self _), (hch_sub x hx).2⟩)
            (fun x hxS hxlt => by
              have hne : x ≠ next := fun h => hmem (h ▸ hxS)
              exact hch_cov x hxS (by omega))
            hlen hclen hcnt hokSkip
  exact htrace 14 1 6 [0] (List.replicate 15 0) (by decide) (by decide) (by decide)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, h0⟩)
    (fun x _ hxlt => by
      have hx0 : x = 0 := by omega
      subst hx0; exact List.Mem.head _)
    (by decide) (by decide)
    (fun d hd15 => by
      have hdlt : d < (List.replicate 15 0).length := by simp [hd15]
      rw [List.getElem?_eq_getElem hdlt, List.getElem_replicate]
      rfl)
    checkDiffSetsGo15_true

/-- Helper: translating a `(15, 7, 3)` difference set by `t` preserves `IsDiffSet 15 7 3`. -/
private theorem isDiffSet15_translate {D : List Nat} (hDS : IsDiffSet 15 7 3 D) (t : Nat) :
    IsDiffSet 15 7 3 (D.map (fun x => zadd 15 x t)) := by
  rcases hDS with ⟨hlen, hnd, hlt, hdiff⟩
  refine ⟨by simp [hlen], ?_, ?_, ?_⟩
  · -- nodup via injectivity of `zadd 15 · t` on `{0..14}`
    have haux : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < 15) → (L.map (fun x => zadd 15 x t)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons a rest ih =>
        intro hLnd hLlt
        rw [List.nodup_cons] at hLnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hLnd.2 (fun y hy => hLlt y (List.Mem.tail a hy))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hab⟩
        have ha15 : a < 15 := hLlt a (List.Mem.head rest)
        have hb15 : b < 15 := hLlt b (List.Mem.tail a hb)
        have hba : b = a := by
          unfold zadd at hab
          have h1 := congrArg (fun z => (z + (15 - t % 15)) % 15) hab
          have hsimp : ∀ z : Nat, z < 15 → ((z + t) % 15 + (15 - t % 15)) % 15 = z := by
            intro z hz
            rw [Nat.mod_add_mod]
            have htm : t % 15 < 15 := Nat.mod_lt t (by decide)
            have htdiv : t = 15 * (t / 15) + t % 15 := (Nat.div_add_mod t 15).symm
            have hmul : 15 * (t / 15 + 1) = 15 * (t / 15) + 15 := Nat.mul_succ 15 (t / 15)
            have hrew : z + t + (15 - t % 15) = z + 15 * (t / 15 + 1) := by omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
          rw [hsimp b hb15, hsimp a ha15] at h1
          exact h1
        exact hLnd.1 (hba ▸ hb)
    exact haux D hnd hlt
  · intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Nat.mod_lt _ (by decide)
  · intro d hd1 hd15
    rw [← hdiff d hd1 hd15]
    simp only [List.flatMap_map, List.map_map, List.countP_flatMap, List.countP_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro a ha
    apply List.countP_congr
    intro b hb
    have ha15 : a < 15 := hlt a ha
    have hb15 : b < 15 := hlt b hb
    have hEq : (zadd 15 a t == zadd 15 b t) = (a == b) := by
      by_cases hab : a = b
      · subst hab; simp
      · have hne : zadd 15 a t ≠ zadd 15 b t := by
          intro h
          unfold zadd at h
          have h1 := congrArg (fun z => (z + (15 - t % 15)) % 15) h
          have hsimp : ∀ z : Nat, z < 15 → ((z + t) % 15 + (15 - t % 15)) % 15 = z := by
            intro z hz
            rw [Nat.mod_add_mod]
            have htm : t % 15 < 15 := Nat.mod_lt t (by decide)
            have htdiv : t = 15 * (t / 15) + t % 15 := (Nat.div_add_mod t 15).symm
            have hmul : 15 * (t / 15 + 1) = 15 * (t / 15) + 15 := Nat.mul_succ 15 (t / 15)
            have hrew : z + t + (15 - t % 15) = z + 15 * (t / 15 + 1) := by omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
          rw [hsimp a ha15, hsimp b hb15] at h1
          exact hab h1
        rw [beq_false_of_ne hne, beq_false_of_ne hab]
    rw [hEq, zsub_zadd_right 15 a b t (by decide)]

/-- **UNCONDITIONAL REFUTATION FOR ALL 30 `(15, 7, 3)` DIFFERENCE SETS IN `Z_15`:**
    For EVERY `(15, 7, 3)` difference set `D ⊆ Z_15`, the connected 4-regular 7-vertex graph
    `compl(C_3 ⊔ C_4)` admits NO `(D, 2)`-graceful labeling. -/
theorem comp_C3_u_C4_not_graceful_for_all_diff_sets_15 :
    ∀ D : List Nat, IsDiffSet 15 7 3 D → ¬ IsDGraceful 15 2 D comp_C3_u_C4 := by
  intro D hDS hgr
  -- First pick an element `x0 ∈ D` (since `D.length = 7`) and translate `D` by `t0 = 15 - x0` so `0 ∈ D0`
  cases hDeq : D with
  | nil => rw [hDeq] at hDS; cases hDS.1
  | cons x0 rest =>
    have hx0 : x0 ∈ D := hDeq ▸ List.Mem.head rest
    have hx0lt : x0 < 15 := hDS.2.2.1 x0 hx0
    let t0 := 15 - x0
    let D0 := D.map (fun x => zadd 15 x t0)
    have hD0_DS : IsDiffSet 15 7 3 D0 := isDiffSet15_translate hDS t0
    have h0inD0 : 0 ∈ D0 := by
      have hzero : zadd 15 x0 t0 = 0 := by
        unfold zadd t0; have : x0 + (15 - x0) = 15 := by omega
        rw [this]
      exact List.mem_map.mpr ⟨x0, hx0, hzero⟩
    -- Transfer gracefulness from `D` to `D0` by translation `t0`
    rcases hgr with ⟨f, hf⟩
    have hf0 : IsGracefulLabeling 15 2 D0 comp_C3_u_C4 (fun u => zadd 15 (f u) t0) :=
      graceful_translate (by decide) hDS.2.2.1 hf t0
    -- By our exhaustive classification, `D0` equals `D15 + t` or `-D15 + t` for some `t < 15`
    have hcls := diffSet_zero_is_singer D0 hD0_DS h0inD0
    unfold isSingerOrNegTranslate15 at hcls
    rw [List.any_eq_true] at hcls
    rcases hcls with ⟨t, ht, hmatch⟩
    have ht15 : t < 15 := List.mem_range.mp ht
    rcases Bool.or_eq_true_iff.mp hmatch with hDt | hNt
    · -- Case 1: `D0` has the same elements as `D15 + t`; shift back by `15 - t` to land in `D15`!
      have hD0sub : ∀ x ∈ D0, x ∈ D15.map (fun y => zadd 15 y t) := by
        intro x hx
        have h1 := (Bool.and_eq_true _ _).mp hDt |>.1
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 x hx)
      have hfDt : IsDGraceful 15 2 (D15.map (fun y => zadd 15 y t)) comp_C3_u_C4 :=
        isDGraceful_of_subset hD0sub ⟨_, hf0⟩
      rcases hfDt with ⟨g, hg⟩
      have hDt_lt : ∀ x ∈ D15.map (fun y => zadd 15 y t), x < 15 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by decide)
      have hg_back := graceful_translate (by decide) hDt_lt hg (15 - t)
      have hback_sub : ∀ x ∈ (D15.map (fun y => zadd 15 y t)).map (fun y => zadd 15 y (15 - t)), x ∈ D15 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        have hz15 : z < 15 := D15_is_diff_set.2.2.1 z hz
        have heq : zadd 15 (zadd 15 z t) (15 - t) = z := by
          unfold zadd
          rw [Nat.mod_add_mod]
          have : z + t + (15 - t) = z + 15 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hz15]
        rwa [heq]
      exact comp_C3_u_C4_not_D15_graceful (isDGraceful_of_subset hback_sub ⟨_, hg_back⟩)
    · -- Case 2: `D0` has the same elements as `-D15 + t`; shift by `15 - t` then negate to land in `D15`!
      have hD0sub : ∀ x ∈ D0, x ∈ D15.map (fun y => zadd 15 (zneg 15 y) t) := by
        intro x hx
        have h1 := (Bool.and_eq_true _ _).mp hNt |>.1
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 x hx)
      have hfNt : IsDGraceful 15 2 (D15.map (fun y => zadd 15 (zneg 15 y) t)) comp_C3_u_C4 :=
        isDGraceful_of_subset hD0sub ⟨_, hf0⟩
      rcases hfNt with ⟨g, hg⟩
      have hNt_lt : ∀ x ∈ D15.map (fun y => zadd 15 (zneg 15 y) t), x < 15 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by decide)
      have hg_shift := graceful_translate (by decide) hNt_lt hg (15 - t)
      have hsh_lt : ∀ x ∈ (D15.map (fun y => zadd 15 (zneg 15 y) t)).map (fun y => zadd 15 y (15 - t)), x < 15 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by decide)
      have hg_neg := graceful_neg (by decide) hsh_lt hg_shift
      have hback_sub : ∀ x ∈ ((D15.map (fun y => zadd 15 (zneg 15 y) t)).map (fun y => zadd 15 y (15 - t))).map (fun y => zneg 15 y), x ∈ D15 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        have hz15 : z < 15 := D15_is_diff_set.2.2.1 z hz
        have heq : zneg 15 (zadd 15 (zadd 15 (zneg 15 z) t) (15 - t)) = z := by
          unfold zadd zneg
          rw [Nat.mod_add_mod]
          have hnz : (15 - z % 15) % 15 < 15 := Nat.mod_lt _ (by decide)
          have h1 : (15 - z % 15) % 15 + t + (15 - t) = (15 - z % 15) % 15 + 15 := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hnz, Nat.mod_eq_of_lt hnz, Nat.mod_eq_of_lt hz15]
          by_cases hz0 : z = 0
          · subst hz0; rfl
          · have hlt1 : 15 - z < 15 := by omega
            rw [Nat.mod_eq_of_lt hlt1]
            have h2 : 15 - (15 - z) = z := by omega
            rw [h2, Nat.mod_eq_of_lt hz15]
        rwa [heq]
      exact comp_C3_u_C4_not_D15_graceful (isDGraceful_of_subset hback_sub ⟨_, hg_neg⟩)

/-! ### Complete Positive Classification for `q = 2, v = 4`: `C_7` and `compl(C_7)` ARE `D15`-Graceful -/

/-- Explicit verified `(D15, 1)`-graceful labeling of `C_7`: `[0, 1, 8, 4, 10, 5, 2]`. -/
def C7_witness (u : Fin 7) : Nat :=
  match u.val with
  | 0 => 0
  | 1 => 1
  | 2 => 8
  | 3 => 4
  | 4 => 10
  | 5 => 5
  | _ => 2

theorem C7_witness_graceful : IsGracefulLabeling 15 1 D15 C7 C7_witness := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u
    rcases u with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [C7_witness, D15]
  · intro u w heq
    rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
    match u, hu, w, hw with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
    | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ =>
      simp_all [C7_witness]
  · intro d hd1 hd15
    have hall : (List.range 14).all (fun i => graphDiffCount 15 C7 C7_witness (i + 1) == 1) = true := by
      decide
    have hmem : d - 1 ∈ List.range 14 := List.mem_range.mpr (by omega)
    have hstep := beq_iff_eq.mp (List.all_eq_true.mp hall (d - 1) hmem)
    have heq : d - 1 + 1 = d := by omega
    rwa [heq] at hstep

theorem C7_is_D15_graceful : IsDGraceful 15 1 D15 C7 :=
  ⟨C7_witness, C7_witness_graceful⟩

theorem comp_C7_is_D15_graceful : IsDGraceful 15 2 D15 comp_C7 :=
  (complement_isDGraceful_iff D15_is_diff_set (lam := 1) (by decide)).mp C7_is_D15_graceful

end SingerGraceful
