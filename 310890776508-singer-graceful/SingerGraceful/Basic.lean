/-
  SingerGraceful/Basic.lean
  General definitions and theorems for difference-set graceful graph labelings
  (Buratti, Nakić, Wassermann, J. Combin. Des. 2021 / arXiv:1907.03194v2).
  Stock Lean 4.36.0 only — zero external dependencies, zero sorry, zero native_decide.
-/

namespace SingerGraceful

/-- Simple undirected graph on `Fin k`. -/
structure SGraph (k : Nat) where
  adj : Fin k → Fin k → Bool
  loopless : ∀ u : Fin k, adj u u = false
  symm : ∀ u w : Fin k, adj u w = adj w u

/-- Complement of a simple graph on `Fin k`. -/
def SGraph.compl {k : Nat} (G : SGraph k) : SGraph k where
  adj u w := if u == w then false else !(G.adj u w)
  loopless u := by simp
  symm u w := by
    by_cases h : u = w
    · subst h; simp
    · have hne : w ≠ u := Ne.symm h
      simp [h, hne, G.symm u w]

/-- Degree of vertex `u` in `G`. -/
def SGraph.deg {k : Nat} (G : SGraph k) (u : Fin k) : Nat :=
  (List.finRange k).countP (fun w => G.adj u w)

/-- `G` is `r`-regular if every vertex has degree `r`. -/
def SGraph.IsRegular {k : Nat} (G : SGraph k) (r : Nat) : Prop :=
  ∀ u : Fin k, G.deg u = r

/-- Walk of exact length `n` in `G`. -/
def SGraph.WalkLen {k : Nat} (G : SGraph k) : Nat → Fin k → Fin k → Prop
  | 0, u, w => u = w
  | n + 1, u, w => ∃ x : Fin k, G.adj u x = true ∧ G.WalkLen n x w

/-- `G` is connected. -/
def SGraph.IsConnected {k : Nat} (G : SGraph k) : Prop :=
  ∀ u w : Fin k, ∃ n : Nat, G.WalkLen n u w

/-- `G` has diameter at most 2. -/
def SGraph.HasDiamLe2 {k : Nat} (G : SGraph k) : Prop :=
  ∀ u w : Fin k, u = w ∨ G.adj u w = true ∨ ∃ x : Fin k, G.adj u x = true ∧ G.adj x w = true

theorem SGraph.connected_of_diamLe2 {k : Nat} {G : SGraph k} (h : G.HasDiamLe2) : G.IsConnected := by
  intro u w
  rcases h u w with rfl | hadj | ⟨x, h1, h2⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, w, hadj, rfl⟩
  · exact ⟨2, x, h1, w, h2, rfl⟩

/-- General theorem: if `G` admits a nonempty proper cut with no crossing edges
    (i.e. `G` is disconnected), then `G.compl` has diameter at most 2 and is connected. -/
theorem SGraph.compl_diamLe2_of_disconnected {k : Nat} {G : SGraph k}
    (side : Fin k → Bool)
    (h0 : ∃ a : Fin k, side a = false)
    (h1 : ∃ b : Fin k, side b = true)
    (hcut : ∀ u w : Fin k, side u ≠ side w → G.adj u w = false) :
    G.compl.HasDiamLe2 := by
  intro u w
  by_cases huw : u = w
  · exact Or.inl huw
  · by_cases hside : side u = side w
    · right; right
      cases hsu : side u
      · rcases h1 with ⟨b, hb⟩
        refine ⟨b, ?_, ?_⟩
        · have hne : u ≠ b := by intro heq; subst heq; rw [hsu] at hb; cases hb
          have hno : G.adj u b = false := hcut u b (by rw [hsu, hb]; decide)
          simp [SGraph.compl, hne, hno]
        · have hsw : side w = false := by rw [← hside, hsu]
          have hne : b ≠ w := by intro heq; subst heq; rw [hsw] at hb; cases hb
          have hno : G.adj b w = false := hcut b w (by rw [hb, hsw]; decide)
          simp [SGraph.compl, hne, hno]
      · rcases h0 with ⟨a, ha⟩
        refine ⟨a, ?_, ?_⟩
        · have hne : u ≠ a := by intro heq; subst heq; rw [hsu] at ha; cases ha
          have hno : G.adj u a = false := hcut u a (by rw [hsu, ha]; decide)
          simp [SGraph.compl, hne, hno]
        · have hsw : side w = true := by rw [← hside, hsu]
          have hne : a ≠ w := by intro heq; subst heq; rw [hsw] at ha; cases ha
          have hno : G.adj a w = false := hcut a w (by rw [ha, hsw]; decide)
          simp [SGraph.compl, hne, hno]
    · right; left
      have hno : G.adj u w = false := hcut u w hside
      simp [SGraph.compl, huw, hno]

theorem SGraph.compl_connected_of_disconnected {k : Nat} {G : SGraph k}
    (side : Fin k → Bool)
    (h0 : ∃ a : Fin k, side a = false)
    (h1 : ∃ b : Fin k, side b = true)
    (hcut : ∀ u w : Fin k, side u ≠ side w → G.adj u w = false) :
    G.compl.IsConnected :=
  SGraph.connected_of_diamLe2 (SGraph.compl_diamLe2_of_disconnected side h0 h1 hcut)

/-- Subtraction in `Z_v`: `(a - b) mod v`. -/
def zsub (v : Nat) (a b : Nat) : Nat := (a + v - b % v) % v

/-- Addition in `Z_v`. -/
def zadd (v : Nat) (a b : Nat) : Nat := (a + b) % v

/-- Negation in `Z_v`. -/
def zneg (v : Nat) (a : Nat) : Nat := (v - a % v) % v

/-- Multiplication in `Z_v`. -/
def zmul (v : Nat) (a b : Nat) : Nat := (a * b) % v

/-- Ordered pairs of indices in `Fin k`. -/
def allPairs (k : Nat) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap (fun u => (List.finRange k).map (fun w => (u, w)))

/-- Number of ordered adjacent pairs `(u, w)` in `G` whose difference `f u - f w (mod v)` equals `d`. -/
def graphDiffCount {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat) (d : Nat) : Nat :=
  (allPairs k).countP (fun p => G.adj p.1 p.2 && (zsub v (f p.1) (f p.2) == d))

/-- Number of ordered distinct pairs `(u, w)` whose difference `f u - f w (mod v)` equals `d`. -/
def fullDiffCount {k : Nat} (v : Nat) (f : Fin k → Nat) (d : Nat) : Nat :=
  (allPairs k).countP (fun p => !(p.1 == p.2) && (zsub v (f p.1) (f p.2) == d))

/-- A `(v, k, mu)` difference set in `Z_v`, represented as a list `D : List Nat` of length `k`
    with distinct elements `< v` whose ordered pairwise differences cover `1..v-1` exactly `mu` times. -/
def IsDiffSet (v k mu : Nat) (D : List Nat) : Prop :=
  D.length = k ∧
  D.Nodup ∧
  (∀ x ∈ D, x < v) ∧
  (∀ d : Nat, 1 ≤ d → d < v →
    (D.flatMap (fun a => D.map (fun b => (a, b)))).countP
      (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d)) = mu)

/-- `f : Fin k → Nat` is an injective labeling into `D`. -/
def IsLabelingOn {k : Nat} (D : List Nat) (f : Fin k → Nat) : Prop :=
  (∀ u : Fin k, f u ∈ D) ∧ (∀ u w : Fin k, f u = f w → u = w)

/-- Definition 9.1 (Buratti–Nakić–Wassermann 2021): `f` is a graceful `D`-labeling of `G`
    of order `k = |D|` and multiplicity `lam` in `Z_v`. -/
def IsGracefulLabeling {k : Nat} (v lam : Nat) (D : List Nat) (G : SGraph k) (f : Fin k → Nat) : Prop :=
  IsLabelingOn D f ∧
  (∀ d : Nat, 1 ≤ d → d < v → graphDiffCount v G f d = lam)

/-- `G` is `(D, lam)`-graceful in `Z_v`. -/
def IsDGraceful {k : Nat} (v lam : Nat) (D : List Nat) (G : SGraph k) : Prop :=
  ∃ f : Fin k → Nat, IsGracefulLabeling v lam D G f

/-! ### Self-contained List / Nodup / Modular Arithmetic Helpers -/

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact hnd.1 ((hinj b a hfab) ▸ hb)

private theorem nodup_append_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with ht | hl2
    · exact h1.1 ht
    · exact hdisj a (List.Mem.head t) hl2

theorem mem_allPairs {k : Nat} (q : Fin k × Fin k) : q ∈ allPairs k := by
  rcases q with ⟨u, w⟩
  unfold allPairs
  exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩⟩

private theorem allPairs_nodup (k : Nat) : (allPairs k).Nodup := by
  unfold allPairs
  have haux : ∀ (L : List (Fin k)), L.Nodup →
      (L.flatMap (fun u => (List.finRange k).map (fun w => (u, w)))).Nodup := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons u rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      apply nodup_append_disj
      · exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_finRange k)
      · exact ih hnd.2
      · intro x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨w1, _, rfl⟩
        rcases List.mem_flatMap.mp hx2 with ⟨u2, hu2, hx2'⟩
        rcases List.mem_map.mp hx2' with ⟨w2, _, heq⟩
        exact hnd.1 ((Prod.mk.inj heq).1 ▸ hu2)
  exact haux (List.finRange k) (List.nodup_finRange k)

private theorem countP_disjoint_add {α : Type} (l : List α) (p q r : α → Bool)
    (hsplit : ∀ x ∈ l, r x = (p x || q x))
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    l.countP p + l.countP q = l.countP r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hs := hsplit a (List.Mem.head t)
    have hd := hdisj a (List.Mem.head t)
    have iht := ih (fun x hx => hsplit x (List.Mem.tail a hx)) (fun x hx => hdisj x (List.Mem.tail a hx))
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- Exact partition of all ordered distinct pairs into edges of `G` and edges of `G.compl`. -/
theorem graphDiffCount_add_compl {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat) (d : Nat) :
    graphDiffCount v G f d + graphDiffCount v G.compl f d = fullDiffCount v f d := by
  unfold graphDiffCount fullDiffCount
  apply countP_disjoint_add
  · intro p _
    by_cases hEq : p.1 = p.2
    · rw [hEq]; simp [SGraph.compl, G.loopless]
    · cases hadj : G.adj p.1 p.2 <;> simp [SGraph.compl, hEq, hadj]
  · intro p _
    by_cases hEq : p.1 = p.2
    · rw [hEq]; simp [SGraph.compl, G.loopless]
    · cases hadj : G.adj p.1 p.2 <;> simp [SGraph.compl, hEq, hadj]

private theorem mem_ofFn_of_injective_card {k : Nat} {D : List Nat} {f : Fin k → Nat}
    (hDlen : D.length = k) (hDnodup : D.Nodup)
    (hin : ∀ u : Fin k, f u ∈ D) (hinj : ∀ u w : Fin k, f u = f w → u = w) :
    ∀ x ∈ D, ∃ u : Fin k, f u = x := by
  let L := (List.finRange k).map f
  have hLlen : L.length = k := by simp [L]
  have hLnodup : L.Nodup := nodup_map_inj hinj (List.nodup_finRange k)
  have hsub : ∀ x ∈ L, x ∈ D := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact hin u
  intro x hxD
  by_cases hxL : x ∈ L
  · rcases List.mem_map.mp hxL with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  · exfalso
    have hcount_le : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ y ∈ A, y ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _ _; exact Nat.zero_le _
      | cons a rest ih =>
        intro B hAn hBn hAB
        rw [List.nodup_cons] at hAn
        have haB : a ∈ B := hAB a (List.Mem.head rest)
        have herase_len : (B.erase a).length = B.length - 1 := List.length_erase_of_mem haB
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        have hsub' : ∀ y ∈ rest, y ∈ B.erase a := by
          intro y hy
          have hne : y ≠ a := fun h => hAn.1 (h ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr (hAB y (List.Mem.tail a hy))
        have hle := ih (B.erase a) hAn.2 (hBn.erase a) hsub'
        simp only [List.length_cons]
        omega
    have hle := hcount_le (x :: L) D (List.nodup_cons.mpr ⟨hxL, hLnodup⟩) hDnodup (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyL
      · exact hxD
      · exact hsub y hyL)
    simp only [List.length_cons, hLlen, hDlen] at hle
    omega

private theorem perm_of_nodup_subset {A B : List Nat}
    (hAn : A.Nodup) (hBn : B.Nodup)
    (hAB : ∀ x ∈ A, x ∈ B) (hBA : ∀ x ∈ B, x ∈ A) : A.Perm B :=
  (List.perm_ext_iff_of_nodup hAn hBn).mpr (fun x => ⟨hAB x, hBA x⟩)

private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem fullDiffCount_eq_diffSetCount {k : Nat} {v : Nat} {D : List Nat} {f : Fin k → Nat}
    (hDlen : D.length = k) (hDnodup : D.Nodup)
    (hlab : IsLabelingOn D f) (d : Nat) :
    fullDiffCount v f d =
      (D.flatMap (fun a => D.map (fun b => (a, b)))).countP
        (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d)) := by
  let L := (List.finRange k).map f
  have hLnodup : L.Nodup := nodup_map_inj hlab.2 (List.nodup_finRange k)
  have hLD : L.Perm D := perm_of_nodup_subset hLnodup hDnodup
    (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact hlab.1 u)
    (fun x hx => by rcases mem_ofFn_of_injective_card hDlen hDnodup hlab.1 hlab.2 x hx with ⟨u, rfl⟩
                    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
  have hstep1 : fullDiffCount v f d =
      (L.flatMap (fun a => L.map (fun b => (a, b)))).countP
        (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d)) := by
    unfold fullDiffCount allPairs
    simp only [L, List.flatMap_map, List.map_map, List.countP_flatMap, List.countP_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro u _
    congr 1
    funext w
    have hbij : (f u == f w) = (u == w) := by
      by_cases huw : u = w
      · subst huw; simp
      · have hne : f u ≠ f w := fun h => huw (hlab.2 u w h)
        rw [beq_false_of_ne hne, beq_false_of_ne huw]
    simp [hbij]
  rw [hstep1, List.countP_flatMap, List.countP_flatMap]
  have hinner : ∀ a : Nat,
      (L.map (fun b => (a, b))).countP (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d)) =
      (D.map (fun b => (a, b))).countP (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d)) := by
    intro a
    exact (hLD.map (fun b => (a, b))).countP_eq _
  have hmap : L.map ((List.countP (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d))) ∘ fun a => L.map (fun b => (a, b))) =
              L.map ((List.countP (fun p => !(p.1 == p.2) && (zsub v p.1 p.2 == d))) ∘ fun a => D.map (fun b => (a, b))) := by
    apply List.map_congr_left
    intro a _
    exact hinner a
  rw [hmap]
  exact perm_sum_eq (hLD.map _)

/-- **THEOREM 1 (General Complement Duality Theorem):**
    Let `D` be any `(v, k, mu)` difference set in `Z_v`, `G` any simple graph on `Fin k`,
    and `f : Fin k → Nat` any labeling onto `D`. Then for any `lam ≤ mu`:
      `f` is a graceful `(D, lam)`-labeling of `G`  ↔  `f` is a graceful `(D, mu - lam)`-labeling of `G.compl`. -/
theorem complement_duality_iff {k : Nat} {v mu lam : Nat} {D : List Nat} {G : SGraph k} {f : Fin k → Nat}
    (hDS : IsDiffSet v k mu D) (hlam : lam ≤ mu) :
    IsGracefulLabeling v lam D G f ↔ IsGracefulLabeling v (mu - lam) D G.compl f := by
  rcases hDS with ⟨hDlen, hDnodup, _, hDdiff⟩
  constructor
  · rintro ⟨hlab, hG⟩
    refine ⟨hlab, fun d hd1 hdv => ?_⟩
    have hsum := graphDiffCount_add_compl v G f d
    have hfull := fullDiffCount_eq_diffSetCount (v := v) hDlen hDnodup hlab d
    have hmu := hDdiff d hd1 hdv
    have hg := hG d hd1 hdv
    omega
  · rintro ⟨hlab, hGc⟩
    refine ⟨hlab, fun d hd1 hdv => ?_⟩
    have hsum := graphDiffCount_add_compl v G f d
    have hfull := fullDiffCount_eq_diffSetCount (v := v) hDlen hDnodup hlab d
    have hmu := hDdiff d hd1 hdv
    have hgc := hGc d hd1 hdv
    omega

/-- Corollary: `G` is `(D, lam)`-graceful iff `G.compl` is `(D, mu - lam)`-graceful. -/
theorem complement_isDGraceful_iff {k : Nat} {v mu lam : Nat} {D : List Nat} {G : SGraph k}
    (hDS : IsDiffSet v k mu D) (hlam : lam ≤ mu) :
    IsDGraceful v lam D G ↔ IsDGraceful v (mu - lam) D G.compl := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, (complement_duality_iff hDS hlam).mp hf⟩
  · rintro ⟨f, hf⟩; exact ⟨f, (complement_duality_iff hDS hlam).mpr hf⟩

/-! ### Invariance under translations `x ↦ (x + t) mod v` and negation `x ↦ (v - x) mod v` -/

private theorem mod_add_cancel {v x y c : Nat} (hv : 0 < v) (hx : x < v) (hy : y < v)
    (heq : (x + c) % v = (y + c) % v) : x = y := by
  have h1 := congrArg (fun z => (z + (v - c % v)) % v) heq
  have hsimp : ∀ z : Nat, z < v → ((z + c) % v + (v - c % v)) % v = z := by
    intro z hz
    rw [Nat.mod_add_mod]
    have hcm : c % v < v := Nat.mod_lt c hv
    have hc : c = v * (c / v) + c % v := (Nat.div_add_mod c v).symm
    have hrew : z + c + (v - c % v) = z + v * (c / v + 1) := by
      have : v * (c / v + 1) = v * (c / v) + v := Nat.mul_succ v (c / v)
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  rw [hsimp x hx, hsimp y hy] at h1
  exact h1

theorem zsub_zadd_right (v a b t : Nat) (hv : 0 < v) :
    zsub v (zadd v a t) (zadd v b t) = zsub v a b := by
  unfold zsub zadd
  rw [Nat.mod_mod]
  apply mod_add_cancel hv (Nat.mod_lt _ hv) (Nat.mod_lt _ hv) (c := (b + t) % v)
  have hbt : (b + t) % v < v := Nat.mod_lt (b + t) hv
  have hat : (a + t) % v < v := Nat.mod_lt (a + t) hv
  have hb : b % v < v := Nat.mod_lt b hv
  have hL : (((a + t) % v + v - (b + t) % v) % v + (b + t) % v) % v = (a + t) % v := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hat]
  have hR : ((a + v - b % v) % v + (b + t) % v) % v = (a + t) % v := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have hbdiv : b = v * (b / v) + b % v := (Nat.div_add_mod b v).symm
    have hstep : a + v - b % v + (b + t) = (a + t) + v * (b / v + 1) := by
      have : v * (b / v + 1) = v * (b / v) + v := Nat.mul_succ v (b / v)
      omega
    rw [hstep, Nat.add_mul_mod_self_left]
  rw [hL, hR]

theorem zsub_zneg (v a b : Nat) (hv : 0 < v) :
    zsub v (zneg v a) (zneg v b) = zsub v b a := by
  unfold zsub zneg
  rw [Nat.mod_mod]
  apply mod_add_cancel hv (Nat.mod_lt _ hv) (Nat.mod_lt _ hv) (c := a % v + b % v)
  have ha : a % v < v := Nat.mod_lt a hv
  have hb : b % v < v := Nat.mod_lt b hv
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have hL : ((v - a % v) % v + v - (v - b % v) % v + (a % v + b % v)) % v = (2 * (b % v)) % v := by
    by_cases ha0 : a % v = 0 <;> by_cases hb0 : b % v = 0
    · simp [ha0, hb0]
    · have hvb : (v - b % v) % v = v - b % v := Nat.mod_eq_of_lt (by omega)
      rw [ha0, hvb, Nat.sub_zero, Nat.mod_self]
      have : 0 + v - (v - b % v) + (0 + b % v) = 2 * (b % v) := by omega
      rw [this]
    · have hva : (v - a % v) % v = v - a % v := Nat.mod_eq_of_lt (by omega)
      rw [hb0, hva, Nat.sub_zero, Nat.mod_self]
      have : v - a % v + v - 0 + (a % v + 0) = 0 + v * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left]
    · have hva : (v - a % v) % v = v - a % v := Nat.mod_eq_of_lt (by omega)
      have hvb : (v - b % v) % v = v - b % v := Nat.mod_eq_of_lt (by omega)
      rw [hva, hvb]
      have : v - a % v + v - (v - b % v) + (a % v + b % v) = 2 * (b % v) + v * 1 := by omega
      rw [this, Nat.add_mul_mod_self_left]
  have hR : (b + v - a % v + (a % v + b % v)) % v = (2 * (b % v)) % v := by
    have hbdiv : b = v * (b / v) + b % v := (Nat.div_add_mod b v).symm
    have hmul : v * (b / v + 1) = v * (b / v) + v := Nat.mul_succ v (b / v)
    have : b + v - a % v + (a % v + b % v) = 2 * (b % v) + v * (b / v + 1) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hL, hR]

/-- Translation preserves `D`-gracefulness. -/
theorem graceful_translate {k : Nat} {v lam : Nat} {D : List Nat} {G : SGraph k} {f : Fin k → Nat}
    (hv : 0 < v) (hDlt : ∀ x ∈ D, x < v)
    (hf : IsGracefulLabeling v lam D G f) (t : Nat) :
    IsGracefulLabeling v lam (D.map (fun x => zadd v x t)) G (fun u => zadd v (f u) t) := by
  rcases hf with ⟨⟨hin, hinj⟩, hdiff⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u; exact List.mem_map.mpr ⟨f u, hin u, rfl⟩
  · intro u w heq
    have hfu : f u < v := hDlt (f u) (hin u)
    have hfw : f w < v := hDlt (f w) (hin w)
    exact hinj u w (mod_add_cancel hv hfu hfw heq)
  · intro d hd1 hdv
    have heq_cnt : graphDiffCount v G (fun u => zadd v (f u) t) d = graphDiffCount v G f d := by
      unfold graphDiffCount
      congr 1; funext p
      rw [zsub_zadd_right v (f p.1) (f p.2) t hv]
    rw [heq_cnt]
    exact hdiff d hd1 hdv

/-- Negation `x ↦ (v - x) mod v` preserves `D`-gracefulness (using symmetry of `G`). -/
theorem graceful_neg {k : Nat} {v lam : Nat} {D : List Nat} {G : SGraph k} {f : Fin k → Nat}
    (hv : 0 < v) (hDlt : ∀ x ∈ D, x < v)
    (hf : IsGracefulLabeling v lam D G f) :
    IsGracefulLabeling v lam (D.map (fun x => zneg v x)) G (fun u => zneg v (f u)) := by
  rcases hf with ⟨⟨hin, hinj⟩, hdiff⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u; exact List.mem_map.mpr ⟨f u, hin u, rfl⟩
  · intro u w heq
    have hfu : f u < v := hDlt (f u) (hin u)
    have hfw : f w < v := hDlt (f w) (hin w)
    have hEq : f u = f w := by
      dsimp only at heq
      unfold zneg at heq
      rw [Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfw] at heq
      by_cases hu0 : f u = 0 <;> by_cases hw0 : f w = 0
      · omega
      · rw [hu0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : v - f w < v)] at heq; omega
      · rw [hw0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : v - f u < v)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega : v - f u < v), Nat.mod_eq_of_lt (by omega : v - f w < v)] at heq
        omega
    exact hinj u w hEq
  · intro d hd1 hdv
    have hswap : ∀ p : Fin k × Fin k,
        (G.adj p.1 p.2 && (zsub v (zneg v (f p.1)) (zneg v (f p.2)) == d)) =
        (G.adj p.2 p.1 && (zsub v (f p.2) (f p.1) == d)) := by
      intro p
      rw [G.symm p.1 p.2, zsub_zneg v (f p.1) (f p.2) hv]
    have hnd1 : (allPairs k).Nodup := allPairs_nodup k
    have hnd2 : ((allPairs k).map Prod.swap).Nodup :=
      nodup_map_inj (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
        have := Prod.mk.inj h; exact Prod.ext this.2 this.1) hnd1
    have hperm : (allPairs k).Perm ((allPairs k).map Prod.swap) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun q =>
        ⟨fun _ => List.mem_map.mpr ⟨q.swap, mem_allPairs q.swap, Prod.swap_swap q⟩, fun _ => mem_allPairs q⟩)
    unfold graphDiffCount
    calc (allPairs k).countP (fun p => G.adj p.1 p.2 && (zsub v (zneg v (f p.1)) (zneg v (f p.2)) == d))
        = (allPairs k).countP (fun p => G.adj p.2 p.1 && (zsub v (f p.2) (f p.1) == d)) := by
            congr 1; funext p; exact hswap p
      _ = ((allPairs k).map Prod.swap).countP (fun p => G.adj p.1 p.2 && (zsub v (f p.1) (f p.2) == d)) := by
            rw [List.countP_map]; rfl
      _ = (allPairs k).countP (fun p => G.adj p.1 p.2 && (zsub v (f p.1) (f p.2) == d)) :=
            (hperm.symm.countP_eq _)
      _ = lam := hdiff d hd1 hdv

/-- If `D1` and `D2` contain the same elements, then `(D1, lam)`-gracefulness transfers. -/
theorem isDGraceful_of_subset {k : Nat} {v lam : Nat} {D1 D2 : List Nat} {G : SGraph k}
    (hsub : ∀ x ∈ D1, x ∈ D2) : IsDGraceful v lam D1 G → IsDGraceful v lam D2 G := by
  rintro ⟨f, ⟨hin, hinj⟩, hdiff⟩
  exact ⟨f, ⟨fun u => hsub (f u) (hin u), hinj⟩, hdiff⟩

/-! ### Singer q = 2 order `[v]_2 = 2^v - 1` is ALWAYS odd (outside Mella–Pasotti `v ≡ 2 mod 4`) -/

theorem singer_q2_odd (v : Nat) (hv : 1 ≤ v) : (2 ^ v - 1) % 2 = 1 := by
  cases v with
  | zero => omega
  | succ m =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega

theorem singer_q2_not_two_mod_four (v : Nat) (hv : 1 ≤ v) : (2 ^ v - 1) % 4 ≠ 2 := by
  have hodd := singer_q2_odd v hv
  omega

/-! ### Verified Pruned-Backtracking Decision Procedure (pure kernel, ZERO native_decide) -/

/-- Check if adding `val` at vertex `u` keeps all difference multiplicities ≤ `lam`
    against already-assigned earlier neighbors `w < u`. -/
def checkNewVertex {k : Nat} (v lam : Nat) (G : SGraph k)
    (assign : List Nat) (counts : List Nat) (u : Nat) (val : Nat) : Option (List Nat) :=
  let rec go (w : Nat) (cur : List Nat) : Option (List Nat) :=
    match w with
    | 0 => some cur
    | w' + 1 =>
      if hlt : u < k ∧ w' < k then
        if G.adj ⟨u, hlt.1⟩ ⟨w', hlt.2⟩ then
          let b := assign[w']?.getD 0
          let d1 := zsub v val b
          let d2 := zsub v b val
          let c1 := (cur[d1]?.getD 0) + 1
          if c1 > lam then none
          else
            let cur1 := cur.set d1 c1
            let c2 := (cur1[d2]?.getD 0) + 1
            if c2 > lam then none
            else go w' (cur1.set d2 c2)
        else go w' cur
      else go w' cur
  go u counts

/-- Fuel-indexed recursive core of the pruned backtracking search. -/
def searchBT {k : Nat} (v lam : Nat) (G : SGraph k) (firstCands : List Nat) :
    Nat → Nat → List Nat → List Nat → List Nat → Bool
  | 0, _, _, _, counts =>
    !((List.range (v - 1)).all (fun i => (counts[i + 1]?.getD 0) == lam))
  | fuel + 1, u, rem, assign, counts =>
    let cands := if u == 0 then firstCands else rem
    cands.all (fun val =>
      if rem.contains val then
        match checkNewVertex v lam G assign counts u val with
        | none => true
        | some counts' => searchBT v lam G firstCands fuel (u + 1) (rem.erase val) (assign ++ [val]) counts'
      else true)

/-- Exact pruned backtracking search over all injective maps `Fin k → D` with `f 0 ∈ firstCands`.
    Returns `true` iff NO `(D, lam)`-graceful labeling exists with `f 0 ∈ firstCands`. -/
def noGracefulBT {k : Nat} (v lam : Nat) (G : SGraph k) (D : List Nat) (firstCands : List Nat) : Bool :=
  searchBT v lam G firstCands D.length 0 D [] (List.replicate v 0)

/-- Exact partial difference count contributed by ordered adjacent pairs `(a, b)` with `a < u, b < u`. -/
def partialDiffCount {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat) (u d : Nat) : Nat :=
  (allPairs k).countP (fun p =>
    decide (p.1.val < u ∧ p.2.val < u) && G.adj p.1 p.2 && (zsub v (f p.1) (f p.2) == d))

private theorem partialDiffCount_zero {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat) (d : Nat) :
    partialDiffCount v G f 0 d = 0 := by
  unfold partialDiffCount
  rw [List.countP_eq_zero]
  intro p _; simp

private theorem partialDiffCount_full {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat) (d : Nat) :
    partialDiffCount v G f k d = graphDiffCount v G f d := by
  unfold partialDiffCount graphDiffCount
  congr 1; funext p
  simp [p.1.isLt, p.2.isLt]

/-- Number of ordered adjacent pairs among `(u, w)` and `(w, u)` with `w < limit` having difference `d`. -/
def stepEdgeContrib {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat) (u limit d : Nat) : Nat :=
  match limit with
  | 0 => 0
  | w' + 1 =>
    stepEdgeContrib v G f u w' d +
    if hlt : u < k ∧ w' < k then
      if G.adj ⟨u, hlt.1⟩ ⟨w', hlt.2⟩ then
        (if zsub v (f ⟨u, hlt.1⟩) (f ⟨w', hlt.2⟩) == d then 1 else 0) +
        (if zsub v (f ⟨w', hlt.2⟩) (f ⟨u, hlt.1⟩) == d then 1 else 0)
      else 0
    else 0

private theorem getD_set_eq (l : List Nat) (i j x : Nat) (hi : i < l.length) :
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

private theorem checkNewVertex_go_spec {k : Nat} (v lam : Nat) (G : SGraph k) (f : Fin k → Nat)
    (hv : 0 < v) (u : Nat) (hu : u < k)
    (assign : List Nat) (hassign : ∀ (w : Nat) (hw : w < u), assign[w]?.getD 0 = f ⟨w, Nat.lt_trans hw hu⟩)
    (limit : Nat) (hlim : limit ≤ u)
    (counts : List Nat) (hlen : counts.length = v)
    (hbound : ∀ d : Nat, d < v → counts[d]?.getD 0 + stepEdgeContrib v G f u limit d ≤ lam) :
    ∃ counts',
      checkNewVertex.go v lam G assign u (f ⟨u, hu⟩) limit counts = some counts' ∧
      counts'.length = v ∧
      (∀ d : Nat, d < v → counts'[d]?.getD 0 = counts[d]?.getD 0 + stepEdgeContrib v G f u limit d) := by
  induction limit generalizing counts with
  | zero =>
    exact ⟨counts, rfl, hlen, fun d _ => by simp [stepEdgeContrib]⟩
  | succ w' ih =>
    have hw'u : w' < u := Nat.lt_of_lt_of_le (Nat.lt_succ_self w') hlim
    have hw'k : w' < k := Nat.lt_trans hw'u hu
    have hlt : u < k ∧ w' < k := ⟨hu, hw'k⟩
    simp only [checkNewVertex.go, dite_eq_left hlt]
    by_cases hadj : G.adj ⟨u, hu⟩ ⟨w', hw'k⟩ = true
    · simp only [hadj, ↓reduceIte]
      have ha : assign[w']?.getD 0 = f ⟨w', hw'k⟩ := hassign w' hw'u
      rw [ha]
      let d1 := zsub v (f ⟨u, hu⟩) (f ⟨w', hw'k⟩)
      let d2 := zsub v (f ⟨w', hw'k⟩) (f ⟨u, hu⟩)
      have hd1v : d1 < v := Nat.mod_lt _ hv
      have hd2v : d2 < v := Nat.mod_lt _ hv
      have hc1_le : counts[d1]?.getD 0 + 1 ≤ lam := by
        have hb := hbound d1 hd1v
        simp only [stepEdgeContrib, dite_eq_left hlt, hadj, ↓reduceIte, beq_self_eq_true, d1] at hb
        dsimp only [d1]; omega
      have hc1_not_gt : ¬ (counts[d1]?.getD 0 + 1 > lam) := by omega
      rw [ite_eq_right hc1_not_gt]
      let cur1 := counts.set d1 (counts[d1]?.getD 0 + 1)
      have hlen1 : cur1.length = v := by simp [cur1, hlen]
      have hc2_le : cur1[d2]?.getD 0 + 1 ≤ lam := by
        have hb := hbound d2 hd2v
        simp only [stepEdgeContrib, dite_eq_left hlt, hadj, ↓reduceIte] at hb
        have hget := getD_set_eq counts d1 d2 (counts[d1]?.getD 0 + 1) (by omega)
        simp only [cur1]
        rw [hget]
        by_cases h12 : d1 = d2
        · have hb' : counts[d2]?.getD 0 + (stepEdgeContrib v G f u w' d2 + (1 + 1)) ≤ lam := by
            simpa [d1, d2, h12] using hb
          simp only [h12, beq_self_eq_true, ↓reduceIte]
          omega
        · have hb' : counts[d2]?.getD 0 + (stepEdgeContrib v G f u w' d2 + (0 + 1)) ≤ lam := by
            simpa [d1, d2, h12] using hb
          have h12b : (d1 == d2) = false := beq_false_of_ne h12
          simp only [h12b, Bool.false_eq_true, ↓reduceIte]
          omega
      have hc2_not_gt : ¬ (cur1[d2]?.getD 0 + 1 > lam) := by omega
      rw [ite_eq_right hc2_not_gt]
      let cur2 := cur1.set d2 (cur1[d2]?.getD 0 + 1)
      have hlen2 : cur2.length = v := by simp [cur2, hlen1]
      have hcur2_val : ∀ d : Nat, d < v →
          cur2[d]?.getD 0 = counts[d]?.getD 0 +
            (if d1 == d then 1 else 0) + (if d2 == d then 1 else 0) := by
        intro d hdv
        simp only [cur2]
        rw [getD_set_eq cur1 d2 d (cur1[d2]?.getD 0 + 1) (by omega)]
        simp only [cur1]
        rw [getD_set_eq counts d1 d (counts[d1]?.getD 0 + 1) (by omega)]
        rw [getD_set_eq counts d1 d2 (counts[d1]?.getD 0 + 1) (by omega)]
        by_cases h1 : d1 = d <;> by_cases h2 : d2 = d
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hbound' : ∀ d : Nat, d < v → cur2[d]?.getD 0 + stepEdgeContrib v G f u w' d ≤ lam := by
        intro d hdv
        rw [hcur2_val d hdv]
        have hb := hbound d hdv
        simp only [stepEdgeContrib, dite_eq_left hlt, hadj, ↓reduceIte] at hb
        dsimp only [d1, d2]; omega
      rcases ih (Nat.le_of_lt hw'u) cur2 hlen2 hbound' with ⟨counts', hgo, hlen', hval'⟩
      refine ⟨counts', hgo, hlen', fun d hdv => ?_⟩
      rw [hval' d hdv, hcur2_val d hdv]
      simp only [stepEdgeContrib, dite_eq_left hlt, hadj, ↓reduceIte]
      dsimp only [d1, d2]; omega
    · have hadjF : G.adj ⟨u, hu⟩ ⟨w', hw'k⟩ = false := Bool.eq_false_iff.mpr hadj
      simp only [hadjF, Bool.false_eq_true, ↓reduceIte]
      have hbound' : ∀ d : Nat, d < v → counts[d]?.getD 0 + stepEdgeContrib v G f u w' d ≤ lam := by
        intro d hdv
        have hb := hbound d hdv
        simp only [stepEdgeContrib, dite_eq_left hlt, hadjF, Bool.false_eq_true, ↓reduceIte] at hb
        omega
      rcases ih (Nat.le_of_lt hw'u) counts hlen hbound' with ⟨counts', hgo, hlen', hval'⟩
      refine ⟨counts', hgo, hlen', fun d hdv => ?_⟩
      rw [hval' d hdv]
      simp only [stepEdgeContrib, dite_eq_left hlt, hadjF, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem countP_decide_eq_single {k : Nat} (q : Fin k × Fin k) (cond : Fin k × Fin k → Bool) :
    (allPairs k).countP (fun p => decide (p = q) && cond p) = if cond q then 1 else 0 := by
  have hmem : q ∈ allPairs k := mem_allPairs q
  have hnd : (allPairs k).Nodup := allPairs_nodup k
  have haux : ∀ (L : List (Fin k × Fin k)), L.Nodup → q ∈ L →
      L.countP (fun p => decide (p = q) && cond p) = if cond q then 1 else 0 := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro hLnd hLm
      rw [List.nodup_cons] at hLnd
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hLm with rfl | htl
      · have hzero : tl.countP (fun p => decide (p = q) && cond p) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx; have hne : x ≠ q := fun h => hLnd.1 (h ▸ hx)
          simp [hne]
        rw [hzero]; cases cond q <;> simp
      · have hne : hd ≠ q := fun h => hLnd.1 (h ▸ htl)
        simp [hne, ih hLnd.2 htl]
  exact haux (allPairs k) hnd hmem

private theorem bool_split_and (a b c d : Bool) (h : c = (a || b)) :
    (c && d) = ((a && d) || (b && d)) := by
  subst h; cases a <;> cases b <;> cases d <;> rfl

private theorem bool_disj_and (a b d : Bool) (h : !(a && b) = true) :
    !((a && d) && (b && d)) = true := by
  cases a <;> cases b <;> cases d <;> simp_all

private theorem partialDiffCount_succ {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat)
    (u : Nat) (hu : u < k) (d : Nat) :
    partialDiffCount v G f (u + 1) d = partialDiffCount v G f u d + stepEdgeContrib v G f u u d := by
  let tailPred : Fin k × Fin k → Bool := fun p => G.adj p.1 p.2 && (zsub v (f p.1) (f p.2) == d)
  have hstep : ∀ lim : Nat, lim ≤ u →
      stepEdgeContrib v G f u lim d =
      (allPairs k).countP (fun p =>
        decide ((p.1.val = u ∧ p.2.val < lim) ∨ (p.1.val < lim ∧ p.2.val = u)) && tailPred p) := by
    intro lim hlim
    induction lim with
    | zero =>
      simp only [stepEdgeContrib]
      symm; rw [List.countP_eq_zero]; intro p _; simp
    | succ w' ih =>
      have hw'u : w' < u := Nat.lt_of_lt_of_le (Nat.lt_succ_self w') hlim
      have hw'k : w' < k := Nat.lt_trans hw'u hu
      have hlt : u < k ∧ w' < k := ⟨hu, hw'k⟩
      rw [stepEdgeContrib, ih (Nat.le_of_lt hw'u)]
      have hsplit : (allPairs k).countP (fun p =>
          decide ((p.1.val = u ∧ p.2.val < w') ∨ (p.1.val < w' ∧ p.2.val = u)) && tailPred p) +
        (allPairs k).countP (fun p =>
          decide ((p.1.val = u ∧ p.2.val = w') ∨ (p.1.val = w' ∧ p.2.val = u)) && tailPred p) =
        (allPairs k).countP (fun p =>
          decide ((p.1.val = u ∧ p.2.val < w' + 1) ∨ (p.1.val < w' + 1 ∧ p.2.val = u)) && tailPred p) := by
        apply countP_disjoint_add
        · intro p _
          apply bool_split_and
          by_cases h1 : (p.1.val = u ∧ p.2.val < w') ∨ (p.1.val < w' ∧ p.2.val = u) <;>
          by_cases h2 : (p.1.val = u ∧ p.2.val = w') ∨ (p.1.val = w' ∧ p.2.val = u)
          · exfalso; omega
          · have h3 : (p.1.val = u ∧ p.2.val < w' + 1) ∨ (p.1.val < w' + 1 ∧ p.2.val = u) := by omega
            simp [h1, h2, h3]
          · have h3 : (p.1.val = u ∧ p.2.val < w' + 1) ∨ (p.1.val < w' + 1 ∧ p.2.val = u) := by omega
            simp [h1, h2, h3]
          · have h3 : ¬((p.1.val = u ∧ p.2.val < w' + 1) ∨ (p.1.val < w' + 1 ∧ p.2.val = u)) := by omega
            simp [h1, h2, h3]
        · intro p _
          apply bool_disj_and
          by_cases h1 : (p.1.val = u ∧ p.2.val < w') ∨ (p.1.val < w' ∧ p.2.val = u)
          · have h2 : ¬((p.1.val = u ∧ p.2.val = w') ∨ (p.1.val = w' ∧ p.2.val = u)) := by omega
            simp [h1, h2]
          · simp [h1]
      rw [← hsplit]
      congr 1
      have htwo : (allPairs k).countP (fun p =>
          decide ((p.1.val = u ∧ p.2.val = w') ∨ (p.1.val = w' ∧ p.2.val = u)) && tailPred p) =
        (allPairs k).countP (fun p => decide (p = (⟨u, hu⟩, ⟨w', hw'k⟩)) && tailPred p) +
        (allPairs k).countP (fun p => decide (p = (⟨w', hw'k⟩, ⟨u, hu⟩)) && tailPred p) := by
        symm; apply countP_disjoint_add
        · intro ⟨a, b⟩ _
          apply bool_split_and
          have heq1 : (a, b) = (⟨u, hu⟩, ⟨w', hw'k⟩) ↔ (a.val = u ∧ b.val = w') := by
            constructor
            · intro h; cases h; exact ⟨rfl, rfl⟩
            · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          have heq2 : (a, b) = (⟨w', hw'k⟩, ⟨u, hu⟩) ↔ (a.val = w' ∧ b.val = u) := by
            constructor
            · intro h; cases h; exact ⟨rfl, rfl⟩
            · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          by_cases c1 : a.val = u ∧ b.val = w' <;> by_cases c2 : a.val = w' ∧ b.val = u
          · omega
          · have h1 : (a, b) = (⟨u, hu⟩, ⟨w', hw'k⟩) := heq1.mpr c1
            simp [h1, c1]
          · have h2 : (a, b) = (⟨w', hw'k⟩, ⟨u, hu⟩) := heq2.mpr c2
            simp [h2, c2]
          · have h1 : (a, b) ≠ (⟨u, hu⟩, ⟨w', hw'k⟩) := fun h => c1 (heq1.mp h)
            have h2 : (a, b) ≠ (⟨w', hw'k⟩, ⟨u, hu⟩) := fun h => c2 (heq2.mp h)
            simp [h1, h2, c1, c2]
        · intro ⟨a, b⟩ _
          apply bool_disj_and
          by_cases c1 : (a, b) = (⟨u, hu⟩, ⟨w', hw'k⟩)
          · simp [c1]; omega
          · simp [c1]
      rw [htwo, countP_decide_eq_single, countP_decide_eq_single]
      split
      · simp only [tailPred, G.symm ⟨w', hw'k⟩ ⟨u, hu⟩]
        by_cases hadj : G.adj ⟨u, hu⟩ ⟨w', hw'k⟩ = true <;> simp [hadj]
      · contradiction
  rw [hstep u (Nat.le_refl u)]
  unfold partialDiffCount
  simp only [Bool.and_assoc]
  symm
  apply countP_disjoint_add
  · intro p _
    by_cases huu : p.1.val = u ∧ p.2.val = u
    · have heq : p.1 = p.2 := Fin.ext (huu.1.trans huu.2.symm)
      have hL : (G.adj p.1 p.2) = false := by rw [heq]; exact G.loopless p.2
      simp [tailPred, hL]
    · apply bool_split_and
      by_cases h1 : p.1.val < u ∧ p.2.val < u <;>
      by_cases h2 : (p.1.val = u ∧ p.2.val < u) ∨ (p.1.val < u ∧ p.2.val = u)
      · exfalso; omega
      · have h3 : p.1.val < u + 1 ∧ p.2.val < u + 1 := by omega
        simp [h1, h3]
      · have h3 : p.1.val < u + 1 ∧ p.2.val < u + 1 := by omega
        simp [h2, h3]
      · have h3 : ¬(p.1.val < u + 1 ∧ p.2.val < u + 1) := by omega
        simp [h1, h2, h3]
  · intro p _
    apply bool_disj_and
    by_cases h1 : p.1.val < u ∧ p.2.val < u
    · simp [h1]; omega
    · simp [h1]

private theorem partialDiffCount_mono {k : Nat} (v : Nat) (G : SGraph k) (f : Fin k → Nat)
    (u1 u2 d : Nat) (h : u1 ≤ u2) :
    partialDiffCount v G f u1 d ≤ partialDiffCount v G f u2 d := by
  unfold partialDiffCount
  have hle : ∀ (L : List (Fin k × Fin k)) (p q : Fin k × Fin k → Bool),
      (∀ x ∈ L, p x = true → q x = true) → L.countP p ≤ L.countP q := by
    intro L p q himp
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons]
      have ht := ih (fun x hx => himp x (List.Mem.tail a hx))
      cases hp : p a
      · simp; omega
      · have hq := himp a (List.Mem.head t) hp
        simp [hq]; omega
  apply hle
  intro p _ hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact ⟨⟨⟨Nat.lt_of_lt_of_le hp.1.1.1 h, Nat.lt_of_lt_of_le hp.1.1.2 h⟩, hp.1.2⟩, hp.2⟩

private theorem zsub_ne_zero_of_ne_lt {v a b : Nat} (ha : a < v) (hb : b < v) (hne : a ≠ b) :
    zsub v a b ≠ 0 := by
  unfold zsub
  rw [Nat.mod_eq_of_lt hb]
  intro h0
  by_cases hlt : a < b
  · have : a + v - b < v := by omega
    rw [Nat.mod_eq_of_lt this] at h0; omega
  · have : a + v - b = (a - b) + v := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - b < v)] at h0
    omega

private theorem partialDiffCount_zero_diff {k : Nat} {v : Nat} {G : SGraph k} {f : Fin k → Nat}
    (hlt : ∀ u : Fin k, f u < v) (hinj : ∀ u w : Fin k, f u = f w → u = w) (u : Nat) :
    partialDiffCount v G f u 0 = 0 := by
  unfold partialDiffCount
  rw [List.countP_eq_zero]
  intro ⟨a, b⟩ _
  simp only [Bool.and_eq_true, beq_iff_eq]
  rintro ⟨⟨_, hadj⟩, hz⟩
  have hab : a ≠ b := by
    intro heq; subst heq; rw [G.loopless] at hadj; cases hadj
  exact zsub_ne_zero_of_ne_lt (hlt a) (hlt b) (fun h => hab (hinj a b h)) hz

/-- **SOUNDNESS THEOREM FOR `noGracefulBT`:**
    If `noGracefulBT v lam G D firstCands = true`, then NO graceful `(D, lam)`-labeling `f` of `G`
    exists with `f 0 ∈ firstCands`.
    Certifies exhaustive non-existence strictly inside the Lean 4 kernel (no `native_decide`). -/
theorem noGracefulBT_sound {k : Nat} {v lam : Nat} {G : SGraph k} {D firstCands : List Nat}
    (hv : 0 < v) (hk : 0 < k) (hDlen : D.length = k) (hDnodup : D.Nodup)
    (hDlt : ∀ x ∈ D, x < v)
    (hbt : noGracefulBT v lam G D firstCands = true) :
    ∀ f : Fin k → Nat, f ⟨0, hk⟩ ∈ firstCands → ¬ IsGracefulLabeling v lam D G f := by
  intro f hf0 hgr
  rcases hgr with ⟨⟨hin, hinj⟩, hdiff⟩
  have hflt : ∀ u : Fin k, f u < v := fun u => hDlt (f u) (hin u)
  have hle_lam : ∀ (u d : Nat), u ≤ k → d < v → partialDiffCount v G f u d ≤ lam := by
    intro u d hu hdv
    by_cases hd0 : d = 0
    · subst hd0; rw [partialDiffCount_zero_diff hflt hinj u]; exact Nat.zero_le _
    · have hd1 : 1 ≤ d := by omega
      calc partialDiffCount v G f u d
          ≤ partialDiffCount v G f k d := partialDiffCount_mono v G f u k d hu
        _ = graphDiffCount v G f d := partialDiffCount_full v G f d
        _ = lam := hdiff d hd1 hdv
  have hmain : ∀ (m : Nat) (u : Nat) (rem assign counts : List Nat),
      rem.length = m →
      (hum : u + m = k) →
      rem.Nodup →
      (∀ (j : Nat) (hj : j < k), u ≤ j → f ⟨j, hj⟩ ∈ rem) →
      (∀ (w : Nat) (hw : w < u), assign[w]?.getD 0 = f ⟨w, by omega⟩) →
      assign.length = u →
      counts.length = v →
      (∀ d : Nat, d < v → counts[d]?.getD 0 = partialDiffCount v G f u d) →
      searchBT v lam G firstCands m u rem assign counts = true →
      False := by
    intro m
    induction m with
    | zero =>
      intro u rem assign counts _ hum _ _ _ _ _ hcnt hsearch
      have huk : u = k := by omega
      subst huk
      simp only [searchBT, Bool.not_eq_true'] at hsearch
      have hall : (List.range (v - 1)).all (fun i => (counts[i + 1]?.getD 0) == lam) = true := by
        rw [List.all_eq_true]
        intro i hi
        have hilt : i < v - 1 := List.mem_range.mp hi
        have hd1 : 1 ≤ i + 1 := by omega
        have hdv : i + 1 < v := by omega
        rw [beq_iff_eq, hcnt (i + 1) hdv, partialDiffCount_full, hdiff (i + 1) hd1 hdv]
      rw [hall] at hsearch
      cases hsearch
    | succ m' ih =>
      intro u rem assign counts hmlen hum hnd hrem hassign halen hclen hcnt hsearch
      have hu : u < k := by omega
      have hfu_mem : f ⟨u, hu⟩ ∈ rem := hrem u hu (Nat.le_refl u)
      simp only [searchBT] at hsearch
      rw [List.all_eq_true] at hsearch
      have hfu_in_cands : f ⟨u, hu⟩ ∈ (if (u == 0) = true then firstCands else rem) := by
        by_cases hu0 : u = 0
        · subst hu0; simp [hf0]
        · simp [beq_false_of_ne hu0, hfu_mem]
      have hstep := hsearch (f ⟨u, hu⟩) hfu_in_cands
      have hcontains : rem.contains (f ⟨u, hu⟩) = true := List.contains_iff_mem.mpr hfu_mem
      simp only [hcontains, ↓reduceIte] at hstep
      have hbound : ∀ d : Nat, d < v → counts[d]?.getD 0 + stepEdgeContrib v G f u u d ≤ lam := by
        intro d hdv
        rw [hcnt d hdv, ← partialDiffCount_succ v G f u hu d]
        exact hle_lam (u + 1) d (by omega) hdv
      rcases checkNewVertex_go_spec v lam G f hv u hu assign hassign u (Nat.le_refl u) counts hclen hbound
        with ⟨counts', hgo, hclen', hcnt'⟩
      have hchk : checkNewVertex v lam G assign counts u (f ⟨u, hu⟩) = some counts' := hgo
      rw [hchk] at hstep
      have herase_len : (rem.erase (f ⟨u, hu⟩)).length = m' := by
        have := List.length_erase_of_mem hfu_mem
        omega
      have herase_rem : ∀ (j : Nat) (hj : j < k), u + 1 ≤ j → f ⟨j, hj⟩ ∈ rem.erase (f ⟨u, hu⟩) := by
        intro j hj hju
        have hne : f ⟨j, hj⟩ ≠ f ⟨u, hu⟩ := by
          intro heq
          have := hinj ⟨j, hj⟩ ⟨u, hu⟩ heq
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        exact (List.mem_erase_of_ne hne).mpr (hrem j hj (by omega))
      have hassign' : ∀ (w : Nat) (hw : w < u + 1),
          (assign ++ [f ⟨u, hu⟩])[w]?.getD 0 = f ⟨w, by omega⟩ := by
        intro w hw
        by_cases hwu : w < u
        · have hlt_a : w < assign.length := by omega
          rw [List.getElem?_append_left hlt_a]
          exact hassign w hwu
        · have hweq : w = u := by omega
          subst hweq
          have hge_a : assign.length ≤ w := by omega
          rw [List.getElem?_append_right hge_a]
          have hsub : w - assign.length = 0 := by omega
          simp [hsub]
      have halen' : (assign ++ [f ⟨u, hu⟩]).length = u + 1 := by simp [halen]
      have hcnt_next : ∀ d : Nat, d < v → counts'[d]?.getD 0 = partialDiffCount v G f (u + 1) d := by
        intro d hdv
        rw [hcnt' d hdv, hcnt d hdv, partialDiffCount_succ v G f u hu d]
      exact ih (u + 1) (rem.erase (f ⟨u, hu⟩)) (assign ++ [f ⟨u, hu⟩]) counts'
        herase_len (by omega) (hnd.erase _) herase_rem hassign' halen' hclen' hcnt_next hstep
  have hbt' : searchBT v lam G firstCands k 0 D [] (List.replicate v 0) = true := by
    unfold noGracefulBT at hbt
    rwa [hDlen] at hbt
  exact hmain k 0 D [] (List.replicate v 0) hDlen (by omega) hDnodup
    (fun j hj _ => hin ⟨j, hj⟩)
    (fun w hw => absurd hw (Nat.not_lt_zero w))
    rfl
    (by simp)
    (fun d hdv => by
      rw [partialDiffCount_zero]
      have hdlt : d < (List.replicate v 0).length := by simp [hdv]
      rw [List.getElem?_eq_getElem hdlt]
      simp)
    hbt'

end SingerGraceful
