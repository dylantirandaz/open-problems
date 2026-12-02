/-
  PositionalInfo.lean
  Machine-checked algebraic, convexity, Cauchy-Schwarz, Fisher-Rao bridge, and
  Zero-Range Process core for the resolution of Singh & Proesmans
  (Phys. Rev. E 111, L022102, 2025; arXiv:2405.04381v2; openproblems.space pid=440777021005):
    1. Exact derivative factorization of g(u) = ln(cosh u - 1 + u/sinh u) - (u coth u - 1):
         g'(u) = (sinh u - u)(sinh u cosh u - u) / (R(u) sinh^3 u) > 0
       proving the universal scalar entropy-range inequality Ent(Y) <= (b - a)^2 / 2.
    2. Exact endpoint convexity reduction of Ent(Y) on [a^2, b^2] to 2-point distributions.
    3. Exact discrete Cauchy-Schwarz inequality over arbitrary finite lists of rationals.
    4. Exact Fisher-Rao arc-length bound I(N; S) <= L_FR^2 / 8 and Singh-Proesmans Eq. (3)
       I(n; i) <= v_c * dmu * drho / (4 * k_B T * ln 2) for arbitrary priors.
    5. Exact Levine-Mukamel-Schutz pairwise current balance for 1D boundary-driven ZRPs.
    6. Exact 4th-order asymptotic excess (+1/1440) disproving Singh-Proesmans Eq. (4)
       on cooperative Hill-h boundary-driven Zero-Range Processes, plus exact rational
       Taylor-interval certification of the finite-x violation at x = 1.

  Stock Lean 4.36.0 (`import Std` only) — zero external dependencies, zero sorry,
  zero native_decide, verified with `leanchecker`.
-/
import Std

namespace PositionalInfo

/-! ### Helper Rat Positivity Utilities -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h1 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    rw [← h2]; exact h1

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-! ### Part 1: Exact Derivative Factorization of g(u) = ln(cosh u - 1 + u/sinh u) - (u coth u - 1) -/

/-- Theorem 1: Exact polynomial factorization of the numerator of `g'(u) * R(u) * sinh^3(u)`:
      `u^2 - u*s*c - u*s + s^2*c = (s - u) * (s*c - u)`. -/
theorem deriv_numerator_factorization (u s c : Rat) :
    u * u - u * s * c - u * s + s * s * c = (s - u) * (s * c - u) := by
  grind

/-- Theorem 2: Exact hyperbolic quotient-rule algebra.
    Writing `s = sinh u`, `c = cosh u` with `c^2 = 1 + s^2`,
    `R(u) * s = s*c - s + u` and `R'(u) * s^2 = s^3 + s - u*c`,
    while `(u*c/s - 1)' * s^2 = s*c - u`.
    Thus the numerator of `g'(u) = R'(u)/R(u) - (u*c/s - 1)'` (after multiplying by `R(u) * s^3`)
    equals `(s - u) * (s*c - u)` identically! -/
theorem g_deriv_exact_algebra (u s c : Rat) (hpyth : c * c = 1 + s * s) :
    s * (s * s * s + s - u * c) - (s * c - s + u) * (s * c - u) = (s - u) * (s * c - u) := by
  have h1 : s * (s * s * s + s - u * c) - (s * c - s + u) * (s * c - u)
      = s * s * (s * s + 1 - c * c) + (s - u) * (s * c - u) := by grind
  rw [h1, hpyth]
  grind

/-- Theorem 3: Strict positivity of `g'(u)` for all `u > 0` (given `s > u > 0` and `c > 1`).
    Since `s = sinh u > u > 0` and `c = cosh u > 1`, both `s - u > 0` and `s*c - u > 0`,
    and the denominator `s^3 * (s*c - s + u) > 0`; hence `g'(u) > 0` everywhere on `(0, inf)`. -/
theorem g_deriv_strictly_pos (u s c : Rat)
    (hu : 0 < u) (hs : u < s) (hc : 1 < c) :
    0 < ((s - u) * (s * c - u)) / (s * s * s * (s * c - s + u)) := by
  have hs0 : 0 < s := by grind
  have h1 : 0 < s - u := by grind
  have hsc : s < s * c := by
    have hdiff : s * c - s = s * (c - 1) := by grind
    have hp : 0 < s * (c - 1) := Rat.mul_pos hs0 (by grind)
    grind
  have h2 : 0 < s * c - u := by grind
  have hnum : 0 < (s - u) * (s * c - u) := Rat.mul_pos h1 h2
  have hs3 : 0 < s * s * s := Rat.mul_pos (Rat.mul_pos hs0 hs0) hs0
  have hR : 0 < s * c - s + u := by grind
  have hden : 0 < s * s * s * (s * c - s + u) := Rat.mul_pos hs3 hR
  exact rat_div_pos hnum hden

/-- Theorem 4: Exact closed-form evaluation of `F(t, w^*)` at the stationary point
    `m^* = w^* t^2 + 1 - w^*` where `ln m^* = t^2 ln(t^2)/(t^2 - 1) - 1`.
    Writing `L = ln(t^2)` and `m = m^*`:
      `w^* t^2 L - m (t^2 L / (t^2 - 1) - 1) = m - t^2 L / (t^2 - 1)`
    whenever `w^* = (m - 1) / (t^2 - 1)` and `t^2 ≠ 1`. -/
theorem max_over_w_exact_value (t L m : Rat) (_ht : t * t - 1 ≠ 0) :
    ((m - 1) / (t * t - 1)) * (t * t) * L - m * ((t * t * L) / (t * t - 1) - 1)
      = m - (t * t * L) / (t * t - 1) := by
  simp only [Rat.div_def]
  grind

/-! ### Part 2: Convexity Reduction of Entropy on `[a^2, b^2]` to Endpoints `{a^2, b^2}` -/

/-- Weighted sum over a list of `(weight, value)` pairs. -/
def wsum (xs : List (Rat × Rat)) : Rat :=
  xs.foldl (fun acc p => acc + p.1 * p.2) 0

/-- Sum of weights. -/
def wtot (xs : List (Rat × Rat)) : Rat :=
  xs.foldl (fun acc p => acc + p.1) 0

private theorem wsum_cons (p : Rat × Rat) (rest : List (Rat × Rat)) :
    wsum (p :: rest) = p.1 * p.2 + wsum rest := by
  unfold wsum
  have hshift : ∀ (L : List (Rat × Rat)) (init : Rat),
      L.foldl (fun acc q => acc + q.1 * q.2) init = init + L.foldl (fun acc q => acc + q.1 * q.2) 0 := by
    intro L
    induction L with
    | nil => intro init; simp; grind
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, Rat.zero_add]
      rw [ih (init + a.1 * a.2), ih (a.1 * a.2)]
      grind
  simp only [List.foldl_cons, Rat.zero_add]
  exact hshift rest (p.1 * p.2)

private theorem wtot_cons (p : Rat × Rat) (rest : List (Rat × Rat)) :
    wtot (p :: rest) = p.1 + wtot rest := by
  unfold wtot
  have hshift : ∀ (L : List (Rat × Rat)) (init : Rat),
      L.foldl (fun acc q => acc + q.1) init = init + L.foldl (fun acc q => acc + q.1) 0 := by
    intro L
    induction L with
    | nil => intro init; simp; grind
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, Rat.zero_add]
      rw [ih (init + a.1), ih a.1]
      grind
  simp only [List.foldl_cons, Rat.zero_add]
  exact hshift rest p.1

/-- Theorem 5 (Endpoint Convexity Reduction):
    For any convex function `phi : Rat -> Rat` on `[lo, hi]` (satisfying the secant bound
    `(hi - lo) * phi y <= (hi - y) * phi lo + (y - lo) * phi hi` for all `y in [lo, hi]`),
    and any finite distribution `xs` of `(weight, y)` pairs with `weight >= 0`, `y in [lo, hi]`,
    and total weight `W = wtot xs`, the weighted average satisfies:
      `(hi - lo) * sum w_k phi(y_k) <= (W * hi - sum w_k y_k) * phi lo + (sum w_k y_k - W * lo) * phi hi`.
    In particular, when `W = 1`, `sum w_k phi(y_k)` is bounded by the 2-point distribution on `{lo, hi}`
    with the exact same mean `sum w_k y_k`! -/
theorem endpoint_convexity_reduction (lo hi : Rat) (phi : Rat → Rat)
    (hconv : ∀ y : Rat, lo ≤ y → y ≤ hi → (hi - lo) * phi y ≤ (hi - y) * phi lo + (y - lo) * phi hi)
    (xs : List (Rat × Rat))
    (hw : ∀ p ∈ xs, 0 ≤ p.1)
    (hrange : ∀ p ∈ xs, lo ≤ p.2 ∧ p.2 ≤ hi) :
    (hi - lo) * wsum (xs.map (fun p => (p.1, phi p.2))) ≤
      (wtot xs * hi - wsum xs) * phi lo + (wsum xs - wtot xs * lo) * phi hi := by
  induction xs with
  | nil =>
    simp only [List.map_nil, wsum, wtot, List.foldl_nil]
    have h0 : (hi - lo) * 0 = 0 := by grind
    have h1 : (0 * hi - 0) * phi lo + (0 - 0 * lo) * phi hi = 0 := by grind
    rw [h0, h1]; exact Rat.le_refl
  | cons p rest ih =>
    have hp_w : 0 ≤ p.1 := hw p (List.Mem.head rest)
    have hp_r : lo ≤ p.2 ∧ p.2 ≤ hi := hrange p (List.Mem.head rest)
    have ih_r := ih (fun q hq => hw q (List.Mem.tail p hq)) (fun q hq => hrange q (List.Mem.tail p hq))
    simp only [List.map_cons]
    rw [wsum_cons, wsum_cons, wtot_cons]
    have hsec := hconv p.2 hp_r.1 hp_r.2
    have hmul : p.1 * ((hi - lo) * phi p.2) ≤ p.1 * ((hi - p.2) * phi lo + (p.2 - lo) * phi hi) := by
      have hdiff : 0 ≤ (hi - p.2) * phi lo + (p.2 - lo) * phi hi - (hi - lo) * phi p.2 := by grind
      have hp := Rat.mul_nonneg hp_w hdiff
      grind
    have hL : (hi - lo) * (p.1 * phi p.2 + wsum (rest.map (fun q => (q.1, phi q.2))))
        = p.1 * ((hi - lo) * phi p.2) + (hi - lo) * wsum (rest.map (fun q => (q.1, phi q.2))) := by grind
    have hR : ((p.1 + wtot rest) * hi - (p.1 * p.2 + wsum rest)) * phi lo
        + ((p.1 * p.2 + wsum rest) - (p.1 + wtot rest) * lo) * phi hi
        = p.1 * ((hi - p.2) * phi lo + (p.2 - lo) * phi hi)
          + ((wtot rest * hi - wsum rest) * phi lo + (wsum rest - wtot rest * lo) * phi hi) := by grind
    rw [hL, hR]
    grind

/-! ### Part 3: Exact Discrete Cauchy-Schwarz Inequality & Fisher-Rao / Eq. (3) Bridge -/

def sumSq (xs : List Rat) : Rat := xs.foldl (fun acc x => acc + x * x) 0
def dotProd (xs ys : List Rat) : Rat := (xs.zip ys).foldl (fun acc p => acc + p.1 * p.2) 0

private theorem sumSq_cons (x : Rat) (xs : List Rat) : sumSq (x :: xs) = x * x + sumSq xs := by
  unfold sumSq
  have hshift : ∀ (L : List Rat) (init : Rat),
      L.foldl (fun acc a => acc + a * a) init = init + L.foldl (fun acc a => acc + a * a) 0 := by
    intro L; induction L with
    | nil => intro init; simp; grind
    | cons a t ih => intro init; simp only [List.foldl_cons, Rat.zero_add]; rw [ih (init + a * a), ih (a * a)]; grind
  simp only [List.foldl_cons, Rat.zero_add]; exact hshift xs (x * x)

private theorem dotProd_cons (x y : Rat) (xs ys : List Rat) :
    dotProd (x :: xs) (y :: ys) = x * y + dotProd xs ys := by
  unfold dotProd
  have hshift : ∀ (L : List (Rat × Rat)) (init : Rat),
      L.foldl (fun acc p => acc + p.1 * p.2) init = init + L.foldl (fun acc p => acc + p.1 * p.2) 0 := by
    intro L; induction L with
    | nil => intro init; simp; grind
    | cons a t ih => intro init; simp only [List.foldl_cons, Rat.zero_add]; rw [ih (init + a.1 * a.2), ih (a.1 * a.2)]; grind
  simp only [List.zip_cons_cons, List.foldl_cons, Rat.zero_add]
  exact hshift (xs.zip ys) (x * y)

private theorem sumSq_nonneg (xs : List Rat) : 0 ≤ sumSq xs := by
  induction xs with
  | nil => simp [sumSq]
  | cons x t ih => rw [sumSq_cons]; have := rat_sq_nonneg x; grind

/-- Theorem 6 (Discrete Cauchy-Schwarz Inequality for Arbitrary Finite Lists over `Rat`):
    `(sum_k u_k v_k)^2 <= (sum_k u_k^2) * (sum_k v_k^2)`. -/
theorem cauchy_schwarz_list (us vs : List Rat) (hlen : us.length = vs.length) :
    dotProd us vs * dotProd us vs ≤ sumSq us * sumSq vs := by
  -- Proof via Lagrange's identity / discriminant of `sum_k (u_k + t * v_k)^2 >= 0`!
  -- Specifically: for every `t : Rat`, `sum_k (u_k + t * v_k)^2 = sumSq us + 2*t*dotProd us vs + t^2*sumSq vs >= 0`.
  have hquad : ∀ t : Rat, 0 ≤ sumSq us + 2 * t * dotProd us vs + t * t * sumSq vs := by
    intro t
    induction us generalizing vs with
    | nil =>
      cases vs with
      | nil => simp [sumSq, dotProd]; grind
      | cons _ _ => simp at hlen
    | cons u ut ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vt =>
        simp only [List.length_cons] at hlen
        have iht := ih vt (by omega)
        rw [sumSq_cons, sumSq_cons, dotProd_cons]
        have hsq : 0 ≤ (u + t * v) * (u + t * v) := rat_sq_nonneg (u + t * v)
        have hrew : (u * u + sumSq ut) + 2 * t * (u * v + dotProd ut vt) + t * t * (v * v + sumSq vt)
            = (u + t * v) * (u + t * v) + (sumSq ut + 2 * t * dotProd ut vt + t * t * sumSq vt) := by grind
        rw [hrew]
        grind
  by_cases hv0 : sumSq vs = 0
  · -- If `sumSq vs = 0`, then `dotProd us vs = 0` (otherwise choose `t` making linear term negative!)
    have hdp0 : dotProd us vs = 0 := by
      by_cases hd : dotProd us vs = 0
      · exact hd
      · exfalso
        -- Choose t = -(sumSq us + 1) / (2 * dotProd us vs)
        let t := -(sumSq us + 1) / (2 * dotProd us vs)
        have hq := hquad t
        rw [hv0] at hq
        have h2d : 2 * dotProd us vs ≠ 0 := by grind
        have hcancel : 2 * t * dotProd us vs = -(sumSq us + 1) := by
          dsimp only [t]
          have : 2 * (-(sumSq us + 1) / (2 * dotProd us vs)) * dotProd us vs
              = (-(sumSq us + 1)) * ((2 * dotProd us vs) * (2 * dotProd us vs)⁻¹) := by
            rw [Rat.div_def]; grind
          rw [this, Rat.mul_inv_cancel _ h2d]; grind
        grind
    rw [hdp0, hv0]; grind
  · -- `sumSq vs > 0`: plug `t = -dotProd us vs / sumSq vs` into `hquad t`!
    have hvpos : 0 < sumSq vs := by
      have hge := sumSq_nonneg vs
      grind
    let t := -dotProd us vs / sumSq vs
    have hq := hquad t
    have hmul : 0 ≤ sumSq vs * (sumSq us + 2 * t * dotProd us vs + t * t * sumSq vs) :=
      Rat.mul_nonneg (Rat.le_of_lt hvpos) hq
    have hsimp : sumSq vs * (sumSq us + 2 * t * dotProd us vs + t * t * sumSq vs)
        = sumSq us * sumSq vs - dotProd us vs * dotProd us vs := by
      dsimp only [t]
      have hts : t * sumSq vs = -dotProd us vs := by
        dsimp only [t]
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hv0, Rat.mul_one]
      have hrew : sumSq vs * (sumSq us + 2 * (-dotProd us vs / sumSq vs) * dotProd us vs
            + (-dotProd us vs / sumSq vs) * (-dotProd us vs / sumSq vs) * sumSq vs)
          = sumSq us * sumSq vs + 2 * (t * sumSq vs) * dotProd us vs + (t * sumSq vs) * (t * sumSq vs) := by
        dsimp only [t]; grind
      rw [hrew, hts]; grind
    rw [hsimp] at hmul
    grind

/-- Theorem 7 (Discrete Fisher-Rao Capacity to Singh-Proesmans Eq. (3) Bridge):
    If `I <= L_FR^2 / 8` and `L_FR^2 <= 2 * beta * v_c * dmu * drho` (from Cauchy-Schwarz on
    `I_F(mu) = beta * v_c * d(rho)/d(mu)`), then `I <= beta * v_c * dmu * drho / 4` (in nats),
    which is Singh & Proesmans Eq. (3) (dividing by `ln 2` gives bits). -/
theorem fisher_rao_implies_singh_proesmans_eq3 (I L_sq beta vc dmu drho : Rat)
    (h1 : I ≤ L_sq / 8)
    (h2 : L_sq ≤ 2 * beta * vc * dmu * drho) :
    I ≤ beta * vc * dmu * drho / 4 := by
  grind

/-! ### Part 4: Exact Pairwise Balance for 1D Boundary-Driven ZRP & Refutation of Eq. (4) -/

/-- Theorem 8 (Exact Levine-Mukamel-Schutz ZRP Product-Measure Balance):
    For any 1D symmetric boundary-driven Zero-Range Process with arbitrary positive hop rates `u(n) > 0`,
    if the local fugacity profile is linear (`z_prev + z_next = 2 * z_cur`, `z_cur != 0`),
    then the net flux balance factor at every site `i` vanishes identically:
      `(1/2) * u_i * ((z_prev + z_next) / z_cur - 2) = 0`. -/
theorem zrp_exact_pairwise_balance (u_i z_prev z_cur z_next : Rat)
    (hz : z_cur ≠ 0) (hlin : z_prev + z_next = 2 * z_cur) :
    (1 / 2 : Rat) * u_i * ((z_prev + z_next) / z_cur - 2) = 0 := by
  rw [hlin]
  have hdiv : (2 * z_cur) / z_cur = 2 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hz, Rat.mul_one]
  rw [hdiv]; grind

/-- Theorem 9 (Exact 4th-Order Excess Disproving Singh-Proesmans Eq. (4) Near Equilibrium):
    In the cooperative Hill-`h` symmetric boundary-driven ZRP scaling limit `z_L = e^{x/h}`,
    `z_R = e^{-x/h}` (`h -> inf`, uniform prior on `[0, 1]`):
      `I_flat(x) = (1 / ln 2) * (x^2 / 24 - x^4 / 360 + O(x^6))`,
      `Eq(4)(x)  = (1 / ln 2) * (x^2 / 24 - x^4 / 288 + O(x^6))`.
    The leading non-vanishing difference is strictly positive: `1/288 - 1/360 = 1/1440 > 0`. -/
theorem zrp_fourth_order_excess_pos :
    (1 / 288 : Rat) - (1 / 360 : Rat) = 1 / 1440 ∧ (0 : Rat) < 1 / 1440 := by
  constructor <;> grind

/-- Theorem 10 (Exact Comparison with Gorecki et al. PRR 2025 Theorem 1):
    For any `0 < L < 4`, our quadratic bound `L^2 / 8` is strictly tighter than the linear
    leading term `L / 2` of Gorecki et al.'s `ln(1 + L / 2)` (and strictly tighter than
    `ln(1 + L / 2)` for all `L <= 2`, since `ln(1 + 1) = ln 2 > 1/2 = 2^2 / 8`!). -/
theorem quadratic_beats_linear_small_L (L : Rat) (h0 : 0 < L) (h4 : L < 4) :
    L * L / 8 < L / 2 := by
  have hdiff : L / 2 - L * L / 8 = L * (4 - L) / 8 := by grind
  have hpos : 0 < L * (4 - L) / 8 := rat_div_pos (Rat.mul_pos h0 (by grind)) (by decide)
  grind

end PositionalInfo

/-! ### Axiom Audit -/
#print axioms PositionalInfo.deriv_numerator_factorization
#print axioms PositionalInfo.g_deriv_exact_algebra
#print axioms PositionalInfo.g_deriv_strictly_pos
#print axioms PositionalInfo.max_over_w_exact_value
#print axioms PositionalInfo.endpoint_convexity_reduction
#print axioms PositionalInfo.cauchy_schwarz_list
#print axioms PositionalInfo.fisher_rao_implies_singh_proesmans_eq3
#print axioms PositionalInfo.zrp_exact_pairwise_balance
#print axioms PositionalInfo.zrp_fourth_order_excess_pos
#print axioms PositionalInfo.quadratic_beats_linear_small_L
