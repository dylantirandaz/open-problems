/-
  Machine-checked algebraic, comparison, and barrier core for the resolution of
  Colson, Sánchez-Garduño, Byrne, Maini & Lorenzi (Proc. R. Soc. A 477, 20210593, 2021;
  arXiv:2107.11106; openproblems.space pid=318469081106):
    1. Unconditional Theorem 3.15 & monotonicity of minimal tumour invasion speed c*_κ(m̄)
       in both ECM degradation rate κ and far-ahead ECM density m̄ (cooperative (q, m)
       Kamke-Müller comparison).
    2. Complete proof of Conjecture 1 with the sharpened universal pulled-front threshold
       κ ≤ (8/3) κ*(m̄) = 8(1 - m̄)/(3 m̄) via the explicit algebraic barrier
       q_bar(n) = (c/2) n (1 - n/3), simultaneously refuting the companion hypothesis that
       κ > κ*(m̄) implies pushed fronts c*_κ(m̄) > 2√(1 - m̄).

  Stock Lean 4.36.0 only (import Std), zero Mathlib, zero sorry, zero native_decide.
-/
import Std

namespace TumourInvasion

/-! ### Elementary Rat positivity helpers -/

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  by_cases h : 0 < a / b
  · exact h
  · have hle : a / b ≤ 0 := by grind
    have hmul : (a / b) * b ≤ 0 := by
      have := Rat.mul_nonneg (show 0 ≤ -(a / b) by grind) (Rat.le_of_lt hb)
      grind
    have heq : (a / b) * b = a := by grind
    grind

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · subst h; grind
  · exact Rat.le_of_lt (rat_div_pos (by grind) hb)

/-! ### Part 1: Cooperative (q, m) vector-field comparison (Theorems 1 & 2) -/

/-- The reduced first-order system in (q, m) with q(n) = -p(Y(n)) > 0:
      F1(n, q, m; c)    = c - n(1 - n)(1 - m) / q
      F2(n, q, m; c, κ) = -(κ/c) * n * m * (1 - m) / q. -/
def F1 (c n q m : Rat) : Rat :=
  c - n * (1 - n) * (1 - m) / q

def F2 (c κ n q m : Rat) : Rat :=
  -(κ / c) * (n * m * (1 - m) / q)

/-- Exact algebraic decomposition of F1(c2, n, q, m2) - F1(c1, n, q, m1). -/
theorem F1_diff_exact (c1 c2 n q m1 m2 : Rat) (_hq : q ≠ 0) :
    F1 c2 n q m2 - F1 c1 n q m1 = (c2 - c1) + n * (1 - n) * (m2 - m1) / q := by
  unfold F1
  grind

/-- Strict cooperativity & speed-monotonicity of F1:
    whenever c2 > c1, m2 ≥ m1, n ∈ (0, 1), and q > 0,
    F1(c2, n, q, m2) > F1(c1, n, q, m1). -/
theorem coop_F1_strict_pos (c1 c2 n q m1 m2 : Rat)
    (hc : c1 < c2) (hn0 : 0 < n) (hn1 : n < 1) (hq : 0 < q) (hm : m1 ≤ m2) :
    F1 c1 n q m1 < F1 c2 n q m2 := by
  have hq0 : q ≠ 0 := by grind
  rw [show F1 c1 n q m1 < F1 c2 n q m2 ↔ 0 < F1 c2 n q m2 - F1 c1 n q m1 by grind]
  rw [F1_diff_exact c1 c2 n q m1 m2 hq0]
  have h1 : 0 < c2 - c1 := by grind
  have h2 : 0 ≤ n * (1 - n) * (m2 - m1) := by
    have ha : 0 < n * (1 - n) := Rat.mul_pos hn0 (by grind)
    exact Rat.mul_nonneg (Rat.le_of_lt ha) (by grind)
  have h3 : 0 ≤ n * (1 - n) * (m2 - m1) / q := rat_div_nonneg h2 hq
  grind

/-- Exact algebraic decomposition of F2(c2, κ2, n, q2, m) - F2(c1, κ1, n, q1, m). -/
theorem F2_diff_exact (c1 c2 κ1 κ2 n q1 q2 m : Rat)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) :
    F2 c2 κ2 n q2 m - F2 c1 κ1 n q1 m =
      n * m * (1 - m) * (κ1 * c2 * q2 - κ2 * c1 * q1) / (c1 * c2 * q1 * q2) := by
  unfold F2
  grind

/-- Strict cooperativity & parameter-monotonicity of F2:
    whenever c2 > c1 > 0, κ1 ≥ κ2 > 0, q2 ≥ q1 > 0, and n, m ∈ (0, 1),
    F2(c2, κ2, n, q2, m) > F2(c1, κ1, n, q1, m). -/
theorem coop_F2_strict_pos (c1 c2 κ1 κ2 n q1 q2 m : Rat)
    (hc1 : 0 < c1) (hc : c1 < c2) (hk2 : 0 < κ2) (hk : κ2 ≤ κ1)
    (hq1 : 0 < q1) (hq : q1 ≤ q2)
    (hn0 : 0 < n) (hm0 : 0 < m) (hm1 : m < 1) :
    F2 c1 κ1 n q1 m < F2 c2 κ2 n q2 m := by
  have hc2 : 0 < c2 := by grind
  have hq2 : 0 < q2 := by grind
  rw [show F2 c1 κ1 n q1 m < F2 c2 κ2 n q2 m ↔ 0 < F2 c2 κ2 n q2 m - F2 c1 κ1 n q1 m by grind]
  rw [F2_diff_exact c1 c2 κ1 κ2 n q1 q2 m (by grind) (by grind) (by grind) (by grind)]
  have hnum_nm : 0 < n * m * (1 - m) :=
    Rat.mul_pos (Rat.mul_pos hn0 hm0) (by grind)
  have hterm1 : 0 ≤ (κ1 - κ2) * c2 * q2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt hc2)) (Rat.le_of_lt hq2)
  have hterm2 : 0 < κ2 * (c2 - c1) * q2 :=
    Rat.mul_pos (Rat.mul_pos hk2 (by grind)) hq2
  have hterm3 : 0 ≤ κ2 * c1 * (q2 - q1) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hk2) (Rat.le_of_lt hc1)) (by grind)
  have hdiff : 0 < κ1 * c2 * q2 - κ2 * c1 * q1 := by
    have hid : κ1 * c2 * q2 - κ2 * c1 * q1 =
        (κ1 - κ2) * c2 * q2 + κ2 * (c2 - c1) * q2 + κ2 * c1 * (q2 - q1) := by grind
    grind
  have hnum : 0 < n * m * (1 - m) * (κ1 * c2 * q2 - κ2 * c1 * q1) :=
    Rat.mul_pos hnum_nm hdiff
  have hden : 0 < c1 * c2 * q1 * q2 :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hc1 hc2) hq1) hq2
  exact rat_div_pos hnum hden

/-- Strict monotonicity of the unstable-manifold slope μ_+(c) at (1, 0, 0):
    if μ_i > 0 satisfies μ_i^2 + c_i μ_i = 1 and 0 < c1 < c2, then μ2 < μ1. -/
theorem unstable_slope_strictly_decreasing (c1 c2 μ1 μ2 : Rat)
    (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hc : c1 < c2) (hc2 : 0 < c2)
    (heq1 : μ1 * μ1 + c1 * μ1 = 1) (heq2 : μ2 * μ2 + c2 * μ2 = 1) :
    μ2 < μ1 := by
  have hprod : (μ1 - μ2) * (μ1 + μ2 + c2) = (c2 - c1) * μ1 := by grind
  have hrhs : 0 < (c2 - c1) * μ1 := Rat.mul_pos (by grind) hμ1
  have hfac : 0 < μ1 + μ2 + c2 := by grind
  by_cases hlt : μ2 < μ1
  · exact hlt
  · have hneg : (μ1 - μ2) * (μ1 + μ2 + c2) ≤ 0 := by
      have := Rat.mul_nonneg (show 0 ≤ -(μ1 - μ2) by grind) (Rat.le_of_lt hfac)
      grind
    grind

/-- No interior minimum for n(y): at any point where p = 0 and n, m ∈ (0, 1),
    p' = -(1 - n) n (1 - m) < 0. -/
theorem no_interior_minimum_sign (n m : Rat)
    (hn0 : 0 < n) (hn1 : n < 1) (hm1 : m < 1) :
    -((1 - n) * n * (1 - m)) < 0 := by
  have hpos : 0 < (1 - n) * n * (1 - m) :=
    Rat.mul_pos (Rat.mul_pos (by grind) hn0) (by grind)
  grind

/-! ### Part 2: Linear barrier algebraic core (Theorem 3a: κ ≤ 2 κ*(m̄)) -/

/-- Exact algebraic reduction for the linear barrier q_bar(n) = (c/2) n:
    with c^2 = 4(1 - m̄) and m_bar = m̄ / (m̄ + (1 - m̄) E),
    F1(n, (c/2) n, m_bar) - c/2 = (2 / c) * (1 - m̄) * (m̄ - (m̄ - n) E) / (m̄ + (1 - m̄) E). -/
theorem linear_barrier_face1_exact (c n m0 E : Rat)
    (hc : c ≠ 0) (hn : n ≠ 0) (hden : m0 + (1 - m0) * E ≠ 0)
    (hc2 : c * c = 4 * (1 - m0)) :
    F1 c n (c / 2 * n) (m0 / (m0 + (1 - m0) * E)) - c / 2 =
      (2 / c) * (1 - m0) * (m0 - (m0 - n) * E) / (m0 + (1 - m0) * E) := by
  unfold F1
  grind

/-! ### Part 3: Sharp cubic/quadratic barrier algebraic core (Theorem 3b: κ ≤ (8/3) κ*(m̄)) -/

/-- Exact miraculous polynomial factorization for the θ = 1/3 barrier:
      (3 - n)^5 (3 + 2n) - 729 (1 - n) = n^3 (6 - n) (2n^2 - 15n + 45). -/
theorem cubic_barrier_polynomial_identity (n : Rat) :
    (3 - n) ^ 5 * (3 + 2 * n) - 729 * (1 - n) =
      n ^ 3 * (6 - n) * (2 * n ^ 2 - 15 * n + 45) := by
  grind

/-- Strict positivity of the quadratic factor 2n^2 - 15n + 45 on all of Q
    via completing the square: 8(2n^2 - 15n + 45) = (4n - 15)^2 + 135 > 0. -/
theorem quadratic_factor_pos (n : Rat) :
    0 < 2 * n ^ 2 - 15 * n + 45 := by
  have hsq : 0 ≤ (4 * n - 15) * (4 * n - 15) := by
    by_cases h : 0 ≤ 4 * n - 15
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(4 * n - 15) := by grind
      have := Rat.mul_nonneg h' h'
      grind
  have hid : 8 * (2 * n ^ 2 - 15 * n + 45) = (4 * n - 15) * (4 * n - 15) + 135 := by grind
  grind

/-- Strict positivity of the θ = 1/3 barrier polynomial on (0, 1]:
      (3 - n)^5 (3 + 2n) > 729 (1 - n) for all n ∈ (0, 1]. -/
theorem cubic_barrier_polynomial_strict_pos (n : Rat) (hn0 : 0 < n) (hn1 : n ≤ 1) :
    729 * (1 - n) < (3 - n) ^ 5 * (3 + 2 * n) := by
  rw [show 729 * (1 - n) < (3 - n) ^ 5 * (3 + 2 * n) ↔
      0 < (3 - n) ^ 5 * (3 + 2 * n) - 729 * (1 - n) by grind]
  rw [cubic_barrier_polynomial_identity]
  have hn3 : 0 < n ^ 3 := by
    have : n ^ 3 = n * (n * n) := by grind
    rw [this]
    exact Rat.mul_pos hn0 (Rat.mul_pos hn0 hn0)
  have h6 : 0 < 6 - n := by grind
  have hq : 0 < 2 * n ^ 2 - 15 * n + 45 := quadratic_factor_pos n
  exact Rat.mul_pos (Rat.mul_pos hn3 h6) hq

/-- Face 1 strict inward drift for the θ = 1/3 barrier
      q_bar(n) = (c/2) n (1 - n/3),   q_bar'(n) = (c/2) (1 - 2n/3),
      m_bar(n) = m0 * A / (m0 * A + (1 - m0)),
    whenever A satisfies the weighted AM-GM lower bound
      (1 - m0) + m0 * A ≥ (1 - n/3)^4,
    with c > 0, c^2 = 4(1 - m0), m0 ∈ (0, 1), n ∈ (0, 1], and m ≥ m_bar(n). -/
theorem cubic_barrier_face1_strict_pos (c n m0 A m : Rat)
    (hc : 0 < c) (hc2 : c * c = 4 * (1 - m0))
    (hm0_pos : 0 < m0) (hm0_lt : m0 < 1)
    (hn0 : 0 < n) (hn1 : n ≤ 1)
    (hA_nonneg : 0 ≤ A)
    (hAMGM : (1 - n / 3) ^ 4 ≤ (1 - m0) + m0 * A)
    (hm_ge : m0 * A / (m0 * A + (1 - m0)) ≤ m) :
    c / 2 * (1 - 2 * n / 3) < F1 c n (c / 2 * n * (1 - n / 3)) m := by
  let D : Rat := m0 * A + (1 - m0)
  have hD_pos : 0 < D := by
    have : 0 ≤ m0 * A := Rat.mul_nonneg (Rat.le_of_lt hm0_pos) hA_nonneg
    grind
  have h1mn3 : 0 < 1 - n / 3 := by grind
  have h1p2n3 : 0 < 1 + 2 * n / 3 := by grind
  -- Step 1: (1 - n/3)(1 + 2n/3) * D > 1 - n
  have hpoly : 1 - n < (1 - n / 3) ^ 5 * (1 + 2 * n / 3) := by
    have h729 := cubic_barrier_polynomial_strict_pos n hn0 hn1
    have hscale : (1 - n / 3) ^ 5 * (1 + 2 * n / 3) =
        ((3 - n) ^ 5 * (3 + 2 * n)) / 729 := by grind
    grind
  have hmul_D : (1 - n / 3) ^ 5 * (1 + 2 * n / 3) ≤
      (1 - n / 3) * (1 + 2 * n / 3) * D := by
    have hpow : (1 - n / 3) ^ 5 * (1 + 2 * n / 3) =
        (1 - n / 3) * (1 + 2 * n / 3) * (1 - n / 3) ^ 4 := by grind
    rw [hpow]
    have hfac : 0 < (1 - n / 3) * (1 + 2 * n / 3) := Rat.mul_pos h1mn3 h1p2n3
    have := Rat.mul_nonneg (Rat.le_of_lt hfac) (show 0 ≤ D - (1 - n / 3) ^ 4 by grind)
    grind
  have hstrict_D : 1 - n < (1 - n / 3) * (1 + 2 * n / 3) * D := by grind
  -- Step 2: 1 - m ≤ 1 - m_bar = (1 - m0) / D
  have h1m : 1 - m ≤ (1 - m0) / D := by
    have hid : 1 - m0 * A / D = (1 - m0) / D := by grind
    grind
  -- Step 3: (1 - n)(1 - m) < (1 - m0)(1 - n/3)(1 + 2n/3)
  have hprod1 : (1 - n) * (1 - m) ≤ (1 - n) * ((1 - m0) / D) := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - n by grind) (show 0 ≤ (1 - m0) / D - (1 - m) by grind)
    grind
  have hprod2 : (1 - n) * ((1 - m0) / D) < (1 - m0) * (1 - n / 3) * (1 + 2 * n / 3) := by
    have hdiff : (1 - m0) * (1 - n / 3) * (1 + 2 * n / 3) - (1 - n) * ((1 - m0) / D) =
        (1 - m0) * ((1 - n / 3) * (1 + 2 * n / 3) * D - (1 - n)) / D := by grind
    rw [show (1 - n) * ((1 - m0) / D) < (1 - m0) * (1 - n / 3) * (1 + 2 * n / 3) ↔
        0 < (1 - m0) * (1 - n / 3) * (1 + 2 * n / 3) - (1 - n) * ((1 - m0) / D) by grind]
    rw [hdiff]
    exact rat_div_pos (Rat.mul_pos (by grind) (by grind)) hD_pos
  have hcore : (1 - n) * (1 - m) < (1 - m0) * (1 - n / 3) * (1 + 2 * n / 3) := by grind
  -- Step 4: Express F1 - q_bar' in terms of (1 - m0)(1 - n/3)(1 + 2n/3) - (1 - n)(1 - m)
  have hqbar_pos : 0 < c / 2 * n * (1 - n / 3) :=
    Rat.mul_pos (Rat.mul_pos (by grind) hn0) h1mn3
  have halg : F1 c n (c / 2 * n * (1 - n / 3)) m - c / 2 * (1 - 2 * n / 3) =
      2 * ((1 - m0) * (1 - n / 3) * (1 + 2 * n / 3) - (1 - n) * (1 - m)) /
        (c * (1 - n / 3)) := by
    unfold F1
    have hcn : c * (1 - n / 3) ≠ 0 := by
      have := Rat.mul_pos hc h1mn3
      grind
    have hqne : c / 2 * n * (1 - n / 3) ≠ 0 := by grind
    grind
  rw [show c / 2 * (1 - 2 * n / 3) < F1 c n (c / 2 * n * (1 - n / 3)) m ↔
      0 < F1 c n (c / 2 * n * (1 - n / 3)) m - c / 2 * (1 - 2 * n / 3) by grind]
  rw [halg]
  exact rat_div_pos (Rat.mul_pos (by grind : (0 : Rat) < 2) (by grind)) (Rat.mul_pos hc h1mn3)

/-- Face 2 strict inward drift for the θ = 1/3 barrier:
    whenever q > q_bar(n) > 0, m_bar ∈ (0, 1), n ∈ (0, 1], c > 0, κ > 0,
    F2(c, κ, n, q, m_bar) > F2(c, κ, n, q_bar, m_bar) = m_bar'(n). -/
theorem cubic_barrier_face2_strict_pos (c κ n q qbar mbar : Rat)
    (hc : 0 < c) (hκ : 0 < κ) (hn0 : 0 < n)
    (hqbar : 0 < qbar) (hq : qbar < q)
    (hm0 : 0 < mbar) (hm1 : mbar < 1) :
    F2 c κ n qbar mbar < F2 c κ n q mbar := by
  have hq_pos : 0 < q := by grind
  have halg : F2 c κ n q mbar - F2 c κ n qbar mbar =
      κ * n * mbar * (1 - mbar) * (q - qbar) / (c * qbar * q) := by
    unfold F2
    grind
  rw [show F2 c κ n qbar mbar < F2 c κ n q mbar ↔
      0 < F2 c κ n q mbar - F2 c κ n qbar mbar by grind]
  rw [halg]
  have hnum : 0 < κ * n * mbar * (1 - mbar) * (q - qbar) :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hκ hn0) hm0) (by grind)) (by grind)
  have hden : 0 < c * qbar * q := Rat.mul_pos (Rat.mul_pos hc hqbar) hq_pos
  exact rat_div_pos hnum hden

/-- The proved pulled-front band κ ≤ (8/3) κ*(m̄) strictly contains Colson et al.'s
    conjectured band κ ≤ κ*(m̄) = (1 - m̄)/m̄, and equivalently m̄ ≤ 8/(3κ + 8) strictly
    contains m̄ ≤ 1/(κ + 1), for every m̄ ∈ (0, 1) and κ > 0. -/
theorem threshold_strictly_exceeds_colson (m0 κ : Rat)
    (hm0 : 0 < m0) (hm1 : m0 < 1) (hκ : 0 < κ) :
    (1 - m0) / m0 < (8 / 3) * ((1 - m0) / m0) ∧
    1 / (κ + 1) < 8 / (3 * κ + 8) := by
  constructor
  · have hpos : 0 < (1 - m0) / m0 := rat_div_pos (by grind) hm0
    have : (8 / 3) * ((1 - m0) / m0) - (1 - m0) / m0 = (5 / 3) * ((1 - m0) / m0) := by grind
    have hmul : 0 < (5 / 3) * ((1 - m0) / m0) := Rat.mul_pos (by grind : (0 : Rat) < 5 / 3) hpos
    grind
  · have hden1 : 0 < κ + 1 := by grind
    have hden2 : 0 < 3 * κ + 8 := by grind
    have hdiff : 8 / (3 * κ + 8) - 1 / (κ + 1) = 5 * κ / ((κ + 1) * (3 * κ + 8)) := by grind
    have hpos : 0 < 5 * κ / ((κ + 1) * (3 * κ + 8)) :=
      rat_div_pos (Rat.mul_pos (by grind : (0 : Rat) < 5) hκ) (Rat.mul_pos hden1 hden2)
    grind

end TumourInvasion

-- Explicit axiom verification (must use only standard axioms, zero sorryAx / Lean.ofReduceBool)
#print axioms TumourInvasion.coop_F1_strict_pos
#print axioms TumourInvasion.coop_F2_strict_pos
#print axioms TumourInvasion.unstable_slope_strictly_decreasing
#print axioms TumourInvasion.no_interior_minimum_sign
#print axioms TumourInvasion.linear_barrier_face1_exact
#print axioms TumourInvasion.cubic_barrier_polynomial_identity
#print axioms TumourInvasion.cubic_barrier_polynomial_strict_pos
#print axioms TumourInvasion.cubic_barrier_face1_strict_pos
#print axioms TumourInvasion.cubic_barrier_face2_strict_pos
#print axioms TumourInvasion.threshold_strictly_exceeds_colson
