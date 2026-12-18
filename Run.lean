import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The run rule and the optimal choice of its parameter

The two natural indices count quiet columns strictly to the left and right
in the run.  The neighboring changes are signed.  At an end we use 0
for a supported or missing neighbor.  In particular we never interpret a
natural subtraction at 0 as the formal position −1 in equation (4.1).
-/

namespace FirstFit

noncomputable section

def runCost (q : ℝ) (a b : ℕ) : ℝ :=
  q / (1 - q) * (1 - q ^ (a + 1)) * (1 - q ^ (b + 1))

def runLeft (q : ℝ) (a b : ℕ) : ℝ :=
  if a = 0 then 0 else -runCost q (a - 1) (b + 1)

def runRight (q : ℝ) (a b : ℕ) : ℝ :=
  if b = 0 then 0 else -runCost q (a + 1) (b - 1)

def runK (q : ℝ) : ℝ := (1 + 1 / q) / (1 - q)

def qStar : ℝ := Real.sqrt 2 - 1

variable {q : ℝ}

theorem runCost_symm (q : ℝ) (a b : ℕ) :
    runCost q a b = runCost q b a := by
  unfold runCost
  ring

theorem runCost_pos (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    0 < runCost q a b := by
  have h (n : ℕ) : 0 < 1 - q ^ (n + 1) :=
    sub_pos.mpr (pow_lt_one₀ hq.le h1 (Nat.succ_ne_zero n))
  exact mul_pos (mul_pos (div_pos hq (sub_pos.mpr h1)) (h a)) (h b)

theorem runCost_nonneg (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    0 ≤ runCost q a b :=
  (runCost_pos hq h1 a b).le

theorem runCost_lt (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    runCost q a b < q / (1 - q) := by
  have h := div_pos hq (sub_pos.mpr h1)
  have ha := sub_pos.mpr (pow_lt_one₀ hq.le h1 (Nat.succ_ne_zero a))
  unfold runCost
  exact (mul_lt_of_lt_one_right (mul_pos h ha)
    (sub_lt_self 1 (pow_pos hq (b + 1)))).trans
      (mul_lt_of_lt_one_right h (sub_lt_self 1 (pow_pos hq (a + 1))))

theorem runCost_left_eq (h1 : q < 1) (b : ℕ) :
    runCost q 0 b = q * (1 - q ^ (b + 1)) := by
  unfold runCost
  rw [zero_add, pow_one, div_mul_cancel₀ _ (sub_pos.mpr h1).ne']

theorem runCost_left_lt (hq : 0 < q) (h1 : q < 1) (b : ℕ) :
    runCost q 0 b < q := by
  rw [runCost_left_eq h1]
  exact mul_lt_of_lt_one_right hq (sub_lt_self 1 (pow_pos hq (b + 1)))

theorem runCost_right_lt (hq : 0 < q) (h1 : q < 1) (a : ℕ) :
    runCost q a 0 < q := by
  rw [runCost_symm]
  exact runCost_left_lt hq h1 a

/-- The exponent 0 makes the signed change vanish at the left boundary. -/
theorem runLeft_eq (q : ℝ) (a b : ℕ) :
    runLeft q a b = -(q / (1 - q) * (1 - q ^ a) * (1 - q ^ (b + 2))) := by
  cases a <;> simp [runLeft, runCost]

theorem runRight_eq (q : ℝ) (a b : ℕ) :
    runRight q a b = -(q / (1 - q) * (1 - q ^ (a + 2)) * (1 - q ^ b)) := by
  cases b <;> simp [runRight, runCost]

/-- The factorization in the proof of (5.3), before substituting powers of q. -/
theorem run_factor (hq : 0 < q) (x y : ℝ) :
    (q + 1/q)*(1-x)*(1-y) - (1-x/q)*(1-q*y) - (1-q*x)*(1-y/q) =
      (q + 1/q - 2)*(1+x*y) := by
  field_simp [hq.ne']
  ring

/-- Equation (5.3), expressed in terms of the signed changes at all three positions. -/
theorem run_quiet_eq (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    (q + 1 / q) * (-runCost q a b) - (runLeft q a b + runRight q a b) =
      -(1 - q) * (1 + q ^ (a + b + 2)) := by
  rw [runLeft_eq, runRight_eq]
  have hx : q^(a+1)/q = q^a := by rw [pow_succ, mul_div_cancel_right₀ _ hq.ne']
  have hy : q^(b+1)/q = q^b := by rw [pow_succ, mul_div_cancel_right₀ _ hq.ne']
  have hf := run_factor hq (q^(a+1)) (q^(b+1))
  rw [hx, hy, ← pow_succ' q (a+1), ← pow_succ' q (b+1), ← pow_add,
    show a+1+(b+1) = a+b+2 by omega] at hf
  have hscale : q/(1-q)*(q+1/q-2) = 1-q := by
    field_simp [hq.ne', (sub_pos.mpr h1).ne']
    ring
  unfold runCost
  linear_combination -q/(1-q) * hf - (1 + q^(a+b+2)) * hscale

/-- The rational decrease in Section 2, including run boundaries. -/
theorem half_decrease (a b : ℕ) :
    5/2 * runCost (1/2) a b + runLeft (1/2) a b + runRight (1/2) a b =
      1/2 + (1/2 : ℝ) ^ (a+b+3) := by
  have h := run_quiet_eq (q := 1/2) (by norm_num) (by norm_num) a b
  rw [pow_succ (1/2 : ℝ) (a+b+2)]
  norm_num at h
  linarith only [h]

theorem run_quiet_lt (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    (q + 1 / q) * (-runCost q a b) - (runLeft q a b + runRight q a b) <
      -(1 - q) := by
  rw [run_quiet_eq hq h1]
  linarith only [mul_pos (sub_pos.mpr h1) (pow_pos hq (a + b + 2))]

theorem run_quiet (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    (q + 1 / q) * (-runCost q a b) - (runLeft q a b + runRight q a b) ≤
      -(1 - q) :=
  (run_quiet_lt hq h1 a b).le

theorem run_covered {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (q + 1 / q) * 1 - (l + r) ≤ (1 + 1 / q) - (1 - q) := by
  linarith

theorem run_supported_lt {l r : ℝ} (hs : (l = 1 ∧ -q < r) ∨ (r = 1 ∧ -q < l)) :
    (q + 1 / q) * 0 - (l + r) < -(1 - q) := by
  rcases hs with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> linarith

theorem run_supported_edge (h1 : q < 1) (a : ℕ) :
    (q + 1 / q) * 0 - (1 + -runCost q 0 a) = -(1 - q) - q ^ (a + 2) := by
  rw [runCost_left_eq h1, pow_succ q (a + 1)]
  ring

theorem run_nu_ge_two (hq : 0 < q) : 2 ≤ q + 1 / q := by
  have h : q + 1 / q - 2 = (1 - q) ^ 2 / q := by
    field_simp [hq.ne']
    ring
  exact sub_nonneg.mp (h.symm ▸ div_nonneg (sq_nonneg (1 - q)) hq.le)

theorem qStar_pos : 0 < qStar := by
  unfold qStar
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem qStar_lt_one : qStar < 1 := by
  unfold qStar
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem run_nu_star : qStar + 1 / qStar = 2 * Real.sqrt 2 := by
  have h : 1 / qStar = Real.sqrt 2 + 1 := by
    apply (div_eq_iff qStar_pos.ne').2
    unfold qStar
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [h]
  unfold qStar
  ring

theorem runK_eq (hq : 0 < q) (h1 : q < 1) :
    runK q = (1 + q) / (q * (1 - q)) := by
  unfold runK
  field_simp [hq.ne', (sub_pos.mpr h1).ne']
  ring

/-- Completing the square gives the exact gap in equation (5.4). -/
theorem runK_gap (hq : 0 < q) (h1 : q < 1) :
    runK q - (3 + 2 * Real.sqrt 2) =
      (3 + 2 * Real.sqrt 2) * (q - qStar) ^ 2 / (q * (1 - q)) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hstar : (3 + 2 * Real.sqrt 2) * qStar = 1 + Real.sqrt 2 := by
    unfold qStar
    nlinarith
  have hstar2 : (3 + 2 * Real.sqrt 2) * qStar ^ 2 = 1 := by
    rw [sq, ← mul_assoc, hstar]
    unfold qStar
    nlinarith
  have hd := (mul_pos hq (sub_pos.mpr h1)).ne'
  apply (eq_div_iff hd).2
  rw [runK_eq hq h1, sub_mul, div_mul_cancel₀ _ hd]
  calc
    _ = (3 + 2 * Real.sqrt 2) * q ^ 2 - 2 * q * (1 + Real.sqrt 2) + 1 := by ring
    _ = (3 + 2 * Real.sqrt 2) * (q - qStar) ^ 2 := by
      calc
        _ = (3 + 2 * Real.sqrt 2) * q ^ 2 -
            2 * q * ((3 + 2 * Real.sqrt 2) * qStar) +
            (3 + 2 * Real.sqrt 2) * qStar ^ 2 := by rw [hstar, hstar2]
        _ = _ := by ring

theorem runK_lower (hq : 0 < q) (h1 : q < 1) :
    3 + 2 * Real.sqrt 2 ≤ runK q := by
  apply sub_nonneg.mp
  rw [runK_gap hq h1]
  exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_pos hq (sub_pos.mpr h1)).le

theorem runK_star : runK qStar = 3 + 2 * Real.sqrt 2 := by
  apply sub_eq_zero.mp
  rw [runK_gap qStar_pos qStar_lt_one]
  simp

theorem runK_eq_min_iff (hq : 0 < q) (h1 : q < 1) :
    runK q = 3 + 2 * Real.sqrt 2 ↔ q = qStar := by
  constructor
  · intro he
    by_contra hn
    have hp : 0 < runK q - (3 + 2 * Real.sqrt 2) := by
      rw [runK_gap hq h1]
      exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
        (mul_pos hq (sub_pos.mpr h1))
    rw [he, sub_self] at hp
    exact (lt_irrefl _ hp)
  · rintro rfl
    exact runK_star

theorem runK_half : runK (1 / 2) = 6 := by
  norm_num [runK]

end

end FirstFit
