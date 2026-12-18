import Asymmetric
import PaperTests

/-!
# The asymmetric weight test in Proposition 6.3(a)

Keep the certificate rates fixed. Multiplying the test weights by ρ^i
preserves the coefficient signs, and is enough both for the off-center
tent and for every symmetric test on Y_N.
-/
namespace FirstFit.AsymmetricCertificate
open Finset FiniteRange
variable {L θ ν μL μR : ℝ}

/-- The adjoint operator uses the left coefficient on the right-hand weight. -/
theorem tilted_coefficient (hl : 0 < μL) (hr : 0 < μR) (ν : ℝ) (w : ℤ → ℝ) (i : ℤ) :
    let ρ := Real.sqrt (μR / μL)
    let μ := Real.sqrt (μL * μR)
    let v := fun j : ℤ => ρ^j * w j
    ν * v i - (μL * v (i+1) + μR * v (i-1)) =
      ρ^i * (ν * w i - μ * (w (i-1) + w (i+1))) := by
  intro ρ μ v
  have hp : 0 < ρ := Real.sqrt_pos.mpr (div_pos hr hl)
  have hsq : ρ ^ 2 = μR / μL := Real.sq_sqrt (div_pos hr hl).le
  have hlρ : μL * ρ = μ := by
    apply (sq_eq_sq₀ (mul_pos hl hp).le (Real.sqrt_nonneg _)).mp
    rw [mul_pow, hsq, Real.sq_sqrt (mul_pos hl hr).le, sq, mul_assoc, mul_div_cancel₀ _ hl.ne']
  have hrρ : μR = μ * ρ := by
    rw [← hlρ, mul_assoc, ← sq, hsq, mul_div_cancel₀ _ hl.ne']
  have left : μL * v (i+1) = ρ^i * μ * w (i+1) := by
    unfold v
    rw [zpow_add₀ hp.ne', zpow_one, ← hlρ]
    ring
  have right : μR * v (i-1) = ρ^i * μ * w (i-1) := by
    unfold v
    rw [zpow_sub₀ hp.ne', zpow_one, hrρ, mul_assoc, ← mul_assoc ρ, mul_div_cancel₀ _ hp.ne']
    ring
  rw [left, right]
  unfold v
  ring

/-- Pair reflected weights by reindexing the sum under negation. -/
theorem tilt_sum {ρ : ℝ} (hp : 0 < ρ) {a b : ℤ} (hab : a = -b)
    {w : ℤ → ℝ} (hn : ∀ i ∈ Icc a b, 0 ≤ w i) (he : ∀ i, w (-i) = w i) :
    ∑ i ∈ Icc a b, w i ≤ ∑ i ∈ Icc a b, ρ^i * w i := by
  let v : ℤ → ℝ := fun i => ρ^i * w i
  have neg (i : ℤ) (hi : i ∈ Icc a b) : -i ∈ Icc a b := by
    simp only [mem_Icc] at hi ⊢
    omega
  have reindex : ∑ i ∈ Icc a b, v (-i) = ∑ i ∈ Icc a b, v i :=
    sum_nbij' Neg.neg Neg.neg neg neg (fun i _ => neg_neg i) (fun i _ => neg_neg i)
      (fun _ _ => rfl)
  have pair (i : ℤ) (hi : i ∈ Icc a b) : 2 * w i ≤ v i + v (-i) := by
    have pos := zpow_pos hp i
    have rec : 2 ≤ ρ^i + ρ^(-i) := by
      rw [zpow_neg]
      apply le_of_mul_le_mul_left _ pos
      linarith only [mul_inv_cancel₀ pos.ne', sq_nonneg (ρ^i - 1)]
    unfold v
    rw [he, ← add_mul]
    exact mul_le_mul_of_nonneg_right rec (hn i hi)
  have H := sum_le_sum pair
  rw [← mul_sum, sum_add_distrib, reindex] at H
  change ∑ i ∈ Icc a b, w i ≤ ∑ i ∈ Icc a b, v i
  linarith only [H]

/-- Each test of the symmetric proof is valid at the geometric mean of the
two neighbor weights. The centered tests use the paired sum. For the tent,
the zero covered weight forces the tilted sum and then every weight to vanish. -/
theorem tests (h : AsymmetricCertificate L θ ν μL μR) :
    Tests 1 (fun _ => Real.sqrt (μL * μR)) L θ ν := by
  obtain ⟨hl,hr⟩ := h.weights_pos
  refine ⟨by decide, fun _ _ => Real.sqrt_nonneg _, h.theta_pos,
    Real.sqrt_pos.mpr (mul_pos hl hr), ?_⟩
  intro a b ha hb w hw hn hs hq he
  let C := fun i : ℤ => decide (i = 0)
  obtain ⟨r, hz, hrp, hrn, hrow⟩ := h.row a b C
    (by intro i hi; simp [C] at hi; exact hi.symm ▸ And.intro ha hb) ⟨0, by decide⟩
  let ρ := Real.sqrt (μR / μL)
  let μ := Real.sqrt (μL * μR)
  let v := fun j : ℤ => ρ^j * w j
  have hp : 0 < ρ := Real.sqrt_pos.mpr (div_pos hr hl)
  have hv (i : ℤ) (hi : i ∈ Icc a b) : 0 ≤ v i :=
    mul_nonneg (zpow_pos hp _).le (hn i hi)
  let Δ : Finset Bool := {false,true}
  let off : Bool → ℤ := fun d => if d then 1 else -1
  let m : Bool → ℝ := fun d => if d then μR else μL
  have rows (i : ℤ) (hi : i ∈ Icc a b) :
      ν * r i - (∑ d ∈ Δ, m d * r (i + off d)) ≤ (if C i then L else 0) - θ := by
    simpa [Δ,m,off,sub_eq_add_neg] using hrow i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have signed (i : ℤ) (hi : i ∈ Icc a b) :
      0 ≤ (ν * v i - ∑ d ∈ Δ, m d * v (i - off d)) * r i := by
    have coeff : ν * v i - ∑ d ∈ Δ, m d * v (i - off d) =
        ρ^i * (ν * w i - interp 1 (fun _ => μ) w i) := by
      simpa [Δ, m, off, interp, v, ρ, μ] using tilted_coefficient hl hr ν w i
    rw [coeff]
    obtain ⟨hia, hib⟩ := mem_Icc.mp hi
    by_cases near : i.natAbs ≤ 1
    · have pos : 0 ≤ r i := hrp i hia hib (by simp only [C,decide_eq_true_eq]; omega)
      exact mul_nonneg (mul_nonneg (zpow_pos hp i).le (sub_nonneg.mpr (hs i hi near))) pos
    · have neg : r i ≤ 0 := hrn i hia hib (by simp [C]; omega)
        (by simp [C]; omega) (by simp [C]; omega)
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (zpow_pos hp i).le
          (sub_nonpos.mpr (hq i hi (by omega)))) neg
  have bound : θ * ∑ i ∈ Icc a b, v i ≤ L * w 0 := by
    have avg := average Δ off m (w:=v) (r:=r) (C:=C) (L:=L) (θ:=θ) (ν:=ν)
      (fun i hi => by simp [v, hw i hi])
      (fun i hi => hz i (by simp only [mem_Icc] at hi; omega)) hv rows signed
    have hc : 0 ∈ Icc a b := mem_Icc.mpr ⟨ha,hb⟩
    simpa [C, hc, v] using avg
  rcases he with he | ⟨hab, symm⟩
  · rw [he, mul_zero] at bound ⊢
    have hzero : ∑ i ∈ Icc a b, v i = 0 := by
      apply le_antisymm _ (sum_nonneg hv)
      exact le_of_mul_le_mul_left (by rw [mul_zero]; exact bound) h.theta_pos
    have all := (sum_eq_zero_iff_of_nonneg hv).mp hzero
    have empty : ∑ i ∈ Icc a b, w i = 0 := sum_eq_zero (fun i hi =>
      (mul_eq_zero.mp (all i hi)).resolve_left (zpow_pos hp i).ne')
    rw [empty, mul_zero]
  · exact (mul_le_mul_of_nonneg_left (tilt_sum hp hab hn symm) h.theta_pos.le).trans bound

end FirstFit.AsymmetricCertificate
