import PaperTests

/-! The boundary case in Section 6, using the triangular weights on Y_N. -/

namespace FirstFit.FiniteRange
open Finset

/-- The zero extension of N+2−|i| on [−N−1,N+1]. -/
noncomputable def triangleWeight (N : ℕ) (i : ℤ) : ℝ :=
  ↑(N+2-i.natAbs : ℕ)

theorem triangle_sum (N : ℕ) :
    (∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), triangleWeight N i) = ((N:ℝ)+2)^2 := by
  have pair (j : ℕ) (hj : j ∈ range (N+1)) :
      triangleWeight N (↑j+1) + triangleWeight N (-(↑j+1)) =
      ((N:ℝ)+1-j) * 2 := by
    have h := mem_range.mp hj
    have ht : (↑j+1 : ℤ).natAbs ≤ N+2 := by omega
    have hx : (↑j+1 : ℤ).natAbs = j+1 := by omega
    simp only [triangleWeight, Int.natAbs_neg, Nat.cast_sub ht]
    rw [hx]
    push_cast
    ring
  have sum : (∑ j ∈ range (N+1), (j:ℝ)) * 2 = ((N:ℝ)+1)*N := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ j ∈ range (N+1), j) * 2 = (N+1)*N by
      simpa using sum_range_id_mul_two (N+1))
  rw [show -(N:ℤ)-1 = -((N:ℤ)+1) by omega, ← Nat.cast_succ,
    paired_sum, sum_congr rfl pair, ← sum_mul, sum_sub_distrib, sub_mul, sum]
  simp [triangleWeight, nsmul_eq_mul]
  ring

variable {L θ ν : ℝ} {μ : ℕ → ℝ}

/-- On Y_N the only nonzero coefficient is 2μ₁ at the center. -/
theorem triangle_coefficient (he : ν = 2 * μ 0) (N : ℕ) (i : ℤ)
    (hi : i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1)) :
    ν * triangleWeight N i - interp 1 μ (triangleWeight N) i =
      if i = 0 then 2 * μ 0 else 0 := by
  simp [he, interp]
  by_cases h : i = 0
  · subst i
    simp [triangleWeight]
    ring
  have hpair : triangleWeight N (i-1) + triangleWeight N (i+1) = 2 * triangleWeight N i := by
    have := mem_Icc.mp hi
    unfold triangleWeight
    exact_mod_cast (show N+2-(i-1).natAbs + (N+2-(i+1).natAbs) = 2*(N+2-i.natAbs) by omega)
  rw [if_neg h, hpair]
  ring

/-- The triangular test forces the ratio to be at least N+2 for every N. -/
theorem Tests.triangle_test (h : Tests 1 μ L θ ν) (he : ν = 2 * μ 0) (N : ℕ) :
    (N:ℝ)+2 ≤ L / θ := by
  have H := h.bound (a := -(N:ℤ)-1) (b := (N:ℤ)+1) (by omega) (by omega) (triangleWeight N)
    (by
      intro i hi
      simp only [mem_Icc] at hi
      unfold triangleWeight
      exact_mod_cast (show N+2-i.natAbs = 0 by omega))
    (fun _ _ => Nat.cast_nonneg _)
    (by
      intro i hi _
      rw [← sub_nonneg, triangle_coefficient he N i hi]
      split
      · exact mul_nonneg (by norm_num) h.first.le
      · exact le_rfl)
    (by
      intro i hi hq
      rw [← sub_nonpos, triangle_coefficient he N i hi, if_neg (by omega)])
    (.inr ⟨by omega, fun i => by simp [triangleWeight]⟩)
  rw [triangle_sum, show triangleWeight N 0 = (N:ℝ)+2 by simp [triangleWeight]] at H
  rw [le_div_iff₀ h.hθ]
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)+2 by positivity)
  linarith only [H]

theorem Tests.triangle (h : Tests 1 μ L θ ν) (he : ν = 2 * μ 0) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (L / θ)
  linarith only [hN, h.triangle_test he N]

end FirstFit.FiniteRange
