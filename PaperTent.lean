import PaperTests

/-!
The first weighted row of Section 6. In the row S C S Q^(2M+2D+1) the
covered letter has index zero. The quiet block has center c = M+D+2.
The coefficient μ d represents distance d+1. Subtraction inside ℕ
implements max(0, ·), both in the tent and in the error term.
-/

namespace FirstFit.FiniteRange
noncomputable section
open Finset

variable {D : ℕ} {μ : ℕ → ℝ} {L θ ν : ℝ}

/-- A tent extended by zero to both sides. -/
def paperTent (M : ℕ) (x : ℤ) : ℝ := ↑(M - x.natAbs : ℕ)

/-- Truncating the two shifted tents at zero can only increase their sum. -/
theorem paperTent_pair (M : ℕ) (x : ℤ) (d : ℕ) :
    2 * paperTent M x - 2 * (↑(d - x.natAbs : ℕ) : ℝ) ≤
      paperTent M (x-d) + paperTent M (x+d) := by
  have h : (x-d).natAbs + (x+d).natAbs = 2 * max x.natAbs d := by omega
  apply sub_le_iff_le_add.mpr
  unfold paperTent
  exact_mod_cast (show 2 * (M - x.natAbs) ≤ M - (x-d).natAbs + (M - (x+d).natAbs) +
    2 * (d - x.natAbs) from by omega)

/-- The displayed coefficient estimate in Section 6, with the full
distance-dependent error. It also holds at zero weights. -/
theorem Tests.tent_estimate (h : Tests D μ L θ ν) (M : ℕ) (i c : ℤ) :
    ν * paperTent M (i-c) - interp D μ (fun j => paperTent M (j-c)) i ≤
      (ν - 2 * ∑ d ∈ range D, μ d) * paperTent M (i-c) +
      2 * ∑ d ∈ range D, μ d * (↑(d + 1 - (i-c).natAbs : ℕ) : ℝ) := by
  have est : (∑ d ∈ range D, μ d) * (2 * paperTent M (i-c)) -
      2 * (∑ d ∈ range D, μ d * (↑(d + 1 - (i-c).natAbs : ℕ) : ℝ)) ≤
      interp D μ (fun j => paperTent M (j-c)) i := by
    unfold interp
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro d hd
    have hpair := paperTent_pair M (i-c) (d+1)
    rw [Nat.cast_add, Nat.cast_one] at hpair
    dsimp only
    rw [show i - ((d:ℤ)+1) - c = i-c-((d:ℤ)+1) by omega,
        show i + ((d:ℤ)+1) - c = i-c+((d:ℤ)+1) by omega]
    linarith only [mul_le_mul_of_nonneg_left hpair (h.hμ d hd)]
  linarith only [est]

/-- Section 6, necessary inequality. The quiet block starts at 2 and
ends at 2(M+D)+2. Its total weight is positive but its covered weight is zero. -/
theorem Tests.dominate (h : Tests D μ L θ ν) :
    2 * (∑ d ∈ range D, μ d) ≤ ν := by
  let τ := ∑ d ∈ range D, μ d
  let B := ∑ d ∈ range D, μ d * (↑(d + 1) : ℝ)
  have hB : 0 ≤ B := sum_nonneg fun d hd => mul_nonneg (h.hμ d hd) (Nat.cast_nonneg _)
  by_contra! hc
  change ν < 2 * τ at hc
  have hδ := sub_pos.mpr hc
  obtain ⟨M,hM⟩ := exists_nat_gt (↑D + 2*B / (2*τ-ν))
  have hb : 2*B < ((M:ℝ)-D)*(2*τ-ν) := by
    apply (div_lt_iff₀ hδ).mp
    linarith only [hM]
  have hMD : D < M := by
    exact_mod_cast (show (D : ℝ) < M by
      linarith [show 0 ≤ 2*B / (2*τ-ν) by positivity])
  let c : ℤ := ↑M + ↑D + 2
  let b : ℤ := c + ↑M + ↑D
  let w := fun i : ℤ => paperTent M (i-c)
  have hn (i : ℤ) : 0 ≤ w i := Nat.cast_nonneg _
  have hv (i : ℤ) (hi : i ≤ (D : ℤ)+1 ∨ b < i) : w i = 0 := by
    dsimp [w,paperTent]
    rw [Nat.sub_eq_zero_of_le (by dsimp [b,c] at *; omega), Nat.cast_zero]
  have hs (i : ℤ) (_ : i ∈ Icc (-1) b) (hi : i.natAbs ≤ 1) : interp D μ w i ≤ ν * w i := by
    have he : interp D μ w i = 0 := by
      apply sum_eq_zero
      intro d hd
      have := mem_range.mp hd
      rw [hv _ (by omega), hv _ (by omega)]
      ring
    rw [he,hv _ (by omega), mul_zero]
  have hq (i : ℤ) (_ : i ∈ Icc (-1) b) (_ : 2 ≤ i.natAbs) : ν * w i ≤ interp D μ w i := by
    let E := ∑ d ∈ range D, μ d * (↑(d + 1 - (i-c).natAbs : ℕ) : ℝ)
    have he : ν * w i - interp D μ w i ≤ (ν - 2 * τ) * w i + 2 * E :=
      h.tent_estimate M i c
    apply sub_nonpos.mp
    refine he.trans ?_
    by_cases hi : (i-c).natAbs < D
    · have hg : (M:ℝ)-D < w i := by
        apply sub_lt_iff_lt_add.mpr
        dsimp [w,paperTent]
        exact_mod_cast (show M < M - (i-c).natAbs + D from by omega)
      have hE : E ≤ B := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ (h.hμ d hd)
        exact_mod_cast Nat.sub_le (d+1) (i-c).natAbs
      linarith only [hb,hE,mul_lt_mul_of_pos_right hg hδ]
    · have hE : E = 0 := by
        apply sum_eq_zero
        intro d hd
        have := mem_range.mp hd
        rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]
      linarith only [hE,mul_nonneg hδ.le (hn i)]
  have hz := hv 0 (by omega)
  have hh := h.bound (a:=-1) (b:=b) (by decide) (by dsimp [b,c]; omega) w
    (by intro i hi; simp only [mem_Icc] at hi; exact hv i (by omega))
    (fun i _ => hn i) hs hq (Or.inl hz)
  have hp : 0 < ∑ i ∈ Icc (-1) b, w i := by
    apply sum_pos' (fun i _ => hn i)
    refine ⟨c, mem_Icc.mpr (by dsimp [b,c]; omega), ?_⟩
    simp [w,paperTent,show 0 < M by omega]
  rw [hz,mul_zero] at hh
  exact (not_le_of_gt (mul_pos h.hθ hp)) hh

end
end FirstFit.FiniteRange
