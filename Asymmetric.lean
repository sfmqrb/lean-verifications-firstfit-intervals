import Barrier

/-!
# The asymmetric nearest-neighbor bound (Proposition 6.3(a))

The actual tilting of the weights is proved in PaperTilt.lean.
-/

namespace FirstFit

/-- Arbitrary status-based rates, with a separate nonnegative weight on
each immediate neighbor. The array is extended by zero off the finite row. -/
structure AsymmetricCertificate (L θ ν μL μR : ℝ) : Prop where
  theta_pos : 0 < θ
  lambda_nonneg : 0 ≤ L
  nu_nonneg : 0 ≤ ν
  left_nonneg : 0 ≤ μL
  right_nonneg : 0 ≤ μR
  row : ∀ (a b : ℤ) (C : ℤ → Bool),
    (∀ i, C i = true → a ≤ i ∧ i ≤ b) →
    (∃ i, C i = true) →
    ∃ r : ℤ → ℝ,
      (∀ i, (i < a ∨ b < i) → r i = 0) ∧
      (∀ i, a ≤ i → i ≤ b →
        (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) → 0 ≤ r i) ∧
      (∀ i, a ≤ i → i ≤ b →
        C (i-1) = false → C i = false → C (i+1) = false → r i ≤ 0) ∧
      (∀ i, a ≤ i → i ≤ b →
        ν * r i - (μL * r (i-1) + μR * r (i+1)) ≤ (if C i then L else 0) - θ)

namespace AsymmetricCertificate

variable {L θ ν μL μR : ℝ}

/-- The two-letter rows C S and S C rule out a zero multiplier on either side. -/
theorem weights_pos (h : AsymmetricCertificate L θ ν μL μR) :
    0 < μL ∧ 0 < μR := by
  constructor
  · obtain ⟨r, hz, hs, _, he⟩ := h.row 0 1 (fun i => decide (i = 0))
      (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
    have h₁ := hs 1 (by decide) (by decide) (by left; decide)
    have h₂ := he 1 (by decide) (by decide)
    apply lt_of_le_of_ne h.left_nonneg
    intro hzL
    rw [← hzL, hz (1+1) (Or.inr (by decide))] at h₂
    norm_num at h₂
    linarith only [h₂, h.theta_pos, mul_nonneg h.nu_nonneg h₁]
  · obtain ⟨r, hz, hs, _, he⟩ := h.row (-1) 0 (fun i => decide (i = 0))
      (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
    have h₁ := hs (-1) (by decide) (by decide) (by right; right; decide)
    have h₂ := he (-1) (by decide) (by decide)
    apply lt_of_le_of_ne h.right_nonneg
    intro hzR
    rw [← hzR, hz (-1-1) (Or.inl (by decide))] at h₂
    norm_num at h₂
    linarith only [h₂, h.theta_pos, mul_nonneg h.nu_nonneg h₁]

end AsymmetricCertificate
end FirstFit
