import Barrier

/-!
# Negative controls for the hypotheses of Theorem 6.1

Each switch removes one of the two sign conditions. The row domain,
zero padding and inequalities at every position are unchanged. The
counterexamples below work for all finite rows with a covered position.
-/

namespace FirstFit.SignTests

def Test (safe quiet : Bool) (L θ ν μ : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ L ∧ 0 ≤ ν ∧ 0 ≤ μ ∧
  ∀ (a b : ℤ) (C : ℤ → Bool),
    (∀ i, C i = true → a ≤ i ∧ i ≤ b) →
    (∃ i, C i = true) →
    ∃ r : ℤ → ℝ,
      (∀ i, (i < a ∨ b < i) → r i = 0) ∧
      (safe = true → ∀ i, a ≤ i → i ≤ b →
        (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) → 0 ≤ r i) ∧
      (quiet = true → ∀ i, a ≤ i → i ≤ b →
        C (i-1) = false → C i = false → C (i+1) = false → r i ≤ 0) ∧
      (∀ i, a ≤ i → i ≤ b →
        ν * r i - μ * (r (i-1) + r (i+1)) ≤ (if C i then L else 0) - θ)

/-- Restoring both switches gives precisely the original condition. -/
theorem both_iff {L θ ν μ : ℝ} :
    Test true true L θ ν μ ↔ PerHeightCertificate L θ ν μ := by
  constructor
  · rintro ⟨ht, hL, hn, hm, row⟩
    refine ⟨ht, hL, hn, hm, ?_⟩
    intro a b C hc he
    obtain ⟨r, hz, hs, hq, hb⟩ := row a b C hc he
    exact ⟨r, hz, hs rfl, hq rfl, hb⟩
  · intro h
    refine ⟨h.theta_pos, h.lambda_nonneg, h.nu_nonneg, h.mu_nonneg, ?_⟩
    intro a b C hc he
    obtain ⟨r, hz, hs, hq, hb⟩ := h.row a b C hc he
    exact ⟨r, hz, fun _ => hs, fun _ => hq, hb⟩

/-- If quiet positions may gain, paying every position +1 suffices.
An uncovered position must have a neighbor, even at the boundary. -/
theorem omit_quiet : Test true false 1 1 0 1 ∧ ¬ Test true true 1 1 0 1 := by
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro a b C hc he
    let r : ℤ → ℝ := fun i => if a ≤ i ∧ i ≤ b then 1 else 0
    have h (i) : 0 ≤ r i := by unfold r; split <;> norm_num
    refine ⟨r, fun i ho => if_neg (by omega), fun _ i _ _ _ => h i,
      fun e => by contradiction, ?_⟩
    intro i hi hj
    by_cases hm : C i = true
    · rw [if_pos hm]
      linarith only [h (i-1), h (i+1)]
    rw [if_neg hm]
    obtain ⟨j, hjc⟩ := he
    have hjb := hc j hjc
    have hne : i ≠ j := fun e => hm (e.symm ▸ hjc)
    rcases lt_or_gt_of_ne hne with lt | gt
    · have hx : r (i+1) = 1 := if_pos (by omega)
      linarith only [h (i-1), hx]
    · have hx : r (i-1) = 1 := if_pos (by omega)
      linarith only [h (i+1), hx]
  · intro h
    -- The endpoint of C S Q Q would force its quiet neighbor to gain.
    obtain ⟨r, hz, _, hq, hb⟩ := (both_iff.mp h).row 0 3 (fun i => decide (i = 0))
      (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
    have h₂ := hq 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := hb 3 (by decide) (by decide)
    have h₄ := hz 4 (by decide)
    norm_num at h₃
    linarith only [h₂, h₃, h₄]

/-- If covered and supported positions may lose, charging every
position one unit allows λ = 0, even though ν > 2μ. -/
theorem omit_safe : Test false true 0 1 3 1 ∧ ¬ Test true true 0 1 3 1 := by
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro a b C _ _
    let r : ℤ → ℝ := fun i => if a ≤ i ∧ i ≤ b then -1 else 0
    have h (i) : -1 ≤ r i ∧ r i ≤ 0 := by unfold r; split <;> norm_num
    refine ⟨r, fun i ho => if_neg (by omega), fun e => by contradiction,
      fun _ i _ _ _ _ _ => (h i).2, ?_⟩
    intro i hi hj
    have hx : r i = -1 := if_pos ⟨hi, hj⟩
    rw [ite_self]
    linarith only [hx, (h (i-1)).1, (h (i+1)).1]
  · intro h
    -- A singleton C would have to lose.
    obtain ⟨r, hz, hs, _, hb⟩ := (both_iff.mp h).row 0 0 (fun i => decide (i = 0))
      (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
    have h₀ := hs 0 (by decide) (by decide) (by decide)
    have hc := hb 0 (by decide) (by decide)
    norm_num at hc
    linarith only [hc, h₀, hz (-1) (by decide), hz 1 (by decide)]

end FirstFit.SignTests
