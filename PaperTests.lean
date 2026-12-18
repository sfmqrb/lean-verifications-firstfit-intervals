import FiniteRange

namespace FirstFit.FiniteRange
open Finset

/-- The part of Lemma 6.2 needed by all three tests of Section 6.
A sole covered position is at zero. The weights either vanish there
or are symmetric about it on a symmetric row. -/
structure Tests (D : ℕ) (μ : ℕ → ℝ) (L θ ν : ℝ) : Prop where
  positive : 0 < D
  hμ : ∀ d ∈ range D, 0 ≤ μ d
  hθ : 0 < θ
  first : 0 < μ 0
  bound : ∀ {a b : ℤ}, a ≤ 0 → 0 ≤ b → ∀ w : ℤ → ℝ,
    (∀ i ∉ Icc a b, w i = 0) →
    (∀ i ∈ Icc a b, 0 ≤ w i) →
    (∀ i ∈ Icc a b, i.natAbs ≤ 1 → interp D μ w i ≤ ν * w i) →
    (∀ i ∈ Icc a b, 2 ≤ i.natAbs → ν * w i ≤ interp D μ w i) →
    (w 0 = 0 ∨ (a = -b ∧ ∀ i, w (-i) = w i)) →
    θ * ∑ i ∈ Icc a b, w i ≤ L * w 0

theorem Certificate.tests {D : ℕ} {μ : ℕ → ℝ} {L θ ν : ℝ}
    (h : Certificate D μ L θ ν) : Tests D μ L θ ν :=
  ⟨h.positive, h.hμ, h.hθ, mu_pos h, fun ha hb w hw hn hs hq _ =>
    weighted h ha hb w hw hn hs hq⟩

end FirstFit.FiniteRange
