import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Final observation of Section 6, for a single simultaneous deletion. -/

namespace FirstFit.DistanceWeights
open Finset

variable {α : Type} [LinearOrder α] {s t : Finset α}

/-- Position distance for distinct columns, with nearest neighbors at distance one. -/
def distance (s : Finset α) (x y : α) : ℕ :=
  (s.filter fun z => x < z ∧ z < y ∨ y < z ∧ z < x).card + 1

theorem distance_le (ht : t ⊆ s) (x y : α) :
    distance t x y ≤ distance s x y := by
  exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ ht)) 1

/-- The negative neighbor term for proposed credits c. Weights may vanish
beyond any fixed distance. The value of μ at zero is immaterial. -/
noncomputable def term (s : Finset α) (μ : ℕ → ℝ) (c : α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ s.erase x, -(μ (distance s x y) * c y)

/-- Surviving columns move no farther away. Each deleted column had
a negative proposed credit and hence contributed a nonnegative term. -/
theorem term_le (ht : t ⊆ s) {μ : ℕ → ℝ} {c : α → ℝ}
    (hn : ∀ d, 1 ≤ d → 0 ≤ μ d) (hm : AntitoneOn μ (Set.Ici 1))
    (keep : ∀ y ∈ t, 0 ≤ c y) (drop : ∀ y ∈ s, y ∉ t → c y < 0) :
    ∀ x ∈ t, term t μ c x ≤ term s μ c x := by
  intro x _
  refine le_trans (b := ∑ y ∈ t.erase x, -(μ (distance s x y) * c y)) ?_ ?_
  · apply sum_le_sum
    intro y hy
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (hm (Nat.succ_pos _) (Nat.succ_pos _) (distance_le ht x y))
      (keep y (mem_erase.mp hy).2))
  · apply sum_le_sum_of_subset_of_nonneg (erase_subset_erase x ht)
    intro y hy hd
    obtain ⟨ne, hs⟩ := mem_erase.mp hy
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn _ (Nat.succ_pos _))
      (drop y hs fun h => hd (mem_erase.mpr ⟨ne,h⟩)).le)

end FirstFit.DistanceWeights
