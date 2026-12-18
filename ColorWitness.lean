import FirstFit

/-!
# A point carrying many colors in the specified interval representation

The final live column is chosen by the run process on closed subintervals.
Each color covering this point still covers it in the original intervals.
-/

namespace FirstFit.GraphCheck
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (I : V → Set ℝ) (hn : ∀ v, (I v).Nonempty) (ho : ∀ v, (I v).OrdConnected)
    (he : ∀ v w, v ≠ w → (G.Adj v w ↔ (I v ∩ I w).Nonempty))
    (c : V → ℕ)

include hn ho he

/-- Keep the column's actual color count in the final potential inequality. -/
theorem color_witness_mul (hc : Grundy G c) :
    ∃ x : ℝ, ((Finset.univ.image c).card : ℝ) - 1 ≤
      (3 + 2 * Real.sqrt 2) *
        ((((Finset.univ.filter fun v => x ∈ I v).image c).card : ℝ) - 1) := by
  obtain ⟨R, sub, meet⟩ := closed_subintervals I hn ho
  have h : Represents R G := fun v w hne => (he v w hne).trans (meet v w).symm
  let W : Wall V ℝ :=
    { left := R.left, right := R.right, nonempty := R.nonempty
      col := c, m := Finset.univ.sup c
      bounds := fun v => ⟨hc.1 v, Finset.le_sup (Finset.mem_univ v)⟩
      top := by
        obtain ⟨v, _, hv⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty c
        exact ⟨v, hv.symm⟩
      proper := fun v w hne hw => hc.2.1 _ _ ((h v w hne).mpr hw)
      lower := by
        intro v k hp hk
        obtain ⟨w, hw, eq⟩ := hc.2.2 v k hp hk
        exact ⟨w, eq, (h v w hw.ne).mp hw⟩ }
  obtain ⟨x, _, _, _, _, pos, bound⟩ := W.runProcess_witness qStar_pos qStar_lt_one
  have charge : (W.m : ℝ) - 1 ≤ (3 + 2 * Real.sqrt 2) * (W.load x W.m - 1) := by
    rw [← runK_star, runK, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr qStar_lt_one),
      mul_comm]
    exact sub_nonneg.mp (pos.trans bound)
  refine ⟨x, ?_⟩
  rw [show (Finset.univ.image c).card = W.m from W.number_of_colors]
  refine charge.trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity))
  unfold Wall.load
  rw [Finset.sum_boole, Nat.cast_le]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨v, hv, hx⟩ := (Finset.mem_filter.mp hk).2
  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub v hx⟩, hv⟩

/-- The colors are counted by the image of the covering vertices in the given family. -/
theorem color_witness (hc : Grundy G c) :
    ∃ x : ℝ, 1 + (((Finset.univ.image c).card : ℝ) - 1) / (3 + 2 * Real.sqrt 2) ≤
      (((Finset.univ.filter fun v => x ∈ I v).image c).card : ℝ) := by
  obtain ⟨x, hx⟩ := color_witness_mul I hn ho he c hc
  refine ⟨x, ?_⟩
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity), mul_comm]
  exact hx

omit hn ho he in
/-- Section 7. Every order gives a feasible Grundy coloring with the stated factor. -/
theorem approximation (hG : IsIntervalGraph G) {rank : V → ℕ}
    (hr : Function.Injective rank) (hc : Follows G rank c) :
    Grundy G c ∧ G.cliqueNum ≤ (Finset.univ.image c).card ∧
    (Finset.univ.image c).card ≤ chiFF G ∧
    (chiFF G : ℝ) < (3 + 2 * Real.sqrt 2) * (G.cliqueNum : ℝ) := by
  obtain ⟨R, h⟩ := representation hG
  refine ⟨follows_grundy hr hc, ?_⟩
  rw [← omega_eq h, chiFF_eq h, (follows_iff h rank c).mp hc]
  refine ⟨R.omega_le_color_count _ (R.firstFit_proper rank hr), R.firstFit_le_chiFF rank hr, ?_⟩
  exact (div_lt_iff₀ (by exact_mod_cast clique_positive R : 0 < (R.omega : ℝ))).mp (ratio_strict R)

#print axioms approximation
#print axioms color_witness_mul
#print axioms color_witness

end FirstFit.GraphCheck
