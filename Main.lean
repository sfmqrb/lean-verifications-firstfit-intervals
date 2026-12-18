import Trajectory

/-!
# The main theorem

The bound is on the number of *distinct actual colors*. Both the coloring
and its load bound are derived from the endpoints and an arbitrary arrival
order. The finite case includes singleton intervals and coincident endpoints.
-/
open scoped Classical
namespace FirstFit
noncomputable section
variable {V α : Type} [Fintype V] [LinearOrder α]

theorem Wall.parametric (G : Wall V α) {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    (G.m : ℝ) ≤ 1 + runK q * ((G.omega : ℝ) - 1) := by
  exact G.trajectory_bound (runRate q) (L := 1+1/q) (θ := 1-q) (ν := q+1/q) (μ := 1)
    (fun s C _ => run_cert hq h1 s C) (by positivity) (sub_pos.mpr h1)
    zero_le_one (by simpa using run_nu_ge_two hq)

/-- Theorem 1.1 for any Grundy coloring, with no certificate assumption. -/
theorem grundy_bound (G : Wall V α) :
    (G.m : ℝ) ≤ 1 + (3 + 2 * Real.sqrt 2) * ((G.omega : ℝ) - 1) := by
  simpa only [runK_star] using G.parametric qStar_pos qStar_lt_one

/-- Exact factor 6 worked example in Section 2. -/
theorem half_bound (G : Wall V α) :
    (G.m : ℝ) ≤ 1 + 6 * ((G.omega : ℝ) - 1) := by
  simpa only [runK_half] using G.parametric (q := 1/2) (by norm_num) (by norm_num)

variable [Nonempty V]

/-- First-Fit run in any order, counting the image of the recursive coloring. -/
theorem firstFit_bound (G : Representation V α) (rank : V → ℕ)
    (hr : Function.Injective rank) :
    ((Finset.univ.image (G.firstFit rank)).card : ℝ) ≤
      1 + (3 + 2 * Real.sqrt 2) * ((G.omega : ℝ) - 1) := by
  rw [G.firstFit_color_count rank hr]
  simpa only [Representation.greedyWall_m, Representation.greedyWall_omega]
    using grundy_bound (G.greedyWall rank hr)

theorem chiFF_bound (G : Representation V α) :
    (G.chiFF : ℝ) ≤ 1 + (3 + 2 * Real.sqrt 2) * ((G.omega : ℝ) - 1) := by
  obtain ⟨rank, hr, he⟩ := G.chiFF_attained
  rw [← he]
  exact firstFit_bound G rank hr

theorem clique_positive (G : Representation V α) : 0 < G.omega := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h : ({v} : Finset V) ∈ (Finset.univ.powerset.filter fun s : Finset V =>
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.meets x y) := by simp
  have ht := Finset.le_sup (f := Finset.card) h
  rw [Finset.card_singleton] at ht
  exact ht

theorem ratio_strict (G : Representation V α) :
    (G.chiFF : ℝ) / G.omega < 3 + 2 * Real.sqrt 2 := by
  have h : 0 < (G.omega : ℝ) := by exact_mod_cast clique_positive G
  rw [div_lt_iff₀ h]
  linarith only [chiFF_bound G, Real.sqrt_nonneg 2]

/-- All finite nonempty families of closed real intervals, over every
finite vertex type. Multiple vertices may have identical intervals. -/
def ratios : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Representation W ℝ),
    r = (G.chiFF : ℝ) / G.omega}

theorem performance_bound :
    sSup ratios ≤ 3 + 2 * Real.sqrt 2 ∧ 3 + 2 * Real.sqrt 2 < (5.83 : ℝ) := by
  constructor
  · apply csSup_le
    · let G : Representation Unit ℝ := ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩
      exact ⟨_, Unit, inferInstance, inferInstance, G, rfl⟩
    · rintro _ ⟨W, f, n, G, rfl⟩
      exact (ratio_strict G).le
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end
end FirstFit
