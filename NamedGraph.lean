import WordRun
import GraphCheck

/-!
Additional checks for Theorems 5.1 and 1.2. The graph-to-wall conversion
uses the construction of GraphCheck.grundy_bound. We pass the given word
function to the column argument. We do not use the optimized coloring bound.
-/
namespace FirstFit.Spot
open Words
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
variable {R : Word → Vector} {L θ ν μ : ℝ}

/-- Direct graph formulation of Theorem 5.1. -/
theorem graph_of_fixed (hG : GraphCheck.IsIntervalGraph G) (c : V → ℕ)
    (hc : GraphCheck.Grundy G c) (hr : Fixed R L θ ν μ)
    (ht : 0 < θ) (hl : 0 ≤ L) (hm : 0 ≤ μ) (hd : 2 * μ ≤ ν) :
    ((Finset.univ.image c).card : ℝ) ≤
      1 + (L / θ) * ((G.cliqueNum : ℝ) - 1) := by
  obtain ⟨I,h⟩ := GraphCheck.representation hG
  let W : Wall V ℝ :=
    { left := I.left, right := I.right, nonempty := I.nonempty
      col := c, m := Finset.univ.sup c
      bounds := fun v => ⟨hc.1 v, Finset.le_sup (Finset.mem_univ v)⟩
      top := by
        obtain ⟨v, _, hv⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty c
        exact ⟨v, hv.symm⟩
      proper := fun v w hne he => hc.2.1 _ _ ((h v w hne).mpr he)
      lower := by
        intro v k hp hk
        obtain ⟨w,hw,he⟩ := hc.2.2 v k hp hk
        exact ⟨w,he,(h v w hw.ne).mp hw⟩ }
  have he : W.omega = I.omega := by
    unfold Wall.omega Representation.omega
    congr 1
    ext s
    simp only [Finset.mem_filter]
    rfl
  change ((Finset.univ.image W.col).card : ℝ) ≤ _
  rw [W.number_of_colors, ← GraphCheck.omega_eq h, ← he]
  exact word_bound W hr hl ht hm hd

/-- The symmetric part of Theorem 1.2. The strict inequality comes
from the weighted tests. Only its weak form is needed in Theorem 5.1. -/
theorem graph_and_barrier (hG : GraphCheck.IsIntervalGraph G) (c : V → ℕ)
    (hc : GraphCheck.Grundy G c) (hr : Fixed R L θ ν μ)
    (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν) (hm : 0 ≤ μ) :
    ((Finset.univ.image c).card : ℝ) ≤
      1 + (L / θ) * ((G.cliqueNum : ℝ) - 1) ∧
    3 + 2 * Real.sqrt 2 ≤ L / θ := by
  have h := perHeightCertificate_barrier ((symmetric_iff ht hl hn hm).mpr ⟨R, hr⟩)
  exact ⟨graph_of_fixed hG c hc hr ht hl hm h.2.1.le, h.2.2.2.1⟩

/-- Theorem 1.1 via the supplied word function. This route does not use
any certificate lower bound or a previous interval coloring estimate. -/
theorem named_main (hG : GraphCheck.IsIntervalGraph G) (c : V → ℕ)
    (hc : GraphCheck.Grundy G c) :
    ((Finset.univ.image c).card : ℝ) ≤
      1 + (3 + 2 * Real.sqrt 2) * ((G.cliqueNum : ℝ) - 1) := by
  have hn : 2 * (1:ℝ) ≤ qStar + 1/qStar := by simpa using run_nu_ge_two qStar_pos
  have hl : 0 ≤ 1 + 1 / qStar := add_nonneg zero_le_one (one_div_pos.mpr qStar_pos).le
  rw [← runK_star]
  exact graph_of_fixed hG c hc (wordRun_fixed qStar_pos qStar_lt_one)
    (sub_pos.mpr qStar_lt_one) hl zero_le_one hn

theorem named_firstFit (hG : GraphCheck.IsIntervalGraph G) {n : ℕ}
    (arrival : Fin n ≃ V) (c : V → ℕ)
    (hc : GraphCheck.Follows G (Fin.val ∘ arrival.symm) c) :
    ((Finset.univ.image c).card : ℝ) ≤
      1 + (3 + 2 * Real.sqrt 2) * ((G.cliqueNum : ℝ) - 1) :=
  named_main hG c (GraphCheck.follows_grundy
    (Fin.val_injective.comp arrival.symm.injective) hc)

#print axioms graph_of_fixed
#print axioms graph_and_barrier
#print axioms named_main
#print axioms named_firstFit
end FirstFit.Spot
