import GraphCheck

/-! Two failures of the graph bound with one hypothesis removed at a time. -/

namespace FirstFit.GraphAttacks
open GraphCheck

abbrev Vertex := Fin 7 × Bool

/-- The crown graph obtained by removing a perfect matching from K₇,₇. -/
def crown : SimpleGraph Vertex :=
  ⟨fun v w => v.1 ≠ w.1 ∧ v.2 ≠ w.2, fun _ _ h => ⟨h.1.symm, h.2.symm⟩,
    fun _ h => h.1 rfl⟩

def rank (v : Vertex) : ℕ := 2 * v.1.val + if v.2 then 1 else 0
def paint (v : Vertex) : ℕ := v.1.val + 1

theorem rank_injective : Function.Injective rank := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  cases b <;> cases d <;> simp [rank] at h ⊢ <;> omega

theorem crown_follows : Follows crown rank paint := by
  intro v
  constructor
  · exact ⟨Nat.succ_pos _, fun _ hw _ he => hw.1 (Fin.ext (Nat.succ.inj he).symm)⟩
  · intro k hk
    by_contra! h
    have hp := hk.1
    unfold paint at h
    let w : Vertex := (⟨k - 1, by omega⟩, !v.2)
    have ha : crown.Adj v w := by
      refine ⟨fun he => ?_, by simp [w]⟩
      have eq : v.1.val = k - 1 := congrArg Fin.val he
      omega
    apply hk.2 w ha
    · simp only [rank, w]
      split_ifs <;> omega
    · simp only [paint, w]
      omega

theorem crown_cliqueNum : crown.cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨s,hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := crown)
    have hi : Set.InjOn Prod.snd (s : Set Vertex) := by
      intro x hx y hy he
      by_contra hn
      exact (hs.isClique hx hy hn).2 he
    rw [← hs.card_eq, ← Finset.card_image_of_injOn hi]
    simpa using Finset.card_le_univ (s.image Prod.snd)
  · let t : Finset Vertex := {(0,false), (1,true)}
    have ht : crown.IsClique (t : Set Vertex) := by
      simp only [t, Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
      exact fun _ => ⟨by decide, by decide⟩
    exact (show 2 = t.card by decide).trans_le (SimpleGraph.IsClique.card_le_cliqueNum (tc := ht))

/-- Consecutive pairs (2i, 2i+1) in the arrival order are matched nonedges, each using a fresh color. -/
theorem crown_counterexample :
    Function.Injective rank ∧ Follows crown rank paint ∧ crown.cliqueNum = 2 ∧
    (Finset.univ.image paint).card = 7 ∧
    1 + (3 + 2 * Real.sqrt 2) * ((crown.cliqueNum : ℝ) - 1) <
      ((Finset.univ.image paint).card : ℝ) ∧ ¬ IsIntervalGraph crown := by
  have hc : (Finset.univ.image paint).card = 7 := by decide
  refine ⟨rank_injective, crown_follows, crown_cliqueNum, hc, ?_⟩
  suffices h : 1 + (3 + 2 * Real.sqrt 2) * ((crown.cliqueNum : ℝ) - 1) <
      ((Finset.univ.image paint).card : ℝ) from
    ⟨h, fun hi => (not_le_of_gt h) (GraphCheck.firstFit_bound hi _ _ rank_injective crown_follows)⟩
  rw [crown_cliqueNum, hc]
  norm_num
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- With zero vertices the number of colors is zero but the right side is negative. -/
theorem empty_counterexample :
    let G : SimpleGraph (Fin 0) := ⊥
    let f : Fin 0 → ℕ := Fin.val
    IsIntervalGraph G ∧ Function.Injective f ∧ Follows G f f ∧
      1 + (3 + 2 * Real.sqrt 2) * ((G.cliqueNum : ℝ) - 1) <
        ((Finset.univ.image f).card : ℝ) := by
  intro G f
  refine ⟨⟨fun _ => ∅, fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩,
    Fin.val_injective, fun v => Fin.elim0 v, ?_⟩
  obtain ⟨s,hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
  have hz : s.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_univ s).trans (by simp))
  rw [← hs.card_eq, hz]
  norm_num
  linarith [Real.sqrt_nonneg 2]

end FirstFit.GraphAttacks
