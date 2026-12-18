import Greedy

/-!
# Optimal offline coloring of interval graphs

Process vertices by nondecreasing left endpoint, using a finite tie breaker.
All earlier neighbors of the current vertex cover its left endpoint. This
proves that the best offline coloring uses exactly the clique number and
that the clique number is attained at a common point.
-/

open scoped Classical

namespace FirstFit.Representation

variable {V α : Type} [LinearOrder α] (G : Representation V α)

/-- Properness of a coloring, with adjacent vertices required to differ. -/
def Proper (color : V → ℕ) : Prop :=
  ∀ v w, v ≠ w → G.meets v w → color v ≠ color w

variable [Fintype V]

/-- Every proper coloring uses at least one distinct color per clique member. -/
theorem omega_le_color_count (color : V → ℕ) (hp : G.Proper color) :
    G.omega ≤ (Finset.univ.image color).card := by
  unfold omega
  apply Finset.sup_le
  intro s hs
  have hcl := (Finset.mem_filter.mp hs).2
  have hinj : Set.InjOn color ↑s := by
    intro x hx y hy he
    by_contra hxy
    exact hp x y hxy (hcl x hx y hy hxy) he
  calc
    s.card = (s.image color).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ s))

/-- The set of vertices whose intervals contain x. -/
noncomputable def atPoint (x : α) : Finset V :=
  Finset.univ.filter fun v => G.left v ≤ x ∧ x ≤ G.right v

theorem atPoint_le (x : α) : (G.atPoint x).card ≤ G.omega := by
  unfold omega
  apply Finset.le_sup
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  intro v hv w hw _
  exact ⟨x, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩

/-- The number of vertices with strictly smaller left endpoint. -/
def before (v : V) : ℕ := (Finset.univ.filter fun w => G.left w < G.left v).card

theorem before_lt {v w : V} (h : G.left v < G.left w) : G.before v < G.before w := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hu).2).trans h⟩
  · intro hsub
    have hv := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    exact (lt_irrefl (G.left v)) (Finset.mem_filter.mp hv).2

/-- Ranks are strictly ordered even when some intervals are identical. -/
noncomputable def leftRank (v : V) : ℕ :=
  G.before v * Fintype.card V + (Fintype.equivFin V v).val

theorem leftRank_lt {v w : V} (h : G.left v < G.left w) : G.leftRank v < G.leftRank w := by
  calc
    G.leftRank v < G.before v * Fintype.card V + Fintype.card V :=
      Nat.add_lt_add_left (Fintype.equivFin V v).isLt _
    _ = (G.before v + 1) * Fintype.card V := (Nat.succ_mul _ _).symm
    _ ≤ G.before w * Fintype.card V := Nat.mul_le_mul_right _ (G.before_lt h)
    _ ≤ G.leftRank w := Nat.le_add_right _ _

theorem leftRank_injective : Function.Injective G.leftRank := by
  intro v w he
  have hl : G.left v = G.left w := by
    rcases lt_trichotomy (G.left v) (G.left w) with h | h | h
    · exact ((G.leftRank_lt h).ne he).elim
    · exact h
    · exact ((G.leftRank_lt h).ne he.symm).elim
  unfold leftRank before at he
  rw [hl] at he
  exact (Fintype.equivFin V).injective (Fin.val_injective (Nat.add_left_cancel he))

/-- The vertex itself and all lower-color witnesses share its left endpoint. -/
theorem firstFit_le_atPoint (v : V) :
    G.firstFit G.leftRank v ≤ (G.atPoint (G.left v)).card := by
  have hs : Finset.Icc 1 (G.firstFit G.leftRank v) ⊆
      (G.atPoint (G.left v)).image (G.firstFit G.leftRank) := by
    intro c hc
    obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hc
    rcases hle.eq_or_lt with he | hlt
    · exact Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, G.nonempty v⟩, he.symm⟩
    · obtain ⟨w, hw, ⟨p, ⟨hvp, _⟩, ⟨_, hpw⟩⟩, hcol⟩ :=
        G.firstFit_lower G.leftRank v c hp hlt
      have hleft : G.left w ≤ G.left v :=
        le_of_not_gt fun h => not_le_of_gt (G.leftRank_lt h) hw.le
      exact Finset.mem_image.mpr ⟨w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft, hvp.trans hpw⟩, hcol⟩
  have h := (Finset.card_le_card hs).trans Finset.card_image_le
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h

variable [Nonempty V]

/-- First-Fit in left-endpoint order is optimal. -/
theorem leftRank_optimal :
    (Finset.univ.image (G.firstFit G.leftRank)).card = G.omega := by
  refine le_antisymm ?_ (G.omega_le_color_count _
    (G.firstFit_proper G.leftRank G.leftRank_injective))
  rw [G.firstFit_color_count G.leftRank G.leftRank_injective]
  exact Finset.sup_le fun v _ => (G.firstFit_le_atPoint v).trans (G.atPoint_le _)

/-- The minimum palette size over all proper colorings is exactly ω. -/
theorem offline_optimum :
    IsLeast {n : ℕ | ∃ color : V → ℕ, G.Proper color ∧ (Finset.univ.image color).card = n}
      G.omega := by
  constructor
  · exact ⟨_, G.firstFit_proper G.leftRank G.leftRank_injective, G.leftRank_optimal⟩
  · rintro _ ⟨color, hp, rfl⟩
    exact G.omega_le_color_count color hp

/-- The optimal offline palette size lower-bounds the worst First-Fit order. -/
theorem omega_le_chiFF : G.omega ≤ G.chiFF := by
  rw [← G.leftRank_optimal]
  exact G.firstFit_le_chiFF G.leftRank G.leftRank_injective

/-- The clique number is the maximum number of intervals sharing a point.
An endpoint of one of the given intervals attains this maximum. -/
theorem omega_at_left :
    ∃ v, (G.atPoint (G.left v)).card = G.omega := by
  obtain ⟨v, -, hv⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (G.firstFit G.leftRank)
  have he := G.leftRank_optimal
  rw [G.firstFit_color_count G.leftRank G.leftRank_injective, hv] at he
  exact ⟨v, le_antisymm (G.atPoint_le _) (he.ge.trans (G.firstFit_le_atPoint v))⟩

end FirstFit.Representation
