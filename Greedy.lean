import Geometry
import Mathlib.Data.Fintype.EquivFin

/-!
# First-Fit and Grundy colorings

An arrival order is an injective natural-valued rank. Only comparisons of ranks
matter. The recursive coloring chooses the least positive color absent from
the earlier neighbors. Every such coloring gives a wall, and every wall is
reproduced by ordering vertices by color and breaking ties arbitrarily.
-/

open scoped Classical

namespace FirstFit

/-- A family of nonempty closed intervals before any colors have been assigned. -/
structure Representation (V α : Type) [LinearOrder α] where
  left : V → α
  right : V → α
  nonempty : ∀ v, left v ≤ right v

namespace Representation

variable {V α : Type} [LinearOrder α] (G : Representation V α)

/-- The two intervals have a common point. -/
def meets (v w : V) : Prop := ∃ p, (G.left v ≤ p ∧ p ≤ G.right v) ∧
  (G.left w ≤ p ∧ p ≤ G.right w)

theorem meets_symm {v w : V} (h : G.meets v w) : G.meets w v := by
  obtain ⟨p, hv, hw⟩ := h
  exact ⟨p, hw, hv⟩

/-- Positive colors not yet used at an earlier neighbor of v. -/
def available (rank color : V → ℕ) (v : V) : Set ℕ :=
  {c | 1 ≤ c ∧ ∀ w, rank w < rank v → G.meets v w → color w ≠ c}

variable [Fintype V]

/-- Clique number of the uncolored interval graph. -/
noncomputable def omega : ℕ :=
  (Finset.univ.powerset.filter fun s : Finset V =>
    ∀ v ∈ s, ∀ w ∈ s, v ≠ w → G.meets v w).sup Finset.card

private theorem exists_available (rank color : V → ℕ) (v : V) :
    ∃ c, c ∈ G.available rank color v := by
  refine ⟨Finset.univ.sup color + 1, Nat.succ_pos _, ?_⟩
  intro w _ _
  exact (Nat.lt_succ_of_le (Finset.le_sup (f := color) (Finset.mem_univ w))).ne

/-- Use the least free positive integer. A rank comparison ensures that only
recursive calls at smaller ranks contribute to this choice. -/
noncomputable def firstFit (rank : V → ℕ) (v : V) : ℕ :=
  Nat.find (G.exists_available rank
    (fun w => if _h : rank w < rank v then firstFit rank w else 0) v)
termination_by rank v

/-- First-Fit uses the least available color for every vertex. -/
theorem firstFit_isLeast (rank : V → ℕ) (v : V) :
    IsLeast (G.available rank (G.firstFit rank) v) (G.firstFit rank v) := by
  let f := fun w => if rank w < rank v then G.firstFit rank w else 0
  have he : G.available rank (G.firstFit rank) v = G.available rank f v := by
    ext c
    simp only [available, Set.mem_setOf_eq, f]
    constructor
    · rintro ⟨hc, h⟩
      exact ⟨hc, fun w hw hm => by simpa [hw] using h w hw hm⟩
    · rintro ⟨hc, h⟩
      exact ⟨hc, fun w hw hm => by simpa [hw] using h w hw hm⟩
  rw [he]
  have eq : G.firstFit rank v = Nat.find (G.exists_available rank f v) := by
    rw [firstFit]
  rw [eq]
  exact ⟨Nat.find_spec _, fun _ hc => Nat.find_min' _ hc⟩

/-- Every smaller positive color is witnessed at an earlier neighbor. -/
theorem firstFit_lower (rank : V → ℕ) (v : V) (h : ℕ) (hp : 1 ≤ h)
    (hlt : h < G.firstFit rank v) :
    ∃ w, rank w < rank v ∧ G.meets v w ∧ G.firstFit rank w = h := by
  by_contra hn
  apply (not_le_of_gt hlt)
  exact (G.firstFit_isLeast rank v).2
    ⟨hp, fun w hw hm he => hn ⟨w, hw, hm, he⟩⟩

theorem firstFit_proper (rank : V → ℕ) (hr : Function.Injective rank)
    (v w : V) (hne : v ≠ w) (hm : G.meets v w) :
    G.firstFit rank v ≠ G.firstFit rank w := by
  rcases lt_or_gt_of_ne (hr.ne hne) with h | h
  · exact (G.firstFit_isLeast rank w).1.2 v h (G.meets_symm hm)
  · exact ((G.firstFit_isLeast rank v).1.2 w h hm).symm

variable [Nonempty V]

/-- A First-Fit coloring of a nonempty interval graph is a Grundy coloring.
The height is the maximum of the actual colors returned by First-Fit. -/
noncomputable def greedyWall (rank : V → ℕ) (hr : Function.Injective rank) : Wall V α where
  left := G.left
  right := G.right
  nonempty := G.nonempty
  col := G.firstFit rank
  m := Finset.univ.sup (G.firstFit rank)
  bounds := fun v => ⟨(G.firstFit_isLeast rank v).1.1, Finset.le_sup (Finset.mem_univ v)⟩
  top := by
    obtain ⟨v, _, hv⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (G.firstFit rank)
    exact ⟨v, hv.symm⟩
  proper := G.firstFit_proper rank hr
  lower := by
    intro v h hp hlt
    obtain ⟨w, _, hm, hw⟩ := G.firstFit_lower rank v h hp hlt
    exact ⟨w, hw, hm⟩

@[simp] theorem greedyWall_omega (rank : V → ℕ) (hr : Function.Injective rank) :
    (G.greedyWall rank hr).omega = G.omega := by
  unfold Wall.omega omega
  congr 1
  ext s
  simp only [Finset.mem_filter]
  rfl

@[simp] theorem greedyWall_m (rank : V → ℕ) (hr : Function.Injective rank) :
    (G.greedyWall rank hr).m = Finset.univ.sup (G.firstFit rank) := rfl

end Representation

namespace Wall

variable {V α : Type} [LinearOrder α] (G : Wall V α)

/-- Forget the colors of a wall. -/
def toRepresentation : Representation V α :=
  ⟨G.left, G.right, G.nonempty⟩

variable [Fintype V]

/-- There are no gaps in the palette of a Grundy coloring. -/
theorem colors_eq : Finset.univ.image G.col = Finset.Icc 1 G.m := by
  ext c
  constructor
  · intro hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr (G.bounds v)
  · intro hc
    obtain ⟨v, hv⟩ := G.top
    obtain ⟨hp, hm⟩ := Finset.mem_Icc.mp hc
    obtain ⟨w, hw, _⟩ := G.witness v c hp (hm.trans hv.ge)
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩

theorem number_of_colors : (Finset.univ.image G.col).card = G.m := by
  rw [G.colors_eq, Nat.card_Icc, Nat.add_sub_cancel]

/-- Any ordering by nondecreasing color recovers the given Grundy coloring.
The order is allowed to break ties arbitrarily. -/
theorem firstFit_eq_of_color_order (rank : V → ℕ)
    (horder : ∀ v w, G.col v < G.col w → rank v < rank w) :
    G.toRepresentation.firstFit rank = G.col := by
  suffices h : ∀ n, ∀ v, rank v = n → G.toRepresentation.firstFit rank v = G.col v from
    funext fun v => h (rank v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    apply (G.toRepresentation.firstFit_isLeast rank v).unique
    constructor
    · refine ⟨(G.bounds v).1, ?_⟩
      intro w hw hm
      have hne : w ≠ v := fun eq => (ne_of_lt hw) (congrArg rank eq)
      rw [ih (rank w) (hw.trans_eq hv) w rfl]
      exact (G.proper v w hne.symm hm).symm
    · intro c hc
      by_contra! hlt
      obtain ⟨w, heq, hm⟩ := G.lower v c hc.1 hlt
      have hw := horder w v (heq.trans_lt hlt)
      exact hc.2 w hw hm ((ih (rank w) (hw.trans_eq hv) w rfl).trans heq)

/-- A rank encoding lexicographic order by color and a finite tie breaker. -/
noncomputable def colorRank (v : V) : ℕ :=
  G.col v * Fintype.card V + (Fintype.equivFin V v).val

theorem colorRank_lt (v w : V) (h : G.col v < G.col w) :
    G.colorRank v < G.colorRank w := by
  calc
    G.colorRank v < G.col v * Fintype.card V + Fintype.card V :=
      Nat.add_lt_add_left (Fintype.equivFin V v).isLt _
    _ = (G.col v + 1) * Fintype.card V := (Nat.succ_mul _ _).symm
    _ ≤ G.col w * Fintype.card V := Nat.mul_le_mul_right _ h
    _ ≤ G.colorRank w := Nat.le_add_right _ _

theorem colorRank_injective : Function.Injective G.colorRank := by
  intro v w h
  rcases lt_trichotomy (G.col v) (G.col w) with h' | h' | h'
  · exact ((G.colorRank_lt v w h').ne h).elim
  · unfold colorRank at h
    rw [h'] at h
    exact (Fintype.equivFin V).injective (Fin.val_injective (Nat.add_left_cancel h))
  · exact ((G.colorRank_lt w v h').ne h.symm).elim

/-- Converse. Every wall is produced by First-Fit for some arrival order. -/
theorem exists_firstFit :
    ∃ rank : V → ℕ, Function.Injective rank ∧ G.toRepresentation.firstFit rank = G.col :=
  ⟨G.colorRank, G.colorRank_injective, G.firstFit_eq_of_color_order G.colorRank G.colorRank_lt⟩

end Wall

namespace Representation

variable {V α : Type} [LinearOrder α] [Fintype V] [Nonempty V] (G : Representation V α)

/-- The actual number of colors used equals the maximum returned color. -/
theorem firstFit_color_count (rank : V → ℕ) (hr : Function.Injective rank) :
    (Finset.univ.image (G.firstFit rank)).card = Finset.univ.sup (G.firstFit rank) :=
  (G.greedyWall rank hr).number_of_colors

/-- All numbers of colors realizable by First-Fit on this representation. -/
def firstFitCounts : Set ℕ :=
  {m | ∃ rank : V → ℕ, Function.Injective rank ∧
    (Finset.univ.image (G.firstFit rank)).card = m}

/-- Worst-case number of colors over all arrival orders. -/
noncomputable def chiFF : ℕ := sSup G.firstFitCounts

omit [Nonempty V] in
theorem firstFitCounts_nonempty : G.firstFitCounts.Nonempty := by
  let rank : V → ℕ := Fin.val ∘ Fintype.equivFin V
  exact ⟨_, rank, Fin.val_injective.comp (Fintype.equivFin V).injective, rfl⟩

omit [Nonempty V] in
theorem firstFitCounts_bddAbove : BddAbove G.firstFitCounts := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨rank, _, rfl⟩
  exact Finset.card_image_le.trans Finset.card_univ.le

omit [Nonempty V] in
/-- Some order actually uses the supremal number of colors. -/
theorem chiFF_attained :
    ∃ rank : V → ℕ, Function.Injective rank ∧
      (Finset.univ.image (G.firstFit rank)).card = G.chiFF :=
  Nat.sSup_mem G.firstFitCounts_nonempty G.firstFitCounts_bddAbove

omit [Nonempty V] in
theorem firstFit_le_chiFF (rank : V → ℕ) (hr : Function.Injective rank) :
    (Finset.univ.image (G.firstFit rank)).card ≤ G.chiFF :=
  le_csSup G.firstFitCounts_bddAbove ⟨rank, hr, rfl⟩

/-- Equivalently, χ_FF is the largest height of any Grundy coloring of G. -/
theorem chiFF_isGreatest_grundy :
    IsGreatest {m : ℕ | ∃ W : Wall V α, W.toRepresentation = G ∧ W.m = m} G.chiFF := by
  constructor
  · obtain ⟨rank, hr, hc⟩ := G.chiFF_attained
    exact ⟨G.greedyWall rank hr, rfl, ((G.greedyWall rank hr).number_of_colors).symm.trans hc⟩
  · rintro _ ⟨W, he, rfl⟩
    obtain ⟨rank, hr, hc⟩ := W.exists_firstFit
    have h := G.firstFit_le_chiFF rank hr
    rw [← he, hc, W.number_of_colors] at h
    rw [← he]
    exact h

end Representation

end FirstFit
