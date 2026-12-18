import Geometry
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval

/-!
# Realizing prescribed coverage and computing the clique number

A finite ordered set and a nonempty subset prescribe an entire second row.
The sum type distinguishes vertices with identical intervals.  The final
section proves the interval Helly property directly at a left endpoint.
-/

open scoped Classical

namespace FirstFit

variable {α : Type} [LinearOrder α]

namespace Realization

variable {s C : Finset α}

/-- The first summand has one color-1 vertex per column.
The second summand has one color-2 vertex per prescribed cover. -/
def point (v : ↥s ⊕ ↥C) : α :=
  Sum.elim Subtype.val Subtype.val v

def paint (v : ↥s ⊕ ↥C) : ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 2) v

/-- Every interval in this wall is a singleton. -/
def twoColor (hsub : C ⊆ s) (hne : C.Nonempty) : Wall (↥s ⊕ ↥C) α where
  left := point
  right := point
  nonempty := fun _ => le_rfl
  col := paint
  m := 2
  bounds := by
    intro v
    cases v <;> simp [paint]
  top := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  proper := by
    intro v w hne'
    rintro ⟨p, hv, hw⟩
    have heq : point v = point w :=
      (le_antisymm hv.1 hv.2).trans (le_antisymm hw.1 hw.2).symm
    intro hc
    apply hne'
    cases v <;> cases w
    · exact congrArg Sum.inl (Subtype.ext heq)
    · simp [paint] at hc
    · simp [paint] at hc
    · exact congrArg Sum.inr (Subtype.ext heq)
  lower := by
    intro v h hpos hlt
    cases v with
    | inl x =>
      change h < 1 at hlt
      exact (not_lt_of_ge hpos hlt).elim
    | inr x =>
      change h < 2 at hlt
      have hh : h = 1 := by omega
      subst h
      exact ⟨Sum.inl ⟨x.val, hsub x.property⟩, rfl, x.val,
        ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

theorem contains_iff (hsub : C ⊆ s) (hne : C.Nonempty) (v : ↥s ⊕ ↥C) (x : α) :
    (twoColor hsub hne).contains v x ↔ point v = x :=
  ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem row_one (hsub : C ⊆ s) (hne : C.Nonempty) (x : α) :
    (twoColor hsub hne).covered 1 x ↔ x ∈ s := by
  constructor
  · rintro ⟨v, hc, hv⟩
    rw [contains_iff] at hv
    rw [← hv]
    cases v with
    | inl y => exact y.property
    | inr y => exact hsub y.property
  · intro hx
    exact ⟨Sum.inl ⟨x, hx⟩, rfl, le_rfl, le_rfl⟩

theorem row_two (hsub : C ⊆ s) (hne : C.Nonempty) (x : α) :
    (twoColor hsub hne).covered 2 x ↔ x ∈ C := by
  constructor
  · rintro ⟨v, hc, hv⟩
    rw [contains_iff] at hv
    rw [← hv]
    cases v with
    | inl y => exact (show (1 : ℕ) ≠ 2 by decide) hc |>.elim
    | inr y => exact y.property
  · intro hx
    exact ⟨Sum.inr ⟨x, hx⟩, rfl, le_rfl, le_rfl⟩

theorem columns (hsub : C ⊆ s) (hne : C.Nonempty) :
    Finset.univ.image (twoColor hsub hne).left = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    cases v with
    | inl y => exact y.property
    | inr y => exact hsub y.property
  · intro hx
    exact Finset.mem_image.mpr ⟨Sum.inl ⟨x, hx⟩, Finset.mem_univ _, rfl⟩

theorem initial (hsub : C ⊆ s) (hne : C.Nonempty) :
    (Finset.univ.image (twoColor hsub hne).left).filter
      ((twoColor hsub hne).covered 1) = s := by
  rw [columns]
  ext x
  simp only [Finset.mem_filter, row_one, and_self]

end Realization

/-- Section 4.  The covered predicate fixes both supported and quiet positions
through `NearCover` on the same initial set. -/
theorem realize_row {s C : Finset α} (hsub : C ⊆ s) (hne : C.Nonempty) :
    ∃ G : Wall (↥s ⊕ ↥C) α, G.m = 2 ∧ Finset.univ.image G.left = s ∧
      (Finset.univ.image G.left).filter (G.covered 1) = s ∧
      G.covered 2 = (fun x => x ∈ C) ∧
      NearCover s (G.covered 2) = NearCover s (fun x => x ∈ C) := by
  have he : (Realization.twoColor hsub hne).covered 2 = (fun x => x ∈ C) :=
    funext fun x => propext (Realization.row_two hsub hne x)
  exact ⟨Realization.twoColor hsub hne, rfl, Realization.columns hsub hne,
    Realization.initial hsub hne, he, congrArg (NearCover s) he⟩

/-- On a full integer row, the order-based predicate is exactly the three
Boolean tests used in the certificate obstruction. -/
theorem near_integer_iff {a b x : ℤ} (hx : x ∈ Finset.Icc a b)
    {C : ℤ → Bool} (hC : ∀ i, C i = true → a ≤ i ∧ i ≤ b) :
    NearCover (Finset.Icc a b) (fun i => C i = true) x ↔
      C (x - 1) = true ∨ C x = true ∨ C (x + 1) = true := by
  obtain ⟨hxa, hxb⟩ := Finset.mem_Icc.mp hx
  constructor
  · rintro (hc | ⟨y, hy, hc, hxy | hyx⟩)
    · exact Or.inr (Or.inl hc)
    · have hyb := (Finset.mem_Icc.mp hy).2
      have hlt := hxy.1
      have he : y = x + 1 := by
        by_contra h
        exact hxy.2 (x + 1) (Finset.mem_Icc.mpr (by omega)) (by omega) (by omega)
      exact Or.inr (Or.inr (he ▸ hc))
    · have hya := (Finset.mem_Icc.mp hy).1
      have hlt := hyx.1
      have he : y = x - 1 := by
        by_contra h
        exact hyx.2 (x - 1) (Finset.mem_Icc.mpr (by omega)) (by omega) (by omega)
      exact Or.inl (he ▸ hc)
  · rintro (hc | hc | hc)
    · exact Or.inr ⟨x - 1, Finset.mem_Icc.mpr (hC _ hc), hc,
        Or.inr ⟨by omega, by intro z _ h h'; omega⟩⟩
    · exact Or.inl hc
    · exact Or.inr ⟨x + 1, Finset.mem_Icc.mpr (hC _ hc), hc,
        Or.inl ⟨by omega, by intro z _ h h'; omega⟩⟩

/-- Every nonempty Boolean coverage pattern in a finite integer interval,
with its exact endpoint statuses, comes from a two-color Grundy wall. -/
theorem realize_integer_row (a b : ℤ) (C : ℤ → Bool)
    (hC : ∀ i, C i = true → a ≤ i ∧ i ≤ b) (hne : ∃ i, C i = true) :
    ∃ (V : Type) (_ : Fintype V) (G : Wall V ℤ), G.m = 2 ∧
      (Finset.univ.image G.left).filter (G.covered 1) = Finset.Icc a b ∧
      (∀ i, G.covered 2 i ↔ C i = true) ∧
      (∀ i ∈ Finset.Icc a b, NearCover (Finset.Icc a b) (G.covered 2) i ↔
        C (i-1) = true ∨ C i = true ∨ C (i+1) = true) := by
  let s := Finset.Icc a b
  let T := s.filter fun i => C i = true
  have ht : ∀ x, x ∈ T ↔ C x = true := by
    intro x
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hC x h), h⟩⟩
  obtain ⟨i, hi⟩ := hne
  have hn : T.Nonempty := ⟨i, (ht i).mpr hi⟩
  have hsub : T ⊆ s := Finset.filter_subset _ _
  obtain ⟨G, hm, _, hinit, hc, _⟩ := realize_row hsub hn
  have hcov : G.covered 2 = (fun j => C j = true) :=
    hc.trans (funext fun j => propext (ht j))
  refine ⟨↥s ⊕ ↥T, inferInstance, G, hm, hinit, ?_, ?_⟩
  · rw [hcov]
    exact fun _ => Iff.rfl
  · rw [hcov]
    exact fun _ h => near_integer_iff h hC

namespace Wall

variable {V : Type} (G : Wall V α)

/-- Finite interval Helly property.  The largest left endpoint in a nonempty
clique lies in every interval of that clique. -/
theorem clique_common_left {s : Finset V} (hs : s.Nonempty) (hc : G.isClique s) :
    ∃ v ∈ s, ∀ w ∈ s, G.contains w (G.left v) := by
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image G.left hs
  refine ⟨v, hv, ?_⟩
  intro w hw
  refine ⟨hmax w hw, ?_⟩
  by_cases he : v = w
  · subst w
    exact G.nonempty v
  obtain ⟨p, hpv, hpw⟩ := hc v hv w hw he
  exact hpv.1.trans hpw.2

variable [Fintype V]

/-- Number of intervals through a point. -/
noncomputable def depth (x : α) : ℕ :=
  (Finset.univ.filter (fun v => G.contains v x)).card

theorem depth_le_omega (x : α) : G.depth x ≤ G.omega := by
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  intro v hv w hw _
  exact ⟨x, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩

/-- The maximum over all points is attained already among the left endpoints. -/
theorem omega_eq_max_depth :
    G.omega = (Finset.univ.image G.left).sup G.depth := by
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rcases s.eq_empty_or_nonempty with hs0 | hne
    · simp [hs0]
    obtain ⟨v, _, h⟩ := G.clique_common_left hne (Finset.mem_filter.mp hs).2
    have hsub : s ⊆ Finset.univ.filter (fun w => G.contains w (G.left v)) :=
      fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w hw⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.le_sup (f := G.depth) (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩))
  · exact Finset.sup_le fun x _ => G.depth_le_omega x

end Wall
end FirstFit
