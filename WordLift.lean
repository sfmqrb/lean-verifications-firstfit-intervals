import Main
import Uniform
import Mathlib.Data.Finset.Sort

/-!
# Transporting a specified status rule to every live row

The ordering and neighbor arguments adapt Bridge.lean to the one-based positions
in Words.Word. All rates are obtained by evaluating the supplied function R.
The rank of a column outside the live row is immaterial.
-/

open scoped Classical
namespace FirstFit.Spot
noncomputable section
open Words
variable {α : Type} [LinearOrder α] {L θ ν μ : ℝ}

private lemma ranks (s : Finset α) :
    ∃ f : α → ℤ,
      (∀ x ∈ s, 0 ≤ f x ∧ f x ≤ (s.card : ℤ) - 1) ∧
      (∀ i : ℤ, 0 ≤ i → i ≤ (s.card : ℤ) - 1 → ∃ x ∈ s, f x = i) ∧
      (∀ x ∈ s, ∀ y ∈ s, f x < f y ↔ x < y) := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let f : α → ℤ := fun x => if hx : x ∈ s then (e.symm ⟨x, hx⟩).val else 0
  have hf (x : α) (hx : x ∈ s) : f x = (e.symm ⟨x, hx⟩).val := dif_pos hx
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf x hx]
    have h := (e.symm ⟨x, hx⟩).isLt
    omega
  · intro i hi hi'
    let j : Fin s.card := ⟨i.toNat, by omega⟩
    refine ⟨(e j).val, (e j).property, ?_⟩
    rw [hf _ (e j).property]
    change ((e.symm (e j)).val : ℤ) = i
    rw [e.symm_apply_apply]
    exact Int.toNat_of_nonneg hi
  · intro x hx y hy
    rw [hf x hx, hf y hy, Int.ofNat_lt]
    exact e.symm.lt_iff_lt

/-- The one-based position of a live column. -/
def pos (s : Finset α) (x : α) : ℤ := (ranks s).choose x + 1

theorem pos_props (s : Finset α) :
      (∀ x ∈ s, 1 ≤ pos s x ∧ pos s x ≤ (s.card : ℤ)) ∧
      (∀ i : ℤ, 1 ≤ i → i ≤ (s.card : ℤ) → ∃ x ∈ s, pos s x = i) ∧
      (∀ x ∈ s, ∀ y ∈ s, pos s x < pos s y ↔ x < y) := by
  obtain ⟨h₁,h₂,h₃⟩ := (ranks s).choose_spec
  unfold pos
  refine ⟨fun x hx => ?_,fun i hl hu => ?_,fun x hx y hy => ?_⟩
  · have := h₁ x hx
    omega
  · obtain ⟨x,hx,he⟩ := h₂ (i-1) (by omega) (by omega)
    exact ⟨x,hx, by omega⟩
  · rw [add_lt_add_iff_right]
    exact h₃ _ hx _ hy

/-- Record the covered positions of the live row in order. -/
def word (s : Finset α) (C : α → Prop) : Word where
  length := s.card
  mark i := decide (∃ x ∈ s, pos s x = i ∧ C x)
  inside := by
    intro i hi
    obtain ⟨x,hx,rfl,_⟩ := of_decide_eq_true hi
    exact (pos_props s).1 _ hx

/-- Apply exactly the given word rule at each live column. -/
def lift (R : Word → Vector) (s : Finset α) (C : α → Prop) (x : α) : ℝ :=
  R (word s C) (pos s x)

/-- The predicate under the existential quantifier of Words.HasRule. -/
def Fixed (R : Word → Vector) (L θ ν μ : ℝ) : Prop :=
  ∀ X : Word, Signs 1 X.length X.mark (R X) ∧
    ((∃ i, X.mark i = true) →
      ∀ (i : ℤ), 1 ≤ i → i ≤ X.length → nearest ν μ (R X) i ≤ (if X.mark i then L else 0) - θ)

theorem fixed_iff : HasRule (nearest ν μ) L θ ↔ ∃ R, Fixed R L θ ν μ := Iff.rfl

/-- Transport zero padding, signs and the local inequality on every marked row. -/
theorem lift_cert {R : Word → Vector} (h : Fixed R L θ ν μ) (s : Finset α) (C : α → Prop)
    (hn : ∃ x ∈ s, C x) : Cert s C (lift R s C) L θ ν μ := by
  obtain ⟨bounds, surj, lt⟩ := pos_props s
  have near {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
      Nearest s x y ↔ pos s y = pos s x + 1 := by
    constructor
    · rintro ⟨hxy, gap⟩
      have hlt := (lt x hx y hy).mpr hxy
      obtain ⟨z, hz, hfz⟩ := surj (pos s x + 1)
        (by have := (bounds x hx).1; omega) (by have := (bounds y hy).2; omega)
      have hle : ¬ (pos s x + 1 < pos s y) := by
        intro hle
        exact gap z hz ((lt x hx z hz).mp (by omega)) ((lt z hz y hy).mp (by omega))
      omega
    · intro he
      refine ⟨(lt x hx y hy).mp (by omega), ?_⟩
      intro z hz h1 h2
      have := (lt x hx z hz).mpr h1
      have := (lt z hz y hy).mpr h2
      omega
  let D : ℤ → Bool := fun i => decide (∃ x ∈ s, pos s x = i ∧ C x)
  have hd (i : ℤ) : D i = true ↔ ∃ x ∈ s, pos s x = i ∧ C x := by simp [D]
  have mark {x : α} (hx : x ∈ s) : D (pos s x) = true ↔ C x := by
    rw [hd]
    constructor
    · rintro ⟨y, hy, he, hc⟩
      have heq : y = x := le_antisymm
        (le_of_not_gt fun l => (ne_of_lt ((lt x hx y hy).mpr l)) he.symm)
        (le_of_not_gt fun l => (ne_of_lt ((lt y hy x hx).mpr l)) he)
      exact heq ▸ hc
    · exact fun hc => ⟨x, hx, rfl, hc⟩

  obtain ⟨x₀,hx₀,hc₀⟩ := hn
  let r := R (word s C)
  obtain ⟨⟨hz, hs, hq⟩, hbo⟩ := h (word s C)
  change (∀ i : ℤ, (i < 1 ∨ (s.card : ℤ) < i) → r i = 0) at hz
  have hb : ∀ i, 1 ≤ i → i ≤ (s.card : ℤ) →
      ν * r i - μ * (r (i-1) + r (i+1)) ≤ (if D i then L else 0) - θ :=
    hbo ⟨pos s x₀, (mark hx₀).mpr hc₀⟩
  have cover {x : α} (hx : x ∈ s) :
      NearCover s C x ↔ D (pos s x - 1) = true ∨ D (pos s x) = true ∨ D (pos s x + 1) = true := by
    constructor
    · rintro (hc | ⟨y, hy, hc, hxy | hyx⟩)
      · exact .inr (.inl ((mark hx).mpr hc))
      · exact .inr (.inr ((hd _).mpr ⟨y, hy, (near hx hy).mp hxy, hc⟩))
      · have he := (near hy hx).mp hyx
        exact .inl ((hd _).mpr ⟨y, hy, by omega, hc⟩)
    · rintro (hc | hc | hc)
      · obtain ⟨y, hy, he, hyc⟩ := (hd _).mp hc
        exact .inr ⟨y, hy, hyc, .inr ((near hy hx).mpr (by omega))⟩
      · exact .inl ((mark hx).mp hc)
      · obtain ⟨y, hy, he, hyc⟩ := (hd _).mp hc
        exact .inr ⟨y, hy, hyc, .inl ((near hx hy).mpr he)⟩
  change Cert s C (fun x => r (pos s x)) L θ ν μ
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hc
    exact hs _ (bounds _ hx).1 (bounds _ hx).2 ((cover hx).mp hc)
  · intro x hx hnot
    rw [cover hx] at hnot
    have hh := not_or.mp hnot
    exact hq _ (bounds _ hx).1 (bounds _ hx).2
      (Bool.eq_false_iff.mpr hh.1) (Bool.eq_false_iff.mpr (not_or.mp hh.2).1)
      (Bool.eq_false_iff.mpr (not_or.mp hh.2).2)
  · intro x hx
    have hl : nv s x false (fun x => r (pos s x)) = r (pos s x - 1) := by
      by_cases hleft : 1 ≤ pos s x - 1
      · obtain ⟨y, hy, he⟩ := surj _ hleft (by have := (bounds x hx).2; omega)
        have hside : Side s x false y := ⟨hy, (near hy hx).mpr (by omega)⟩
        rw [nv_eq hside, he]
      · have hnone : ¬∃ y, Side s x false y := by
          rintro ⟨y, hy, hyx⟩
          have := (near hy hx).mp hyx
          have := (bounds y hy).1
          omega
        rw [nv_none hnone, hz _ (Or.inl (lt_of_not_ge hleft))]
    have hr : nv s x true (fun x => r (pos s x)) = r (pos s x + 1) := by
      by_cases hright : pos s x + 1 ≤ (s.card : ℤ)
      · obtain ⟨y, hy, he⟩ := surj _ (by have := (bounds x hx).1; omega) hright
        have hside : Side s x true y := ⟨hy, (near hx hy).mpr he⟩
        rw [nv_eq hside, he]
      · have hnone : ¬∃ y, Side s x true y := by
          rintro ⟨y, hy, hxy⟩
          have := (near hx hy).mp hxy
          have hu : pos s y ≤ (s.card : ℤ) := (bounds y hy).2
          omega
        rw [nv_none hnone, hz _ (Or.inr (lt_of_not_ge hright))]
    rw [hl, hr]
    have hu := hb _ (bounds _ hx).1 (bounds _ hx).2
    by_cases hc : C x <;> simpa [mark hx, hc] using hu

/-- A rule may charge quiet columns even on unmarked rows. Its signs still carry over. -/
theorem lift_signs {R : Word → Vector} (h : Fixed R L θ ν μ) (s : Finset α) (C : α → Prop)
    {x : α} (hx : x ∈ s) :
    (NearCover s C x → 0 ≤ lift R s C x) ∧ (¬NearCover s C x → lift R s C x ≤ 0) := by
  by_cases hn : ∃ y ∈ s, C y
  · have hc := lift_cert h s C hn
    exact ⟨hc.safe x hx, hc.quiet x hx⟩
  have off (i : ℤ) : (word s C).mark i = false := by
    apply Bool.eq_false_iff.mpr
    intro hi
    obtain ⟨y,hy,_,hc⟩ := of_decide_eq_true hi
    exact hn ⟨y,hy,hc⟩
  constructor
  · rintro (hc | ⟨y,hy,hc,_⟩)
    · exact (hn ⟨x,hx,hc⟩).elim
    · exact (hn ⟨y,hy,hc⟩).elim
  · intro _
    have hp := (pos_props s).1 x hx
    exact (h (word s C)).1.2.2 _ hp.1 hp.2 (off _) (off _) (off _)

/-- The final witness belongs to the trajectory of the supplied R. -/
theorem word_trajectory {V : Type} [Fintype V] (G : Wall V α)
    {R : Word → Vector} (hr : Fixed R L θ ν μ) (hm : 0 ≤ μ) (hn : 2 * μ ≤ ν) :
    let s := process (Finset.univ.image G.left) G.covered (lift R)
    ∃ x ∈ (s G.m).live,
      (∀ y ∈ (s G.m).live, (s G.m).bank y ≤ (s G.m).bank x) ∧
      G.covered 1 x ∧ G.load x G.m ≤ (G.omega : ℝ) ∧
      0 ≤ (s G.m).potential ν μ x ∧
      (s G.m).potential ν μ x ≤ L * (G.load x G.m - 1) - θ * (G.m - (1:ℝ)) :=
  G.trajectory_witness (lift R) (lift_cert hr) hm hn

/-- Theorem 5.1 with the status word function as an explicit parameter. -/
theorem word_bound {V : Type} [Fintype V] (G : Wall V α)
    {R : Word → Vector} (hr : Fixed R L θ ν μ) (hL : 0 ≤ L) (ht : 0 < θ)
    (hm : 0 ≤ μ) (hn : 2 * μ ≤ ν) :
    (G.m : ℝ) ≤ 1 + (L / θ) * ((G.omega : ℝ) - 1) :=
  G.trajectory_bound (lift R) (lift_cert hr) hL ht hm hn

#print axioms fixed_iff
#print axioms lift_signs
#print axioms lift_cert
#print axioms word_trajectory
#print axioms word_bound
end
end FirstFit.Spot
