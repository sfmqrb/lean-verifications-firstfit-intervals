import Direct
import Trajectory
import Mathlib.Data.Finset.Sort

/-!
# From integer status rows to arbitrary finite ordered sets

Number the live columns from 0 to n − 1. The order isomorphism preserves
consecutive neighbors, while the rate at either missing neighbor is zero.
This lets the certificate formulation in the lower bound be used directly
in the upper bound on interval graphs.
-/

namespace FirstFit
open scoped Classical

variable {α : Type} [LinearOrder α] {L θ ν μ : ℝ}

/-- A consecutive numbering, extended arbitrarily outside the live set. -/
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

/-- Theorem 6.1's row predicate implies the hypothesis of Theorem 5.1
over any linearly ordered column type. -/
theorem PerHeightCertificate.admits (h : PerHeightCertificate L θ ν μ) :
    Admits α L θ ν μ := by
  intro s C hn
  obtain ⟨f, bounds, surj, lt⟩ := ranks s
  let B := (s.card : ℤ) - 1
  have near {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
      Nearest s x y ↔ f y = f x + 1 := by
    constructor
    · rintro ⟨hxy, gap⟩
      have hlt := (lt x hx y hy).mpr hxy
      obtain ⟨z, hz, hfz⟩ := surj (f x + 1)
        (by have := (bounds x hx).1; omega) (by have := (bounds y hy).2; omega)
      have hle : ¬ (f x + 1 < f y) := by
        intro hle
        exact gap z hz ((lt x hx z hz).mp (by omega)) ((lt z hz y hy).mp (by omega))
      omega
    · intro he
      refine ⟨(lt x hx y hy).mp (by omega), ?_⟩
      intro z hz h1 h2
      have := (lt x hx z hz).mpr h1
      have := (lt z hz y hy).mpr h2
      omega
  let D : ℤ → Bool := fun i => decide (∃ x ∈ s, f x = i ∧ C x)
  have hd (i : ℤ) : D i = true ↔ ∃ x ∈ s, f x = i ∧ C x := by simp [D]
  have mark {x : α} (hx : x ∈ s) : D (f x) = true ↔ C x := by
    rw [hd]
    constructor
    · rintro ⟨y, hy, he, hc⟩
      have heq : y = x := le_antisymm
        (le_of_not_gt fun l => (ne_of_lt ((lt x hx y hy).mpr l)) he.symm)
        (le_of_not_gt fun l => (ne_of_lt ((lt y hy x hx).mpr l)) he)
      exact heq ▸ hc
    · exact fun hc => ⟨x, hx, rfl, hc⟩
  have hbound : ∀ i : ℤ, D i = true → 0 ≤ i ∧ i ≤ B := by
    intro i hi
    obtain ⟨x, hx, rfl, _⟩ := (hd i).mp hi
    exact bounds x hx
  obtain ⟨x₀, hx₀, hc₀⟩ := hn
  obtain ⟨r, hz, hs, hq, hb⟩ := h.row 0 B D hbound ⟨f x₀, (mark hx₀).mpr hc₀⟩
  have cover {x : α} (hx : x ∈ s) :
      NearCover s C x ↔ D (f x - 1) = true ∨ D (f x) = true ∨ D (f x + 1) = true := by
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
  refine ⟨fun x => r (f x), ?_, ?_, ?_⟩
  · intro x hx hc
    exact hs _ (bounds _ hx).1 (bounds _ hx).2 ((cover hx).mp hc)
  · intro x hx hnot
    rw [cover hx] at hnot
    have hh := not_or.mp hnot
    exact hq _ (bounds _ hx).1 (bounds _ hx).2
      (Bool.eq_false_iff.mpr hh.1) (Bool.eq_false_iff.mpr (not_or.mp hh.2).1)
      (Bool.eq_false_iff.mpr (not_or.mp hh.2).2)
  · intro x hx
    have hl : nv s x false (fun x => r (f x)) = r (f x - 1) := by
      by_cases hleft : 0 ≤ f x - 1
      · obtain ⟨y, hy, he⟩ := surj _ hleft (by have := (bounds x hx).2; omega)
        have hside : Side s x false y := ⟨hy, (near hy hx).mpr (by omega)⟩
        rw [nv_eq hside, he]
      · have hnone : ¬∃ y, Side s x false y := by
          rintro ⟨y, hy, hyx⟩
          have := (near hy hx).mp hyx
          have := (bounds y hy).1
          omega
        rw [nv_none hnone, hz _ (Or.inl (lt_of_not_ge hleft))]
    have hr : nv s x true (fun x => r (f x)) = r (f x + 1) := by
      by_cases hright : f x + 1 ≤ B
      · obtain ⟨y, hy, he⟩ := surj _ (by have := (bounds x hx).1; omega) hright
        have hside : Side s x true y := ⟨hy, (near hx hy).mpr he⟩
        rw [nv_eq hside, he]
      · have hnone : ¬∃ y, Side s x true y := by
          rintro ⟨y, hy, hxy⟩
          have := (near hx hy).mp hxy
          have hu : f y ≤ B := (bounds y hy).2
          omega
        rw [nv_none hnone, hz _ (Or.inr (lt_of_not_ge hright))]
    rw [hl, hr]
    have hu := hb _ (bounds _ hx).1 (bounds _ hx).2
    by_cases hc : C x <;> simpa [mark hx, hc] using hu

/-- Equivalence of the two formulations at nonnegative parameters. -/
theorem perHeightCertificate_iff_admits_int
    (hL : 0 ≤ L) (hθ : 0 < θ) (hν : 0 ≤ ν) (hμ : 0 ≤ μ) :
    PerHeightCertificate L θ ν μ ↔ Admits ℤ L θ ν μ :=
  ⟨fun h => h.admits, perHeightCertificate_of_cert hL hθ hν hμ⟩

/-- A certificate in the exact integer-row formulation of the barrier
theorem gives the corresponding upper bound for every wall. -/
theorem PerHeightCertificate.wall_bound (h : PerHeightCertificate L θ ν μ)
    {V : Type} [Fintype V] (G : Wall V α) :
    (G.m : ℝ) ≤ 1 + (L / θ) * ((G.omega : ℝ) - 1) :=
  G.trajectory_bound (Wall.selectRate L θ ν μ)
    (fun s C hc => Classical.epsilon_spec (h.admits s C hc))
    h.lambda_nonneg h.theta_pos h.mu_nonneg
    (perHeightCertificate_barrier h).2.1.le

end FirstFit
