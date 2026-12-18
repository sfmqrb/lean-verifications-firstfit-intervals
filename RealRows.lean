import Uniform
import Realization
import WeightCheck
open FirstFit FirstFit.Words FirstFit.FiniteRange Finset Filter
open scoped Topology Classical
namespace TiltProbe
def Seen (X : Word) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Wall V ℝ), G.m = 2 ∧
    (univ.image G.left).filter (G.covered 1) = (Icc 1 (X.length : ℤ)).image (fun i : ℤ => (i:ℝ)) ∧
    (∀ i : ℤ, G.covered 2 (i:ℝ) ↔ X.mark i = true)

theorem seen (X : Word) (hne : ∃ i, X.mark i = true) : Seen X := by
  let S := Icc 1 (X.length : ℤ)
  let T := S.filter (fun i => X.mark i = true)
  let f : ℤ → ℝ := fun i => ↑i
  have hs (i : ℤ) : i ∈ T ↔ X.mark i = true :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_Icc.mpr (X.inside i h),h⟩⟩
  have hsub : T.image f ⊆ S.image f := image_subset_image (filter_subset _ _)
  obtain ⟨k, hk⟩ := hne
  have hn : (T.image f).Nonempty := ⟨f k, mem_image_of_mem _ ((hs k).mpr hk)⟩
  obtain ⟨G, hm, _, hi, hc, _⟩ := realize_row hsub hn
  refine ⟨↥(S.image f) ⊕ ↥(T.image f), inferInstance, G, hm, hi, ?_⟩
  intro i
  rw [hc, ← hs]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have eq : j = i := Int.cast_injective (show (j:ℝ) = (i:ℝ) from he)
    exact eq ▸ hj
  · exact fun h => mem_image_of_mem _ h

variable {L θ ν m l r : ℝ} {D : ℕ} {μ : ℕ → ℝ}
def restricted (B : Operator) (L θ : ℝ) : Prop :=
  ∃ v : Word → Vector, ∀ X : Word, Signs 1 X.length X.mark (v X) ∧
    (Seen X → ∀ i, 1 ≤ i → i ≤ (X.length : ℤ) →
      B (v X) i ≤ (if X.mark i then L else 0) - θ)
theorem expand {B : Operator} (h : restricted B L θ) : HasRule B L θ := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,fun X => ⟨(hv X).1,fun hne => (hv X).2 (seen X hne)⟩⟩

theorem sym (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν) (hm : 0 ≤ m)
    (h : restricted (nearest ν m) L θ) :
    0 < m ∧ 2*m < ν ∧
    (∀ q : ℝ, 0 < q → q < 1 → q + 1/q = ν/m → (1+1/q)/(1-q) ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧ (L/θ = 3 + 2 * Real.sqrt 2 → ν/m = 2 * Real.sqrt 2) := by
  obtain ⟨hp,hd,⟨x,hx,h1,he,hb⟩,hmn,heq⟩ := perHeightCertificate_barrier
    ((symmetric_iff ht hl hn hm).mpr (expand h))
  refine ⟨hp,hd,?_,hmn,heq⟩
  intro q hq hq' he'
  rw [PerHeightCertificate.root_unique hq hq' hx h1 (he'.trans he.symm)]
  exact hb

theorem asym (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν) (hl' : 0 ≤ l) (hr' : 0 ≤ r)
    (h : restricted (directed ν l r) L θ) :
    0 < l ∧ 0 < r ∧ 0 < Real.sqrt (l*r) ∧ 2*Real.sqrt (l*r) < ν ∧
    (∀ q : ℝ, 0 < q → q < 1 → q + 1/q = ν/Real.sqrt (l*r) →
      3 + 2*Real.sqrt 2 ≤ (1+1/q)/(1-q) ∧ (1+1/q)/(1-q) ≤ L/θ) := by
  obtain ⟨hpl,hpr,hp,hd,⟨x,hx,h1,he,hb,hb'⟩,_⟩ := asymmetricCertificate_barrier
    ((asymmetric_iff ht hl hn hl' hr').mpr (expand h))
  refine ⟨hpl,hpr,hp,hd,?_⟩
  intro q hq hq' he'
  rw [PerHeightCertificate.root_unique hq hq' hx h1 (he'.trans he.symm)]
  exact ⟨hb,hb'⟩

theorem longer_range (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν) (hD : 0 < D)
    (hm : ∀ d ∈ range D, 0 ≤ μ d) (h : restricted (longer ν D μ) L θ) :
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (∑ d ∈ range D, μ d * (q^((d : ℤ)-1) + q^(d+1))) = ν ∧
      (∀ N : ℕ, 0 < N → 1 + (q+1/q)*((∑ i ∈ range (N+1), q^i) - N*q^N) ≤ L/θ) ∧
      Tendsto (fun N : ℕ => 1 + (q+1/q)*((∑ i ∈ range (N+1), q^i) - N*q^N))
        atTop (𝓝 ((1+1/q)/(1-q))) := by
  have H := (finite_iff hD ht hl hn hm).mpr (expand h)
  obtain ⟨q,hq,h1,he,_⟩ := finiteRangeCertificate_direct H
  refine ⟨finiteRangeCertificate_barrier H,q,hq,h1,?_,?_,?_⟩
  · rw [← paperEta_eq D μ hq]
    exact (div_eq_iff hq.ne').mpr he
  · intro N hN
    let A := (q+1/q)/2
    have ha : 1 ≤ A := by unfold A; linarith [run_nu_ge_two hq]
    have ha2 : 2*A*q = 1+q^2 := by unfold A; field_simp; ring
    have ham : A*q ≤ 1 := by nlinarith
    have hp : 2*A*(∑ d ∈ range D, μ d*q^d) = ν := by
      apply mul_right_cancel₀ hq.ne'
      rw [mul_right_comm, ha2]
      exact he
    have w := geometric_test H.single.tests hq h1 ha ham hp he.ge N hN
    rwa [exact_weight_sum, show 2*A = q+1/q by unfold A; ring] at w
  · have w := exact_weight_limit_runK hq h1
    simp only [exact_weight_sum, show 2*((q+1/q)/2) = q+1/q by ring, runK] at w
    exact w

#print axioms sym
#print axioms asym
#print axioms longer_range

/-- The top interval and a color-one witness share a surviving left endpoint. -/
theorem seen_only (X : Word) : Seen X → ∃ i, X.mark i = true := by
  rintro ⟨V, H, G, hm, hi, hc⟩
  obtain ⟨v, hv⟩ := G.top
  have h2 := hv.trans hm
  obtain ⟨w, hw, hmeet⟩ := G.lower v 1 le_rfl (by omega)
  obtain ⟨p, hp, hpv, hpw⟩ := (G.meets_iff_common_column v w).mp hmeet
  have hp' : p ∈ (univ.image G.left).filter (G.covered 1) :=
    mem_filter.mpr ⟨hp, w, hw, hpw⟩
  rw [hi] at hp'
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp'
  exact ⟨i, (hc i).mp ⟨v, h2, hpv⟩⟩

theorem seen_iff (X : Word) : Seen X ↔ ∃ i, X.mark i = true :=
  ⟨seen_only X, seen X⟩

/-- Testing the second rows of real two-color walls suffices for any operator. -/
theorem restricted_iff (B : Operator) (L θ : ℝ) : restricted B L θ ↔ HasRule B L θ := by
  refine ⟨expand, ?_⟩
  rintro ⟨v, hv⟩
  exact ⟨v, fun X => ⟨(hv X).1, fun h => (hv X).2 (seen_only X h)⟩⟩

#print axioms seen_only
#print axioms seen_iff
#print axioms restricted_iff
end TiltProbe
