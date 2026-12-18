import Row
import Run
import Shared
import Mathlib.Data.Int.Interval

/-!
# Nearest-neighbor definitions and the run-rule certificate

A covered set determines all three statuses. We allow a separate, arbitrary
choice of the full vector of rates on each row. The common weighted proof is in Direct.lean.
-/

namespace FirstFit

/-- A row is an integer interval [a,b]. `C` marks exactly the covered positions.
The first sign condition covers C and S, the second covers Q. -/
structure PerHeightCertificate (L θ ν μ : ℝ) : Prop where
  theta_pos : 0 < θ
  lambda_nonneg : 0 ≤ L
  nu_nonneg : 0 ≤ ν
  mu_nonneg : 0 ≤ μ
  row : ∀ (a b : ℤ) (C : ℤ → Bool),
    (∀ i, C i = true → a ≤ i ∧ i ≤ b) →
    (∃ i, C i = true) →
    ∃ r : ℤ → ℝ,
      (∀ i, (i < a ∨ b < i) → r i = 0) ∧
      (∀ i, a ≤ i → i ≤ b →
        (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) → 0 ≤ r i) ∧
      (∀ i, a ≤ i → i ≤ b →
        C (i-1) = false → C i = false → C (i+1) = false → r i ≤ 0) ∧
      (∀ i, a ≤ i → i ≤ b →
        ν * r i - μ * (r (i-1) + r (i+1)) ≤ (if C i then L else 0) - θ)

namespace PerHeightCertificate

/-- The smaller quadratic root, with uniqueness on (0,1). -/
theorem root_exists {t : ℝ} (ht : 2 < t) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = t := by
  let s := Real.sqrt (t^2 - 4)
  have hs : s^2 = t^2 - 4 := Real.sq_sqrt (by nlinarith)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hst : s < t := by
    by_contra! h
    nlinarith
  have hts : t - 2 < s := by
    by_contra! h
    nlinarith
  have hq : 0 < (t-s)/2 := by linarith
  refine ⟨(t-s)/2, hq, by linarith, ?_⟩
  have hinv : 1 / ((t-s)/2) = (t+s)/2 := by
    apply (div_eq_iff hq.ne').mpr
    nlinarith
  rw [hinv]
  ring

theorem root_unique {q r : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < r) (hr' : r < 1) (he : q + 1/q = r + 1/r) : q = r := by
  have hprod : (q-r)*(1-q*r) = 0 := by
    have hx := congrArg (fun x : ℝ => x*q*r) he
    dsimp only at hx
    field_simp [hq.ne', hr.ne'] at hx
    linarith only [hx]
  have hne : 1 - q*r ≠ 0 := by
    nlinarith [mul_lt_mul_of_pos_right hq' hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

end PerHeightCertificate

/-! ## Relating the barrier and the finite-row predicate used for the upper bound -/

private lemma nearest_Icc {a b x y : ℤ} (hx : x ∈ Finset.Icc a b)
    (hy : y ∈ Finset.Icc a b) :
    Nearest (Finset.Icc a b) x y ↔ y = x+1 := by
  constructor
  · rintro ⟨hxy, hgap⟩
    have hmid : x+1 ∈ Finset.Icc a b := by
      simp only [Finset.mem_Icc] at hx hy ⊢
      omega
    have hno : ¬ x+1 < y := hgap _ hmid (by omega)
    omega
  · rintro rfl
    exact ⟨by omega, by intro z _; omega⟩

/-- A certificate for every nonempty covered subset of each finite ordered
integer row gives the zero-padded formulation used in the barrier proof. -/
theorem perHeightCertificate_of_cert {L θ ν μ : ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ) (hν : 0 ≤ ν) (hμ : 0 ≤ μ)
    (hall : ∀ (s : Finset ℤ) (C : ℤ → Prop),
      (∃ x ∈ s, C x) → ∃ r : ℤ → ℝ, Cert s C r L θ ν μ) :
    PerHeightCertificate L θ ν μ := by
  refine ⟨hθ, hL, hν, hμ, ?_⟩
  intro a b C hC hn
  let s := Finset.Icc a b
  have hmem (i : ℤ) (hi : C i = true) : i ∈ s := Finset.mem_Icc.mpr (hC i hi)
  obtain ⟨k, hk⟩ := hn
  obtain ⟨r, h⟩ := hall s (fun i => C i = true) ⟨k, hmem k hk, hk⟩
  let r' : ℤ → ℝ := fun i => if i ∈ s then r i else 0
  have hone {i : ℤ} (hi : i ∈ s) : r' i = r i := if_pos hi
  have hneigh {i : ℤ} (hi : i ∈ s) :
      NearCover s (fun j => C j = true) i ↔
        (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) := by
    constructor
    · rintro (hc | ⟨j, hj, hc, hnear | hnear⟩)
      · exact .inr (.inl hc)
      · rw [← (nearest_Icc hi hj).mp hnear]
        exact .inr (.inr hc)
      · have hj' := (nearest_Icc hj hi).mp hnear
        rw [show i-1 = j by omega]
        exact .inl hc
    · rintro (hc | hc | hc)
      · exact .inr ⟨i-1, hmem _ hc, hc,
          .inr ((nearest_Icc (hmem _ hc) hi).mpr (by omega))⟩
      · exact .inl hc
      · exact .inr ⟨i+1, hmem _ hc, hc, .inl ((nearest_Icc hi (hmem _ hc)).mpr rfl)⟩
  refine ⟨r', ?_, ?_, ?_, ?_⟩
  · intro i ho
    exact if_neg (by simp only [s, Finset.mem_Icc]; omega)
  · intro i ha hb hn
    have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha, hb⟩
    rw [hone hi]
    exact h.safe i hi ((hneigh hi).mpr hn)
  · intro i ha hb hl hc hr
    have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha, hb⟩
    rw [hone hi]
    exact h.quiet i hi (by simp [hneigh hi, hl, hc, hr])
  · intro i ha hb
    have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha, hb⟩
    have hl : r' (i-1) = nv s i false r := by
      by_cases hy : i-1 ∈ s
      · have hs : Side s i false (i-1) :=
          ⟨hy, (nearest_Icc hy hi).mpr (by omega)⟩
        rw [hone hy, nv_eq hs]
      · have hn : ¬ ∃ j, Side s i false j := by
          rintro ⟨j, hj, hjn⟩
          have he := (nearest_Icc hj hi).mp hjn
          exact hy (by rw [show i-1 = j by omega]; exact hj)
        rw [nv_none hn]
        exact if_neg hy
    have hr : r' (i+1) = nv s i true r := by
      by_cases hy : i+1 ∈ s
      · have hs : Side s i true (i+1) := ⟨hy, (nearest_Icc hi hy).mpr rfl⟩
        rw [hone hy, nv_eq hs]
      · have hn : ¬ ∃ j, Side s i true j := by
          rintro ⟨j, hj, hjn⟩
          have he := (nearest_Icc hi hj).mp hjn
          exact hy (by rw [← he]; exact hj)
        rw [nv_none hn]
        exact if_neg hy
    rw [hone hi, hl, hr]
    have hu := h.bound i hi
    by_cases hc : C i = true <;> simpa [hc] using hu

/-- For each q the run rule attains the parameter-specific lower bound. -/
theorem run_perHeightCertificate {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    PerHeightCertificate (1+1/q) (1-q) (q+1/q) 1 ∧
    (q+1/q)/1 = q + 1/q ∧ (1+1/q)/(1-q) = runK q := by
  refine ⟨?_, div_one _, rfl⟩
  apply perHeightCertificate_of_cert (by positivity) (sub_pos.mpr hq')
    (by positivity) (by norm_num)
  intro s C _
  exact ⟨_, run_cert hq hq' s C⟩

end FirstFit
