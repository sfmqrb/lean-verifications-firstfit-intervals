import FiniteRange
import Barrier

/-!
# The all-rows formulation of Proposition 6.3(b)

The marked positions are exactly the covered columns. An unmarked column is
supported if it is next to a mark, and quiet otherwise. As in FiniteRange,
μ d is the coefficient at distance d + 1, so the first coefficient is μ 0.
-/

namespace FirstFit
open Finset

/-- The full per-height hypothesis with arbitrary covered sets, symmetric
nonnegative coefficients up to distance D, and zero rates outside the row. -/
structure FiniteRangeCertificate (D : ℕ) (μ : ℕ → ℝ) (L θ ν : ℝ) : Prop where
  positive : 0 < D
  theta_pos : 0 < θ
  lambda_nonneg : 0 ≤ L
  nu_nonneg : 0 ≤ ν
  mu_nonneg : ∀ d ∈ range D, 0 ≤ μ d
  row : ∀ (a b : ℤ) (C : ℤ → Bool),
    (∀ i, C i = true → i ∈ Icc a b) →
    (∃ i, C i = true) →
    ∃ r : ℤ → ℝ,
      (∀ i ∉ Icc a b, r i = 0) ∧
      (∀ i ∈ Icc a b,
        (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) → 0 ≤ r i) ∧
      (∀ i ∈ Icc a b,
        C (i-1) = false → C i = false → C (i+1) = false → r i ≤ 0) ∧
      (∀ i ∈ Icc a b,
        ν * r i - (∑ d ∈ range D, μ d *
          (r (i-((d:ℤ)+1)) + r (i+((d:ℤ)+1)))) ≤ (if C i then L else 0) - θ)

variable {D : ℕ} {μ : ℕ → ℝ} {L θ ν m : ℝ}

/-- Restriction to the single-marked rows used in the averaging proof. -/
theorem FiniteRangeCertificate.single (h : FiniteRangeCertificate D μ L θ ν) :
    FiniteRange.Certificate D μ L θ ν := by
  refine ⟨h.positive, h.mu_nonneg, h.theta_pos, h.nu_nonneg, ?_⟩
  intro a b ha hb
  obtain ⟨r, hz, hs, hq, hbnd⟩ :=
    h.row a b (fun i => decide (i = 0))
      (by intro i hi; simp at hi; exact hi.symm ▸ mem_Icc.mpr ⟨ha,hb⟩) ⟨0,by decide⟩
  refine ⟨r, hz, ?_, ?_, ?_⟩
  · intro i hi hnear
    apply hs i hi
    simp only [decide_eq_true_eq]
    omega
  · intro i hi hfar
    exact hq i hi (by simp; omega) (by simp; omega) (by simp; omega)
  · intro i hi
    simpa only [FiniteRange.interp, decide_eq_true_eq] using hbnd i hi

/-- A nearest-neighbor certificate extends to every positive range by
putting zero on the additional offsets. -/
theorem PerHeightCertificate.extend_range (h : PerHeightCertificate L θ ν m)
    (hD : 0 < D) :
    FiniteRangeCertificate D (fun d => if d = 0 then m else 0) L θ ν := by
  refine ⟨hD, h.theta_pos, h.lambda_nonneg, h.nu_nonneg, ?_, ?_⟩
  · intro d _
    split
    · exact h.mu_nonneg
    · exact le_rfl
  · intro a b C hC hn
    obtain ⟨r,hz,hs,hq,hb⟩ := h.row a b C (fun i hi => mem_Icc.mp (hC i hi)) hn
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [mem_Icc] at hi
      exact hz i (by omega)
    · intro i hi
      exact hs i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    · intro i hi
      exact hq i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    · intro i hi
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hD)]
      · simpa using hb i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      · intro d _ hd
        simp [hd]

/-- Exact specialization at D = 1, including arbitrary values of μ
outside the specified range. -/
theorem finiteRangeCertificate_one_iff :
    FiniteRangeCertificate 1 μ L θ ν ↔ PerHeightCertificate L θ ν (μ 0) := by
  constructor
  · intro h
    refine ⟨h.theta_pos, h.lambda_nonneg, h.nu_nonneg, h.mu_nonneg 0 (by simp), ?_⟩
    intro a b C hC hn
    obtain ⟨r,hz,hs,hq,hb⟩ := h.row a b C (fun i hi => mem_Icc.mpr (hC i hi)) hn
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hz i (by simp only [mem_Icc]; omega)
    · intro i hl hr
      exact hs i (mem_Icc.mpr ⟨hl,hr⟩)
    · intro i hl hr
      exact hq i (mem_Icc.mpr ⟨hl,hr⟩)
    · intro i hl hr
      simpa using hb i (mem_Icc.mpr ⟨hl,hr⟩)
  · intro h
    refine ⟨by decide, h.theta_pos, h.lambda_nonneg, h.nu_nonneg, ?_, ?_⟩
    · intro d hd
      have := mem_range.mp hd
      rw [show d = 0 by omega]
      exact h.mu_nonneg
    · intro a b C hC hn
      obtain ⟨r,hz,hs,hq,hb⟩ := h.row a b C (fun i hi => mem_Icc.mp (hC i hi)) hn
      refine ⟨r, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [mem_Icc] at hi
        exact hz i (by omega)
      · intro i hi
        exact hs i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      · intro i hi
        exact hq i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      · intro i hi
        simpa using hb i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

end FirstFit
