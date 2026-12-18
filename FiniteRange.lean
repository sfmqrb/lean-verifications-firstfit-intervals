import ExactSum
import RangeWeight
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Continuity

/-!
# Finite symmetric stencils for per-height inequalities

An averaging identity on finite rows gives Lemma 6.2. The remaining argument
uses only rows with a single covered position, hence applies even if the
rates on different rows are chosen independently. Distances are indexed starting
at zero: the offset corresponding to μ d is d + 1.
-/
namespace FirstFit.FiniteRange
noncomputable section
open Finset Filter
open scoped Topology

/-- Adding d to the index on one factor is equivalent to subtracting d on
the other. Both factors are extended by zero outside the finite row. -/
theorem shift {s : Finset ℤ} {w r : ℤ → ℝ}
    (hw : ∀ i ∉ s, w i = 0) (hr : ∀ i ∉ s, r i = 0) (d : ℤ) :
    ∑ i ∈ s, w i * r (i+d) = ∑ i ∈ s, w (i-d) * r i := by
  apply sum_bij_ne_zero (fun i _ _ => i + d)
  · intro i _ h
    by_contra hn
    simp [hr _ hn] at h
  · intro i _ _ j _ _ he
    omega
  · intro j _ h
    have hj : j - d ∈ s := by
      by_contra hn
      simp [hw _ hn] at h
    exact ⟨j-d,hj,by simpa using h, by omega⟩
  · intros
    simp

/-- Weighted averaging for a general finite list of offsets. -/
theorem average {ι : Type*} (Δ : Finset ι) (off : ι → ℤ) (m : ι → ℝ)
    {s : Finset ℤ} {w r : ℤ → ℝ} {C : ℤ → Bool} {L θ ν : ℝ}
    (hw : ∀ i ∉ s, w i = 0) (hr : ∀ i ∉ s, r i = 0)
    (hn : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∀ i ∈ s, ν * r i - (∑ d ∈ Δ, m d * r (i+off d))
      ≤ (if C i then L else 0) - θ)
    (hs : ∀ i ∈ s, 0 ≤ (ν * w i - ∑ d ∈ Δ, m d * w (i-off d)) * r i) :
    θ * ∑ i ∈ s, w i ≤ L * ∑ i ∈ s, (if C i then w i else 0) := by
  have he : ∑ i ∈ s, (ν * w i - ∑ d ∈ Δ, m d * w (i-off d)) * r i =
      ∑ i ∈ s, w i * (ν * r i - ∑ d ∈ Δ, m d * r (i+off d)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum]
    congr 1
    · exact sum_congr rfl (fun i _ => by ring)
    · rw [sum_comm, sum_comm (s := s) (t := Δ)]
      apply sum_congr rfl
      intro d _
      simp_rw [mul_assoc, mul_left_comm (w _) (m d)]
      rw [← mul_sum, ← mul_sum, shift hw hr]
  have hp := sum_nonneg hs
  rw [he] at hp
  have h := hp.trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hn i hi)))
  rw [← sub_nonneg, mul_sum, mul_sum]
  refine h.trans_eq ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split <;> ring

def interp (D : ℕ) (μ : ℕ → ℝ) (r : ℤ → ℝ) (i : ℤ) :=
  ∑ d ∈ range D, μ d * (r (i-((d : ℤ)+1)) + r (i+((d : ℤ)+1)))

/-- The test rows have a single covered letter, indexed by zero. -/
structure Certificate (D : ℕ) (μ : ℕ → ℝ) (L θ ν : ℝ) : Prop where
  positive : 0 < D
  hμ : ∀ d ∈ range D, 0 ≤ μ d
  hθ : 0 < θ
  hν : 0 ≤ ν
  row : ∀ (a b : ℤ), a ≤ 0 → 0 ≤ b → ∃ r : ℤ → ℝ,
    (∀ i ∉ Icc a b, r i = 0) ∧
    (∀ i ∈ Icc a b, i.natAbs ≤ 1 → 0 ≤ r i) ∧
    (∀ i ∈ Icc a b, 2 ≤ i.natAbs → r i ≤ 0) ∧
    ∀ i ∈ Icc a b, ν * r i - interp D μ r i ≤ (if i = 0 then L else 0) - θ

variable {D : ℕ} {μ : ℕ → ℝ} {L θ ν : ℝ}

theorem weighted (h : Certificate D μ L θ ν) {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (w : ℤ → ℝ) (hw : ∀ i ∉ Icc a b, w i = 0)
    (hn : ∀ i ∈ Icc a b, 0 ≤ w i)
    (hs : ∀ i ∈ Icc a b, i.natAbs ≤ 1 → interp D μ w i ≤ ν * w i)
    (hq : ∀ i ∈ Icc a b, 2 ≤ i.natAbs → ν * w i ≤ interp D μ w i) :
    θ * ∑ i ∈ Icc a b, w i ≤ L * w 0 := by
  obtain ⟨r, hr, hrp, hrn, hrow⟩ := h.row a b ha hb
  let Δ := range D ×ˢ ({false,true} : Finset Bool)
  let off : ℕ × Bool → ℤ := fun x => if x.2 then x.1 + 1 else -((x.1:ℤ)+1)
  have id1 (f : ℤ → ℝ) (i : ℤ) :
      (∑ d ∈ Δ, μ d.1 * f (i + off d)) = interp D μ f i := by
    simp [Δ, off, sum_product, interp, sub_eq_add_neg, mul_add]
  have id2 (f : ℤ → ℝ) (i : ℤ) :
      (∑ d ∈ Δ, μ d.1 * f (i - off d)) = interp D μ f i := by
    simp [Δ, off, sum_product, interp, sub_eq_add_neg, mul_add, add_comm]
  have hz : 0 ∈ Icc a b := mem_Icc.mpr ⟨ha,hb⟩
  have H := average Δ off (fun d => μ d.1) (C:=fun i => decide (i = 0))
      (L:=L) (θ:=θ) (ν:=ν) hw hr hn
      (fun i hi => by simpa only [id1,decide_eq_true_eq] using hrow i hi)
      (fun i hi => by
        rw [id2]
        by_cases H : i.natAbs ≤ 1
        · exact mul_nonneg (sub_nonneg.mpr (hs i hi H)) (hrp i hi H)
        · have ht : 2 ≤ i.natAbs := by omega
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hq i hi ht)) (hrn i hi ht))
  simpa [hz] using H


/-- The end S of the two-letter row SC forces positive nearest-neighbor weight. -/
theorem mu_pos (h : Certificate D μ L θ ν) : 0 < μ 0 := by
  have hd : 0 ∈ range D := mem_range.mpr h.positive
  apply lt_of_le_of_ne (h.hμ 0 hd)
  intro hz
  obtain ⟨r,hr,hp,_,hc⟩ := h.row (-1) 0 (by decide) le_rfl
  have hs : -1 ∈ Icc (-1 : ℤ) 0 := by simp
  have hi : interp D μ r (-1) = 0 := by
    apply sum_eq_zero
    intro d _
    by_cases h0 : d = 0
    · simp [h0, ← hz]
    · rw [hr _ (by simp only [mem_Icc]; omega), hr _ (by simp only [mem_Icc]; omega)]
      ring
  have H := hc (-1) hs
  rw [hi] at H
  norm_num at H
  linarith [mul_nonneg h.hν (hp (-1) hs (by decide)), h.hθ]

end
end FirstFit.FiniteRange
