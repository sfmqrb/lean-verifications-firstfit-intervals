import Run
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

namespace FirstFit.FiniteRange
open Finset Filter
open scoped Topology

/-!
# The parameter chosen in Section 6

Index d here denotes distance d + 1. We differentiate η itself at 1,
use its right-hand limit at 0, then apply the intermediate value theorem.
-/

noncomputable def paperEta (D : ℕ) (μ : ℕ → ℝ) (x : ℝ) :=
  (1 + x^2) * (∑ d ∈ range D, μ d * x^d) / x

variable {D : ℕ} {μ : ℕ → ℝ} {ν : ℝ}

/-- The two exponents at distance d+1 are d−1 and d+1, including −1 at d=0. -/
theorem paperEta_eq (D : ℕ) (μ : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    paperEta D μ x = ∑ d ∈ range D, μ d * (x^((d : ℤ)-1) + x^(d+1)) := by
  rw [paperEta, div_eq_mul_inv, mul_sum, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [zpow_sub₀ hx.ne', zpow_natCast, zpow_one, pow_succ]
  field_simp
  ring

private theorem numerator_continuous (D : ℕ) (μ : ℕ → ℝ) :
    Continuous (fun x : ℝ => (1+x^2) * (∑ d ∈ range D, μ d*x^d)) :=
  (continuous_const.add (continuous_id.pow 2)).mul
    (continuous_finset_sum _ fun d _ => continuous_const.mul (continuous_id.pow d))

theorem paperEta_zero (hD : 0 < D) (hμ : ∀ d ∈ range D, 0 ≤ μ d) (h0 : 0 < μ 0) :
    Tendsto (paperEta D μ) (𝓝[>] 0) atTop := by
  have hp : 0 < ∑ d ∈ range D, μ d * (0:ℝ)^d :=
    sum_pos' (fun d hd => mul_nonneg (hμ d hd) (pow_nonneg le_rfl d))
      ⟨0, mem_range.mpr hD, by simpa using h0⟩
  have hn := (numerator_continuous D μ).continuousAt (x := 0)
  unfold paperEta
  simp only [div_eq_mul_inv]
  exact Tendsto.pos_mul_atTop (mul_pos (show (0:ℝ) < 1 + 0^2 by norm_num) hp)
    (hn.tendsto.mono_left nhdsWithin_le_nhds) tendsto_inv_nhdsGT_zero

theorem paperEta_deriv (D : ℕ) (μ : ℕ → ℝ) :
    HasDerivAt (paperEta D μ) (2 * ∑ d ∈ range D, (d:ℝ) * μ d) 1 := by
  have hp : HasDerivAt (fun x : ℝ => ∑ d ∈ range D, μ d*x^d)
      (∑ d ∈ range D, (d:ℝ)*μ d) 1 := by
    apply HasDerivAt.sum (A := fun d x => μ d*x^d)
    intro d _
    simpa [mul_comm] using (hasDerivAt_pow d (1:ℝ)).const_mul (μ d)
  have h := ((((hasDerivAt_pow 2 (1:ℝ)).const_add 1).mul hp).div
    (hasDerivAt_id' (1:ℝ)) one_ne_zero)
  simp only [Nat.cast_ofNat, one_pow, mul_one, div_one] at h
  convert h using 1
  ring

/-- Positive derivative gives η(x) < η(1) throughout a left neighborhood. -/
theorem paperEta_left (hμ : ∀ d ∈ range D, 0 ≤ μ d)
    (hfar : ∃ k ∈ range D, 1 ≤ k ∧ 0 < μ k) :
    ∀ᶠ x in 𝓝[<] (1:ℝ), paperEta D μ x < paperEta D μ 1 := by
  obtain ⟨k, hk, hk1, hp⟩ := hfar
  have hpos : 0 < 2 * ∑ d ∈ range D, (d:ℝ) * μ d := by
    refine mul_pos (by norm_num) (sum_pos' ?_ ⟨k,hk, mul_pos ?_ hp⟩)
    · exact fun d hd => mul_nonneg (Nat.cast_nonneg _) (hμ d hd)
    · exact_mod_cast hk1
  have hs := (hasDerivAt_iff_tendsto_slope.mp (paperEta_deriv D μ)).mono_left
    (nhdsLT_le_nhdsNE 1)
  filter_upwards [eventually_mem_nhdsWithin, hs.eventually_const_lt hpos] with x hx h
  rw [slope_def_field, div_pos_iff] at h
  have hx' : x < 1 := hx
  exact sub_neg.mp (h.resolve_left fun h' => not_le_of_gt (sub_neg.mpr hx') h'.2.le).1

/-- The proof uses the left-neighborhood argument only if η(1) = ν. -/
theorem paper_parameter
    (hD : 0 < D) (hμ : ∀ d ∈ range D, 0 ≤ μ d) (h0 : 0 < μ 0)
    (ht : 2 * (∑ d ∈ range D, μ d) ≤ ν)
    (hstrict : 2 * (∑ d ∈ range D, μ d) < ν ∨
      ∃ k ∈ range D, 1 ≤ k ∧ 0 < μ k) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ paperEta D μ q = ν := by
  have he : paperEta D μ 1 = 2 * ∑ d ∈ range D, μ d := by
    norm_num [paperEta]
  obtain ⟨b, hb, hb1, hlow⟩ : ∃ b, 0 < b ∧ b ≤ 1 ∧ paperEta D μ b < ν := by
    rcases ht.eq_or_lt with eq | lt
    · have hl := paperEta_left hμ (hstrict.resolve_left eq.not_lt)
      have hp := (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio 1))
      obtain ⟨b,hb,hb1,h⟩ := (hp.and (eventually_mem_nhdsWithin.and hl)).exists
      exact ⟨b, hb, le_of_lt hb1, h.trans_eq (he.trans eq)⟩
    · exact ⟨1, zero_lt_one, le_rfl, he.trans_lt lt⟩
  have hh := (paperEta_zero hD hμ h0).eventually (eventually_gt_atTop ν)
  have hsmall := (eventually_lt_nhds hb).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨a,ha,hab,hhigh⟩ := (eventually_mem_nhdsWithin.and (hsmall.and hh)).exists
  have hc : ContinuousOn (paperEta D μ) (Set.Icc a b) :=
    (numerator_continuous D μ).continuousOn.div continuousOn_id
      (fun _ hx => (lt_of_lt_of_le ha hx.1).ne')
  obtain ⟨q, ⟨haq, hqb⟩, hq⟩ := intermediate_value_Ioo' hab.le hc
    (show ν ∈ Set.Ioo (paperEta D μ b) (paperEta D μ a) from ⟨hlow, hhigh⟩)
  have hqp : 0 < q := lt_trans ha haq
  exact ⟨q, hqp, hqb.trans_le hb1, hq⟩

/-- The same root satisfies the displayed η equation with the paper's exponents. -/
theorem paper_parameter_sum
    (hD : 0 < D) (hμ : ∀ d ∈ range D, 0 ≤ μ d) (h0 : 0 < μ 0)
    (ht : 2 * (∑ d ∈ range D, μ d) ≤ ν)
    (hstrict : 2 * (∑ d ∈ range D, μ d) < ν ∨
      ∃ k ∈ range D, 1 ≤ k ∧ 0 < μ k) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (∑ d ∈ range D, μ d * (q^((d : ℤ)-1) + q^(d+1))) = ν := by
  obtain ⟨q, hq, hq1, he⟩ := paper_parameter hD hμ h0 ht hstrict
  refine ⟨q, hq, hq1, ?_⟩
  rw [← paperEta_eq D μ hq]
  exact he

end FirstFit.FiniteRange
