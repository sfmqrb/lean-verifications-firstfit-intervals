import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Run

/-!
# The exact test-weight sum in equation (6.2)

The two end weights at distance N + 1 are zero. The two weights at
distance one do not incur a truncation cost. Thus each half has N,
rather than N + 1, copies of the error term.
-/

namespace FirstFit.FiniteRange

open Finset Filter
open scoped Topology

/-- Test weights on the row with positions −N−1 through N+1, zero outside. -/
noncomputable def finiteWeight (q A : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  if i = 0 then 1
  else if i.natAbs = 1 then A
  else if i.natAbs ≤ N+1 then A * (q^(i.natAbs-1) - q^N)
  else 0

theorem paired_sum (n : ℕ) (w : ℤ → ℝ) :
    (∑ i ∈ Icc (-(n : ℤ)) (n : ℤ), w i) =
      w 0 + ∑ j ∈ range n, (w ((j:ℤ)+1) + w (-((j:ℤ)+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Icc (-((n:ℤ)+1)) ((n:ℤ)+1) =
        insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [Nat.cast_succ, e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    ring

/-- The exact finite identity holds for all real parameters and even for N = 0. -/
theorem exact_weight_sum (q A : ℝ) (N : ℕ) :
    (∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), finiteWeight q A N i) =
      1 + 2*A*((∑ j ∈ range (N+1), q^j) - N*q^N) := by
  let w := finiteWeight q A N
  have he : (∑ j ∈ range N,
        (w (((j+1:ℕ):ℤ)+1) + w (-(((j+1:ℕ):ℤ)+1)))) =
      2*A*((∑ j ∈ range N, q^(j+1)) - N*q^N) := by
    rw [show (N:ℝ)*q^N = ∑ _j ∈ range N, q^N by simp, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    let x : ℤ := ((j+1:ℕ):ℤ)+1
    change w x + w (-x) = 2*A*(q^(j+1) - q^N)
    have h0 : x ≠ 0 := by unfold x; omega
    have h1 : x.natAbs ≠ 1 := by unfold x; omega
    have h2 : x.natAbs ≤ N+1 := by unfold x; omega
    have hx : x.natAbs-1 = j+1 := by unfold x; omega
    simp only [w, finiteWeight, neg_eq_zero, Int.natAbs_neg, if_neg h0, if_neg h1,
      if_pos h2, hx]
    ring
  have hc : w 0 = 1 := by simp [w, finiteWeight]
  have h1 : w (↑(0:ℕ)+1) + w (-(↑(0:ℕ)+1)) = 2*A := by
    norm_num [w, finiteWeight]
    ring
  change (∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), w i) = _
  rw [show -(N:ℤ)-1 = -((N:ℤ)+1) by omega, ← Nat.cast_succ,
    paired_sum, hc, sum_range_succ', he, h1, sum_range_succ', pow_zero]
  ring

/-- Limit of the actual finite sums with arbitrary amplitude A. -/
theorem exact_weight_limit {q : ℝ} (hq : 0 < q) (h1 : q < 1) (A : ℝ) :
    Tendsto (fun N : ℕ => ∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), finiteWeight q A N i)
      atTop (𝓝 (1 + 2*A/(1-q))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1
  have he := tendsto_self_mul_const_pow_of_lt_one hq.le h1
  have hsum := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((((tendsto_const_nhds (x:=(1:ℝ))).sub (hp.mul_const q)).div_const (1-q)).sub he
      |>.const_mul (2*A))
  have hgeom (N : ℕ) : (∑ j ∈ range (N+1), q^j) = (1-q^N*q)/(1-q) := by
    rw [geom_sum_eq h1.ne, pow_succ, ← neg_div_neg_eq, neg_sub, neg_sub]
  simpa only [exact_weight_sum, hgeom, zero_mul, sub_zero, mul_one_div] using hsum

/-- At the amplitude of equation (6.2), the limiting weight is K(q). -/
theorem exact_weight_limit_runK {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    Tendsto (fun N : ℕ => ∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1),
        finiteWeight q ((q+1/q)/2) N i)
      atTop (𝓝 (runK q)) := by
  have he : 1 + 2*((q+1/q)/2)/(1-q) = runK q := by
    unfold runK
    field_simp [hq.ne', (sub_pos.mpr h1).ne']
    ring
  rw [← he]
  exact exact_weight_limit hq h1 _

end FirstFit.FiniteRange
