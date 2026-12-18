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
# The geometric weights on the integer line

At a quiet position, one side of each symmetric pair gives the exact
geometric ratio and the opposite side gives at least the corresponding
lower bound. When the latter position is the center the bound uses A*q ≤ 1.
-/

namespace FirstFit.FiniteRange

noncomputable def shape (q A : ℝ) (i : ℤ) : ℝ :=
  if i = 0 then 1 else A*q^(i.natAbs-1)

@[simp] theorem shape_neg (q A : ℝ) (i : ℤ) :
    shape q A (-i) = shape q A i := by simp [shape]

private theorem shape_pair_pos {q A : ℝ} (hq : 0 < q) (h1 : q < 1)
    (ha : 1 ≤ A) (hAq : A*q ≤ 1) (i : ℤ) (hi : 2 ≤ i) (d : ℕ) :
    (1+q^2)*q^d*shape q A i ≤
      q*(shape q A (i-((d:ℤ)+1))+shape q A (i+((d:ℤ)+1))) := by
  have hi0 : i ≠ 0 := by omega
  have hp : i + ((d:ℤ)+1) ≠ 0 := by omega
  have ha0 : 0 ≤ A := by linarith only [ha]
  have hright : q * shape q A (i+((d:ℤ)+1)) = q^2 * q^d * shape q A i := by
    have ht : (i+((d:ℤ)+1)).natAbs-1 = (i.natAbs-1)+d+1 := by omega
    rw [shape, if_neg hp, shape, if_neg hi0, ht, pow_succ, pow_add]
    ring
  have hleft : q^d * shape q A i ≤ q * shape q A (i-((d:ℤ)+1)) := by
    have he : q^d * shape q A i = A*q^(d + (i.natAbs-1)) := by
      rw [shape, if_neg hi0, pow_add]
      ring
    rw [he, shape]
    split
    · rename_i hz
      have hb : 2 ≤ d + (i.natAbs-1) := by omega
      calc
        _ ≤ A*q^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h1.le hb) ha0
        _ ≤ q*1 := by linarith only [mul_le_mul_of_nonneg_right hAq hq.le]
    · have hb : (i-((d:ℤ)+1)).natAbs-1+1 ≤ d + (i.natAbs-1) := by omega
      calc
        _ ≤ A*q^((i-((d:ℤ)+1)).natAbs-1+1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h1.le hb) ha0
        _ = _ := by rw [pow_succ]; ring
  rw [mul_add, hright]
  linarith only [hleft]

theorem shape_pair {q A : ℝ} (hq : 0 < q) (h1 : q < 1) (ha : 1 ≤ A)
    (hAq : A*q ≤ 1) (i : ℤ) (hi : 2 ≤ i.natAbs) (d : ℕ) :
    (1+q^2)*q^d*shape q A i ≤
      q*(shape q A (i-((d:ℤ)+1))+shape q A (i+((d:ℤ)+1))) := by
  by_cases hp : 2 ≤ i
  · exact shape_pair_pos hq h1 ha hAq i hp d
  · have h := shape_pair_pos hq h1 ha hAq (-i) (by omega) d
    rw [show -i-((d:ℤ)+1) = -(i+((d:ℤ)+1)) by omega,
        show -i+((d:ℤ)+1) = -(i-((d:ℤ)+1)) by omega,
        shape_neg, shape_neg, shape_neg, add_comm (shape _ _ _)] at h
    exact h

end FirstFit.FiniteRange
