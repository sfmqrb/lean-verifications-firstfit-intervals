import Uniform
import Example

/-! # A flat quiet payment and the run rule on Figure 1 at height four -/

namespace FirstFit.FlatCharge
open Words

def row : Word where
  length := 9
  mark i := decide (i = 2 ∨ i = 9)
  inside := by
    intro i hi
    rcases of_decide_eq_true hi with rfl | rfl <;> decide

theorem row_coverage (i : ℕ) : row.mark i = true ↔ FigureOne.C 4 i := by
  simp [row, FigureOne.C]
  omega

inductive Letter where | C | S | Q
open Letter

def status (X : Word) (i : ℤ) : Letter :=
  if X.mark i then C else if X.mark (i-1) || X.mark (i+1) then S else Q

theorem row_status :
    [1, 2, 3, 4, 5, 6, 7, 8, 9].map (status row) = [S, C, S, Q, Q, Q, Q, S, C] := rfl

noncomputable def rate (t : ℝ) (X : Word) : Vector := fun i =>
  if 1 ≤ i ∧ i ≤ X.length then
    match status X i with
    | C => 1
    | S => 0
    | Q => -t
  else 0

noncomputable def drop (r : Vector) (i : ℤ) := -nearest (5/2) 1 r i

theorem flat_drops (t : ℝ) :
    drop (rate t row) 3 = 1-t ∧ drop (rate t row) 5 = t/2 := by
  change -(5/2 * (0 : ℝ) - 1 * (1 + -t)) = 1-t ∧
    -(5/2 * (-t) - 1 * (-t + -t)) = t/2
  constructor <;> ring

/-- Neither tested position is covered, so the allowance L is arbitrary. -/
def test (L t : ℝ) (i : ℤ) : Prop :=
  nearest (5/2) 1 (rate t row) i ≤ (if row.mark i then L else 0) - 1/2

theorem flat_tests (L t : ℝ) : (test L t 3 ↔ t ≤ 1/2) ∧ (test L t 5 ↔ 1 ≤ t) := by
  have ⟨h3, h5⟩ := flat_drops t
  unfold drop at h3 h5
  change (_ ≤ (0 : ℝ) - 1/2 ↔ _) ∧ (_ ≤ (0 : ℝ) - 1/2 ↔ _)
  constructor <;> constructor <;> intro h <;> linarith

theorem no_flat_charge (L t : ℝ) :
    ¬ ∀ i : ℤ, 1 ≤ i → i ≤ row.length → test L t i := by
  intro h
  have hs := (flat_tests L t).1.mp (h 3 (by decide) (by decide))
  have hq := (flat_tests L t).2.mp (h 5 (by decide) (by decide))
  linarith

/-- Compute both drops on the old live set, before column 6 leaves. -/
theorem run_drops :
    let r : Vector := fun i => if 1 ≤ i ∧ i ≤ row.length then
      runRate (1/2) (FigureOne.state 3).live (FigureOne.C 4) i.toNat else 0
    drop r 3 = 17/32 ∧ drop r 5 = 33/64 := by
  rw [FigureOne.at_three.1]
  let v := runRate (1/2) FigureOne.P (FigureOne.C 4)
  have h2 : v 2 = 1 := runRate_covered (Or.inl rfl)
  have h3 : v 3 = 0 := by
    apply runRate_supported (by simp [FigureOne.C])
    exact .inr ⟨2, by simp [FigureOne.P], Or.inl rfl, .inr ⟨by decide, by intro z _; omega⟩⟩
  obtain ⟨h4, h5, h6, _⟩ := FigureOne.payments
  change -(5/2 * v 3 - 1 * (v 2 + v 4)) = 17/32 ∧
    -(5/2 * v 5 - 1 * (v 4 + v 6)) = 33/64
  constructor <;> linarith

/-- Geometric sequences cancel in the interior of the nearest-neighbor operator. -/
theorem geometric_identity {q : ℝ} (hq : q ≠ 0) (j : ℕ) :
    (q + 1/q) * q^(j+1) = q^j + q^(j+2) := by
  rw [pow_succ q (j+1), pow_succ q j]
  field_simp
  ring

end FirstFit.FlatCharge
