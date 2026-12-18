import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FirstFit
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α]

def Nearest (s : Finset α) (x y : α) : Prop :=
  x < y ∧ ∀ z ∈ s, x < z → z < y → False

def Side (s : Finset α) (x : α) (b : Bool) (y : α) : Prop :=
  y ∈ s ∧ (if b then Nearest s x y else Nearest s y x)

def nv (s : Finset α) (x : α) (b : Bool) (f : α → ℝ) : ℝ :=
  if h : ∃ y, Side s x b y then f h.choose else 0

def NearCover (s : Finset α) (C : α → Prop) (x : α) : Prop :=
  C x ∨ ∃ y ∈ s, C y ∧ (Nearest s x y ∨ Nearest s y x)

structure Cert (s : Finset α) (C : α → Prop) (r : α → ℝ)
    (K θ ν μ : ℝ) : Prop where
  safe : ∀ x ∈ s, NearCover s C x → 0 ≤ r x
  quiet : ∀ x ∈ s, ¬NearCover s C x → r x ≤ 0
  bound : ∀ x ∈ s, ν * r x - μ * (nv s x false r + nv s x true r)
    ≤ K * (if C x then 1 else 0) - θ

theorem side_unique {s : Finset α} {x y z : α} {b : Bool}
    (h : Side s x b y) (k : Side s x b z) : y = z := by
  cases b <;> simp only [Side, Bool.false_eq_true, ↓reduceIte] at h k
  · exact le_antisymm (le_of_not_gt fun e => k.2.2 y h.1 e h.2.1)
      (le_of_not_gt fun e => h.2.2 z k.1 e k.2.1)
  · exact le_antisymm (le_of_not_gt fun e => h.2.2 z k.1 k.2.1 e)
      (le_of_not_gt fun e => k.2.2 y h.1 h.2.1 e)

theorem nv_eq {s : Finset α} {x y : α} {b : Bool} (h : Side s x b y)
    (f : α → ℝ) : nv s x b f = f y := by
  have e : ∃ z, Side s x b z := ⟨y,h⟩
  unfold nv
  rw [dif_pos e, side_unique e.choose_spec h]

theorem nv_none {s : Finset α} {x : α} {b : Bool} (h : ¬∃ y, Side s x b y)
    (f : α → ℝ) : nv s x b f = 0 := by simp [nv,h]
end
end FirstFit
