import Process

/-!
# Rational costs and credits at q = 1/2

Use the formula in Section 2 as a rational witness. Every update adds
a rational rate to the previous credit of a surviving column.
-/

namespace FirstFit

/-- The cost in Section 2, computed entirely in the rationals. -/
theorem half_cost (a b : ℕ) :
    runCost (1/2) a b =
      (((1 - (1/2)^(a+1)) * (1 - (1/2)^(b+1)) : ℚ) : ℝ) := by
  unfold runCost
  push_cast
  norm_num

variable {α : Type} [LinearOrder α]

theorem half_rate (s : Finset α) (D : α → Prop) (x : α) :
    ∃ r : ℚ, runRate (1/2) s D x = (r : ℝ) := by
  unfold runRate
  split
  · exact ⟨1, Rat.cast_one.symm⟩
  split
  · exact ⟨0, Rat.cast_zero.symm⟩
  rw [half_cost, ← Rat.cast_neg]
  exact ⟨_, rfl⟩

/-- Section 5.4. All live credits are rational for any binary matrix. -/
theorem half_credits (P : Finset α) (C : ℕ → α → Prop)
    (h : ℕ) (hh : 1 ≤ h) (x : α) (hx : x ∈ (runProcess (1/2) P C h).live) :
    ∃ k : ℚ, (runProcess (1/2) P C h).bank x = (k : ℝ) := by
  unfold runProcess at hx ⊢
  induction h, hh using Nat.le_induction with
  | base =>
    rw [process_one]
    exact ⟨0, Rat.cast_zero.symm⟩
  | succ h hp ih =>
    obtain ⟨k,hk⟩ := ih (process_sub _ _ _ hp hx)
    obtain ⟨r,hr⟩ := half_rate (process P C (runRate (1/2)) h).live (C (h+1)) x
    refine ⟨k + r, ?_⟩
    rw [process_next _ _ _ hp, Rat.cast_add, ← hk, ← hr]
    rfl

end FirstFit
