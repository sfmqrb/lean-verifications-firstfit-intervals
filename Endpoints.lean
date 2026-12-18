import Run

/-! The paper permits the formal index −1. The original Lean code
uses two branches and nonnegative indices. Here we compare the formulas. -/
namespace FirstFit.Spot
noncomputable section

def costZ (q : ℝ) (a b : ℤ) : ℝ :=
  q / (1 - q) * (1 - q ^ (a+1)) * (1 - q ^ (b+1))

theorem costZ_nat (q : ℝ) (a b : ℕ) : costZ q a b = runCost q a b := by
  unfold costZ runCost
  rw [← Int.natCast_succ, ← Int.natCast_succ, zpow_natCast, zpow_natCast]

theorem costZ_symm (q : ℝ) (a b : ℤ) : costZ q a b = costZ q b a := by
  unfold costZ
  ring

theorem costZ_edge (q : ℝ) (i : ℤ) :
    costZ q (-1) i = 0 ∧ costZ q i (-1) = 0 := by simp [costZ]

theorem costZ_nonneg {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    {a b : ℤ} (ha : -1 ≤ a) (hb : -1 ≤ b) : 0 ≤ costZ q a b := by
  by_cases h : a = -1
  · rw [h, (costZ_edge _ _).1]
  by_cases h' : b = -1
  · rw [h', (costZ_edge _ _).2]
  have e : costZ q a b = runCost q a.toNat b.toNat := by
    rw [← costZ_nat, Int.toNat_of_nonneg (show 0 ≤ a by omega),
      Int.toNat_of_nonneg (show 0 ≤ b by omega)]
  rw [e]
  exact runCost_nonneg hq h1 _ _

theorem signed_edges (q : ℝ) (a b : ℕ) :
    runLeft q a b = -costZ q ((a:ℤ)-1) (b+1) ∧
    runRight q a b = -costZ q (a+1) ((b:ℤ)-1) := by
  constructor
  · cases a with
    | zero => simp [runLeft,costZ]
    | succ a => simpa [runLeft] using congrArg Neg.neg (costZ_nat q a (b+1)).symm
  · cases b with
    | zero => simp [runRight,costZ]
    | succ b => simpa [runRight] using congrArg Neg.neg (costZ_nat q (a+1) b).symm

/-- Equation (5.3) with the exact boundary convention of (4.1). -/
theorem paper_identity {q : ℝ} (hq : 0 < q) (h1 : q < 1) (a b : ℕ) :
    (q+1/q)*costZ q a b - costZ q ((a:ℤ)-1) (b+1) - costZ q (a+1) ((b:ℤ)-1) =
      (1-q)*(1 + q^(a+b+2)) := by
  have h := run_quiet_eq hq h1 a b
  rw [(signed_edges q a b).1, (signed_edges q a b).2, ← costZ_nat] at h
  linarith only [h]

theorem middle_pair (q : ℝ) (a : ℕ) :
    runCost q a (a+1) = runCost q (a+1) a := runCost_symm q a _

/-- The numerical implication in Section 2, conditional on the two cited estimates. -/
theorem earlier_count {m T C S Q : ℕ} (hm : m ≤ T) (hsum : T = C + S + Q)
    (hs : 2 * S ≤ T) (hq : Q ≤ 3 * C) : m ≤ 8 * C := by omega

#print axioms costZ_nonneg
#print axioms paper_identity
#print axioms middle_pair
#print axioms earlier_count
end
end FirstFit.Spot
