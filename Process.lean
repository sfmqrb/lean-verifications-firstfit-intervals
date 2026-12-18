import Columns
import Row

/-!
# Construction 4.1 for arbitrary coverage matrices

`P` is the ordered set of columns. `C h x` is the entry at height `h`
and column `x`. A rate function takes the current live set and coverage,
then returns the change for a given column. The proofs allow this general
interface and impose no numerical certificate on the rate function.
-/

namespace FirstFit
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α]
variable (P : Finset α) (C : ℕ → α → Prop)
  (r : Finset α → (α → Prop) → α → ℝ)

/-- Heights start at one. The unused value at zero duplicates the initial state. -/
def process : ℕ → State α
  | 0 => ⟨P.filter (C 1), fun _ => 0⟩
  | h+1 =>
    if h = 0 then ⟨P.filter (C 1), fun _ => 0⟩ else
      let s := process h
      s.step (C (h+1)) (r s.live (C (h+1)))

theorem process_one : process P C r 1 = ⟨P.filter (C 1), fun _ => 0⟩ := by
  simp [process]

theorem process_next {h : ℕ} (hp : 1 ≤ h) :
    process P C r (h+1) = (process P C r h).step (C (h+1))
      (r (process P C r h).live (C (h+1))) := by
  rw [process, if_neg (Nat.ne_of_gt hp)]

theorem process_sub {h : ℕ} (hp : 1 ≤ h) :
    (process P C r (h+1)).live ⊆ (process P C r h).live := by
  rw [process_next P C r hp]
  exact State.sub _ _ _

theorem process_retains {h : ℕ} (hp : 1 ≤ h) {x : α}
    (hx : x ∈ (process P C r h).live)
    (hc : NearCover (process P C r h).live (C (h+1)) x) :
    x ∈ (process P C r (h+1)).live := by
  rw [process_next P C r hp]
  exact State.keep _ _ _ hx hc

/-- Lemma 4.2(i). Only the sign condition at covered and supported
positions is used. -/
theorem process_ok (hsafe : ∀ s D x, x ∈ s → NearCover s D x → 0 ≤ r s D x)
    (h : ℕ) : (process P C r h).ok := by
  induction h with
  | zero => exact fun _ _ => le_rfl
  | succ h ih =>
    by_cases hh : h = 0
    · subst h
      rw [process_one]
      exact fun _ _ => le_rfl
    rw [process_next P C r (Nat.one_le_iff_ne_zero.mpr hh)]
    exact State.step_ok_of_safe _ _ _ ih (hsafe _ _)

/-- Lemma 4.2(ii). A removed column was quiet and could not afford
its payment. Exact equality is sufficient to stay. -/
theorem process_removed {h : ℕ} (hp : 1 ≤ h) {x : α}
    (hx : x ∈ (process P C r h).live) (hd : x ∉ (process P C r (h+1)).live) :
    ¬NearCover (process P C r h).live (C (h+1)) x ∧
    (process P C r h).bank x < -r (process P C r h).live (C (h+1)) x := by
  rw [process_next P C r hp] at hd
  exact State.removed _ _ _ hx hd

/-- The actual trajectory of the run rule with the prescribed parameter. -/
def runProcess (q : ℝ) (P : Finset α) (C : ℕ → α → Prop) : ℕ → State α :=
  process P C (runRate q)

/-- Safety of covered and supported positions does not require a restriction
on the parameter. The full numerical certificate requires 0 < q < 1. -/
theorem runProcess_ok (q : ℝ) (h : ℕ) : (runProcess q P C h).ok :=
  process_ok P C (runRate q) (fun _ _ _ _ hc => runRate_safe hc) h

/-- The same explicit run-rule trajectory reaches the top on every wall. -/
theorem Wall.runProcess_nonempty {V : Type} [Fintype V] (G : Wall V α) (q : ℝ) :
    (runProcess q (Finset.univ.image G.left) G.covered G.m).live.Nonempty := by
  apply G.tall_nonempty (fun h => (runProcess q (Finset.univ.image G.left) G.covered h).live)
  · simp only [runProcess, process_one]
  · exact fun h hp _ x hx hn => process_retains _ _ _ hp hx hn

end
end FirstFit
