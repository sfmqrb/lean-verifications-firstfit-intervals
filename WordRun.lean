import WordLift
import Example -- Reuse the generated equation for State.step during combined replay.
/-!
# The literal word rule and its live trajectory

The proof of the word inequality adapts the zero extension in Barrier.lean
without a nonempty-mark hypothesis. Equality of live trajectories only
compares bank entries that are defined in the paper.
-/

open scoped Classical
namespace FirstFit.Spot
noncomputable section
open Words
variable {α : Type} [LinearOrder α]

/-- Apply the run rule to the integer row 1 through n and pad each side by zero. -/
def wordRun (q : ℝ) (X : Word) : Vector :=
  fun i => if i ∈ Finset.Icc (1 : ℤ) X.length then
    runRate q (Finset.Icc (1 : ℤ) X.length) (fun j => X.mark j = true) i else 0

private lemma nearest_Icc {a b x y : ℤ} (hx : x ∈ Finset.Icc a b)
    (hy : y ∈ Finset.Icc a b) :
    Nearest (Finset.Icc a b) x y ↔ y = x+1 := by
  constructor
  · rintro ⟨hxy, hgap⟩
    have hmid : x+1 ∈ Finset.Icc a b := by
      simp only [Finset.mem_Icc] at hx hy ⊢
      omega
    have hno : ¬ x+1 < y := hgap _ hmid (by omega)
    omega
  · rintro rfl
    exact ⟨by omega, by intro z _; omega⟩

/-- The signs and per-position inequality hold even if every position is quiet. -/
theorem wordRun_all {q : ℝ} (hq : 0 < q) (h1 : q < 1) (X : Word) :
    Signs 1 X.length X.mark (wordRun q X) ∧
    ∀ i : ℤ, 1 ≤ i → i ≤ X.length →
      nearest (q+1/q) 1 (wordRun q X) i ≤ (if X.mark i then 1+1/q else 0) - (1-q) := by
  let a : ℤ := 1
  let b : ℤ := X.length
  let C := X.mark
  let s := Finset.Icc a b
  let r := runRate q s (fun j => C j = true)
  have h := run_cert hq h1 s (fun j => C j = true)
  have hmem (i : ℤ) (hi : C i = true) : i ∈ s := Finset.mem_Icc.mpr (X.inside i hi)
  let r' : ℤ → ℝ := fun i => if i ∈ s then r i else 0
  have hone {i : ℤ} (hi : i ∈ s) : r' i = r i := if_pos hi
  have hneigh {i : ℤ} (hi : i ∈ s) :
      NearCover s (fun j => C j = true) i ↔
        (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) := by
    constructor
    · rintro (hc | ⟨j, hj, hc, hnear | hnear⟩)
      · exact .inr (.inl hc)
      · rw [← (nearest_Icc hi hj).mp hnear]
        exact .inr (.inr hc)
      · have hj' := (nearest_Icc hj hi).mp hnear
        rw [show i-1 = j by omega]
        exact .inl hc
    · rintro (hc | hc | hc)
      · exact .inr ⟨i-1, hmem _ hc, hc,
          .inr ((nearest_Icc (hmem _ hc) hi).mpr (by omega))⟩
      · exact .inl hc
      · exact .inr ⟨i+1, hmem _ hc, hc, .inl ((nearest_Icc hi (hmem _ hc)).mpr rfl)⟩
  change Signs a b C r' ∧ ∀ i : ℤ, a ≤ i → i ≤ b →
    (q+1/q)*r' i - 1*(r' (i-1) + r' (i+1)) ≤ (if C i then 1+1/q else 0) - (1-q)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i ho
    exact if_neg (by simp only [s, Finset.mem_Icc]; omega)
  · intro i ha hb hn
    have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha, hb⟩
    rw [hone hi]
    exact h.safe i hi ((hneigh hi).mpr hn)
  · intro i ha hb hl hc hr
    have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha, hb⟩
    rw [hone hi]
    exact h.quiet i hi (by simp [hneigh hi, hl, hc, hr])
  · intro i ha hb
    have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha, hb⟩
    have hl : r' (i-1) = nv s i false r := by
      by_cases hy : i-1 ∈ s
      · have hs : Side s i false (i-1) :=
          ⟨hy, (nearest_Icc hy hi).mpr (by omega)⟩
        rw [hone hy, nv_eq hs]
      · have hn : ¬ ∃ j, Side s i false j := by
          rintro ⟨j, hj, hjn⟩
          have he := (nearest_Icc hj hi).mp hjn
          exact hy (by rw [show i-1 = j by omega]; exact hj)
        rw [nv_none hn]
        exact if_neg hy
    have hr : r' (i+1) = nv s i true r := by
      by_cases hy : i+1 ∈ s
      · have hs : Side s i true (i+1) := ⟨hy, (nearest_Icc hi hy).mpr rfl⟩
        rw [hone hy, nv_eq hs]
      · have hn : ¬ ∃ j, Side s i true j := by
          rintro ⟨j, hj, hjn⟩
          have he := (nearest_Icc hi hj).mp hjn
          exact hy (by rw [← he]; exact hj)
        rw [nv_none hn]
        exact if_neg hy
    rw [hone hi, hl, hr]
    have hu := h.bound i hi
    by_cases hc : C i = true <;> simpa [hc] using hu

/-- This specific function is a witness for the status-word certificate. -/
theorem wordRun_fixed {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    Fixed (wordRun q) (1+1/q) (1-q) (q+1/q) 1 :=
  fun X => ⟨(wordRun_all hq h1 X).1, fun _ => (wordRun_all hq h1 X).2⟩

/-- Reading a live row as a word preserves the run rule at every live position. -/
theorem lift_wordRun (q : ℝ) (s : Finset α) (C : α → Prop) {x : α} (hx : x ∈ s) :
    lift (wordRun q) s C x = runRate q s C x := by
  obtain ⟨bounds, surj, lt⟩ := pos_props s
  let t := Finset.Icc (1 : ℤ) (word s C).length
  have hmap (y : α) (hy : y ∈ s) : pos s y ∈ t := Finset.mem_Icc.mpr (bounds y hy)
  have onto (i : ℤ) (hi : i ∈ t) : ∃ y ∈ s, pos s y = i :=
    surj i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have mark (y : α) (hy : y ∈ s) : C y ↔ (word s C).mark (pos s y) = true := by
    constructor
    · intro hc
      exact decide_eq_true ⟨y,hy,rfl,hc⟩
    · intro hc
      obtain ⟨z,hz,he,hcz⟩ := of_decide_eq_true hc
      have heq : z = y := le_antisymm
        (le_of_not_gt fun l => (ne_of_lt ((lt y hy z hz).mpr l)) he.symm)
        (le_of_not_gt fun l => (ne_of_lt ((lt z hz y hy).mpr l)) he)
      exact heq ▸ hcz
  unfold lift wordRun
  rw [if_pos (hmap _ hx)]
  exact (runRate_relabel (D := fun i => (word s C).mark i = true)
    (pos s) hmap onto lt mark q hx).symm

/-- At every height the two descriptions produce the same live set and
the same credit at every live column, for any input matrix. -/
theorem run_trajectory_eq (q : ℝ) (P : Finset α) (M : ℕ → α → Prop) (h : ℕ) (hp : 1 ≤ h) :
    let U := process P M (lift (wordRun q)) h
    let W := runProcess q P M h
    U.live = W.live ∧ ∀ x ∈ U.live, U.bank x = W.bank x := by
  unfold runProcess
  induction h, hp using Nat.le_induction with
  | base =>
    simp [process_one]
  | succ h hp ih =>
    obtain ⟨eq, bank⟩ := ih
    rw [process_next _ _ _ hp, process_next P M (runRate q) hp]
    simp only [State.step, ← eq]
    constructor
    · ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      rw [bank x hx, lift_wordRun q _ _ hx]
    · intro x hx
      have old := (Finset.mem_filter.mp hx).1
      rw [bank x old, lift_wordRun q _ _ old]

#print axioms wordRun_all
#print axioms wordRun_fixed
#print axioms lift_wordRun
#print axioms run_trajectory_eq
end
end FirstFit.Spot

namespace FirstFit.Spot
open scoped Classical
/-- Beyond the domain of the paper, equality of all entries would be false.
At height one the sole column is absent. Its unused bank values can differ. -/
theorem unused_entries (q : ℝ) :
    let M := fun h : ℕ => fun _ : ℕ => h = 2
    let U := process {0} M (lift (wordRun q)) 2
    let W := runProcess q {0} M 2
    U.live = ∅ ∧ W.live = ∅ ∧ U.bank 0 = 0 ∧ W.bank 0 = 1 := by
  intro M U W
  have h : lift (wordRun q) (∅ : Finset ℕ) (M 2) 0 = 0 := by
    unfold lift wordRun
    rw [if_neg]
    simp [word]
  simp [U, W, runProcess, process, State.step, M, runRate]
  simpa [M] using h

#print axioms unused_entries
end FirstFit.Spot
