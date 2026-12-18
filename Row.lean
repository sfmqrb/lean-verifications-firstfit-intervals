import Shared
import Run

/-!
# The run rule on an arbitrary finite ordered row

The lengths are counts in the current row, not distances in the ambient order.
In particular, no assumption of consecutive integers, nonempty runs, or coverage
at some position is needed. The run identity itself is proved in `Run`.
-/

noncomputable section
open Classical
namespace FirstFit

section Counting

variable {α : Type*}

/-- The consecutive part strictly before `x` in the direction `r`. Taking
`r = (· > ·)` counts on the right. The inner quantifier includes `y` itself. -/
def runPart (S : Finset α) (r : α → α → Prop) (Q : α → Prop) [DecidablePred Q] (x : α) : Finset α :=
  S.filter fun y => r y x ∧ ∀ z ∈ S, r z x → ¬ r z y → Q z

private theorem runPart_empty {S : Finset α} {r : α → α → Prop}
    {Q : α → Prop} [DecidablePred Q] {x : α} (h : ∀ z ∈ S, ¬ r z x) :
    (runPart S r Q x).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨hys, hxy, _⟩ := Finset.mem_filter.mp hy
  exact h y hys hxy

/-- Across one step, a quiet position extends a run and any other position
resets it. The same proof applies to the two directions. -/
private theorem runPart_step [DecidableEq α] {S : Finset α} {r : α → α → Prop}
    {Q : α → Prop} [DecidablePred Q] {x y : α} (hy : y ∈ S)
    (hirr : ¬ r y y) (hasym : ∀ z, r z y → ¬ r y z)
    (hcut : ∀ z ∈ S, r z x ↔ r z y ∨ z = y) :
    (runPart S r Q x).card = if Q y then (runPart S r Q y).card + 1 else 0 := by
  have hxy := (hcut y hy).mpr (Or.inr rfl)
  by_cases h : Q y
  · rw [if_pos h]
    have hs : runPart S r Q x = insert y (runPart S r Q y) := by
      ext z
      simp only [runPart, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, hr, hall⟩
        rcases (hcut z hz).mp hr with hzy | rfl
        · exact Or.inr ⟨hz, hzy, fun w hw hwy =>
            hall w hw ((hcut w hw).mpr (Or.inl hwy))⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hz, hr, hall⟩)
        · refine ⟨hy, hxy, ?_⟩
          intro w hw hwx hn
          rcases (hcut w hw).mp hwx with hw' | rfl
          · exact (hn hw').elim
          · exact h
        · refine ⟨hz, (hcut z hz).mpr (Or.inl hr), ?_⟩
          intro w hw hwx hn
          rcases (hcut w hw).mp hwx with hw' | rfl
          · exact hall w hw hw' hn
          · exact h
    rw [hs, Finset.card_insert_of_not_mem]
    exact fun hm => hirr (Finset.mem_filter.mp hm).2.1
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hzs, hzx, hall⟩ := Finset.mem_filter.mp hz
    apply h
    apply hall y hy hxy
    rcases (hcut z hzs).mp hzx with hzy | rfl
    · exact hasym z hzy
    · exact hirr

end Counting

variable {α : Type} [LinearOrder α]

/-- Number of consecutive quiet predecessors. -/
def runA (s : Finset α) (C : α → Prop) (x : α) : ℕ :=
  (runPart s (· < ·) (fun z => ¬ NearCover s C z) x).card

/-- Number of consecutive quiet successors. -/
def runB (s : Finset α) (C : α → Prop) (x : α) : ℕ :=
  (runPart s (· > ·) (fun z => ¬ NearCover s C z) x).card

variable {s : Finset α} {C : α → Prop} {x y : α}

private theorem runA_step (hy : y ∈ s) (h : Nearest s y x) :
    runA s C x = if ¬ NearCover s C y then runA s C y + 1 else 0 := by
  unfold runA
  refine runPart_step (Q := fun z => ¬ NearCover s C z) (r := (· < ·)) (x := x) hy (lt_irrefl _) (fun _ h' => not_lt_of_ge h'.le) ?_
  intro z hz
  constructor
  · intro hzx
    exact (lt_or_eq_of_le (le_of_not_gt (fun hyz => h.2 z hz hyz hzx)))
  · rintro (hzy | rfl)
    · exact lt_trans hzy h.1
    · exact h.1

private theorem runB_step (hy : y ∈ s) (h : Nearest s x y) :
    runB s C x = if ¬ NearCover s C y then runB s C y + 1 else 0 := by
  unfold runB
  refine runPart_step (Q := fun z => ¬ NearCover s C z) (r := (· > ·)) (x := x) hy (lt_irrefl _) (fun _ h' => not_lt_of_ge h'.le) ?_
  intro z hz
  constructor
  · intro hxz
    exact (lt_or_eq_of_le (le_of_not_gt (fun hzy => h.2 z hz hxz hzy))).imp_right Eq.symm
  · rintro (hyz | rfl)
    · exact lt_trans h.1 hyz
    · exact h.1

private theorem runA_none (h : ¬∃ y, Side s x false y) :
    runA s C x = 0 := by
  apply runPart_empty
  intro z hz hzx
  let t := s.filter (· < x)
  have ht : t.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz,hzx⟩⟩
  have hm := Finset.mem_filter.mp (show t.max' ht ∈ t from t.max'_mem ht)
  apply h
  refine ⟨t.max' ht, hm.1, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hm.2, fun u hu hmu hux =>
    not_le_of_gt hmu (t.le_max' u (Finset.mem_filter.mpr ⟨hu,hux⟩))⟩

private theorem runB_none (h : ¬∃ y, Side s x true y) :
    runB s C x = 0 := by
  apply runPart_empty
  intro z hz hxz
  let t := s.filter (x < ·)
  have ht : t.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz,hxz⟩⟩
  have hm := Finset.mem_filter.mp (show t.min' ht ∈ t from t.min'_mem ht)
  apply h
  refine ⟨t.min' ht, hm.1, ?_⟩
  simp only [↓reduceIte]
  exact ⟨hm.2, fun u hu hxu hum =>
    not_le_of_gt hum (t.min'_le u (Finset.mem_filter.mpr ⟨hu,hxu⟩))⟩

/-- The signed change at the current height, with unit earnings for coverage,
zero change for support, and the negative run cost at a quiet position. -/
def runRate (q : ℝ) (s : Finset α) (C : α → Prop) (x : α) : ℝ :=
  if C x then 1 else if NearCover s C x then 0 else -runCost q (runA s C x) (runB s C x)

variable {q : ℝ}

theorem runRate_covered (h : C x) : runRate q s C x = 1 := by simp [runRate, h]

theorem runRate_supported (hn : ¬ C x) (h : NearCover s C x) :
    runRate q s C x = 0 := by simp [runRate, hn, h]

theorem runRate_quiet (h : ¬ NearCover s C x) :
    runRate q s C x = -runCost q (runA s C x) (runB s C x) := by
  have hn : ¬ C x := fun hc => h (.inl hc)
  simp [runRate, hn, h]

theorem runRate_safe (h : NearCover s C x) : 0 ≤ runRate q s C x := by
  by_cases hc : C x
  · rw [runRate_covered hc]
    exact zero_le_one
  · rw [runRate_supported hc h]

private theorem runRate_next_covered (hx : x ∈ s) (hc : C x) (b : Bool) :
    0 ≤ nv s x b (runRate q s C) := by
  by_cases h : ∃ y, Side s x b y
  · obtain ⟨y, hy⟩ := h
    rw [nv_eq hy]
    apply runRate_safe
    refine .inr ⟨x, hx, hc, ?_⟩
    cases b
    · exact .inl hy.2
    · exact .inr hy.2
  · rw [nv_none h]

/-- A quiet neighbor of a nonquiet column is at an end of a run. -/
private theorem runRate_next_bound (hq : 0 < q) (h1 : q < 1)
    (hx : x ∈ s) (hn : NearCover s C x) (b : Bool) :
    -q < nv s x b (runRate q s C) := by
  by_cases h : ∃ y, Side s x b y
  · obtain ⟨y, hy⟩ := h
    rw [nv_eq hy]
    by_cases hn' : NearCover s C y
    · exact lt_of_lt_of_le (neg_neg_of_pos hq) (runRate_safe hn')
    rw [runRate_quiet hn']
    apply neg_lt_neg
    cases b
    · have hxy : Nearest s y x := hy.2
      rw [runB_step hx hxy, if_neg (not_not.mpr hn)]
      exact (runCost_right_lt hq h1 _)
    · have hxy : Nearest s x y := hy.2
      rw [runA_step hx hxy, if_neg (not_not.mpr hn)]
      exact (runCost_left_lt hq h1 _)
  · rw [nv_none h]
    exact neg_neg_of_pos hq

/-- The left neighbor of a quiet column has the shifted run indices.
At the left boundary of the run its signed contribution is zero. -/
theorem runRate_left (hx : x ∈ s) (hn : ¬ NearCover s C x) :
    nv s x false (runRate q s C) = runLeft q (runA s C x) (runB s C x) := by
  by_cases h : ∃ y, Side s x false y
  · obtain ⟨y, hy⟩ := h
    have hxy : Nearest s y x := hy.2
    have hcy : ¬ C y := fun hc => hn (.inr ⟨y, hy.1, hc, .inr hxy⟩)
    rw [nv_eq hy, runA_step hy.1 hxy]
    by_cases hny : NearCover s C y
    · rw [runRate_supported hcy hny]
      simp [runLeft, hny]
    · rw [runRate_quiet hny, runB_step hx hxy]
      simp [runLeft, hn, hny]
  · rw [nv_none h, runA_none h]
    simp [runLeft]

/-- The right neighbor of a quiet column has the other shifted indices. -/
theorem runRate_right (hx : x ∈ s) (hn : ¬ NearCover s C x) :
    nv s x true (runRate q s C) = runRight q (runA s C x) (runB s C x) := by
  by_cases h : ∃ y, Side s x true y
  · obtain ⟨y, hy⟩ := h
    have hxy : Nearest s x y := hy.2
    have hcy : ¬ C y := fun hc => hn (.inr ⟨y, hy.1, hc, .inl hxy⟩)
    rw [nv_eq hy, runB_step hy.1 hxy]
    by_cases hny : NearCover s C y
    · rw [runRate_supported hcy hny]
      simp [runRight, hny]
    · rw [runRate_quiet hny, runA_step hx hxy]
      simp [runRight, hn, hny]
  · rw [nv_none h, runB_none h]
    simp [runRight]

/-- Lemma 5.3. The inequality holds on every finite ordered row, including
rows where no column is covered. -/
theorem run_cert (hq : 0 < q) (h1 : q < 1) (s : Finset α) (C : α → Prop) :
    Cert s C (runRate q s C) (1 + 1 / q) (1 - q) (q + 1 / q) 1 := by
  constructor
  · exact fun _ _ h => runRate_safe h
  · intro x _ hn
    rw [runRate_quiet hn]
    exact neg_nonpos.mpr (runCost_nonneg hq h1 _ _)
  · intro x hx
    rw [one_mul]
    by_cases hc : C x
    · rw [if_pos hc, mul_one, runRate_covered hc]
      exact run_covered (runRate_next_covered hx hc false) (runRate_next_covered hx hc true)
    rw [if_neg hc, mul_zero, zero_sub]
    by_cases hn : NearCover s C x
    · rw [runRate_supported hc hn]
      apply le_of_lt
      apply run_supported_lt
      have hb := runRate_next_bound hq h1 hx hn
      rcases hn with h | ⟨y, hy, hcy, hxy | hyx⟩
      · exact (hc h).elim
      · have hs : Side s x true y := ⟨hy, hxy⟩
        exact .inr ⟨(nv_eq hs _).trans (runRate_covered hcy), hb false⟩
      · have hs : Side s x false y := ⟨hy, hyx⟩
        exact .inl ⟨(nv_eq hs _).trans (runRate_covered hcy), hb true⟩
    · rw [runRate_quiet hn, runRate_left hx hn, runRate_right hx hn]
      exact run_quiet hq h1 _ _

end FirstFit
