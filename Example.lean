import Process

/-!
# Figure 1

A check on the actual nine-column coverage matrix, with no assumption
that this particular matrix comes from a wall. The rational values below
are equalities of real numbers.
-/

namespace FirstFit.FigureOne
open scoped Classical
noncomputable section

def P : Finset ℕ := Finset.Icc 1 9

def C : ℕ → ℕ → Prop
  | 1, _ => True
  | 2, x | 3, x => x ≠ 6
  | 4, x => x = 2 ∨ x = 9
  | _, _ => False

def state := runProcess (1/2) P C

private theorem next {h : ℕ} (hp : 1 ≤ h) :
    state (h+1) = (state h).step (C (h+1)) (runRate (1/2) (state h).live (C (h+1))) :=
  process_next P C _ hp

private theorem before {D : ℕ → Prop} (h : ∀ x, D x ↔ x ≠ 6) (x : ℕ) :
    NearCover P D x ∧ runRate (1/2) P D x = (if x = 6 then 0 else 1) := by
  by_cases hx : x = 6
  · subst x
    have hs : NearCover P D 6 := by
      refine .inr ⟨5, by simp [P], (h 5).mpr (by decide), .inr ⟨by decide, ?_⟩⟩
      intro z _; omega
    exact ⟨hs, by rw [if_pos rfl, runRate_supported (by simp [h]) hs]⟩
  · exact ⟨.inl ((h x).mpr hx), by rw [if_neg hx, runRate_covered ((h x).mpr hx)]⟩

/-- The live set and all nine credits just before height four. -/
theorem at_three : (state 3).live = P ∧
    ∀ x ∈ P, (state 3).bank x = if x = 6 then 0 else 2 := by
  have start : state 1 = ⟨P, fun _ => 0⟩ := by
    have h : C 1 = fun _ => True := funext fun _ => rfl
    simp [state, runProcess, process_one, h]
  have stay (s : State ℕ) (hs : s.live = P) (D : ℕ → Prop) (hd : ∀ x, D x ↔ x ≠ 6) :
      (s.step D (runRate (1/2) s.live D)).live = P := by
    apply Finset.Subset.antisymm ((s.sub _ _).trans (by rw [hs]))
    intro x hx
    exact s.keep _ _ (hs.symm ▸ hx) (by rw [hs]; exact (before hd x).1)
  have h2 : (state 2).live = P := by
    rw [next (h:=1) (by decide)]
    exact stay _ (by rw [start]) _ (fun _ => Iff.rfl)
  constructor
  · rw [next (h:=2) (by decide)]
    exact stay _ h2 _ (fun _ => Iff.rfl)
  · intro x _
    rw [next (h:=2) (by decide)]
    simp only [State.step, h2]
    rw [next (h:=1) (by decide), start]
    have h := (before (D:=C 2) (fun _ => Iff.rfl) x).2
    have k := (before (D:=C 3) (fun _ => Iff.rfl) x).2
    norm_num [State.step, h, k]
    split <;> norm_num

/-- In the fourth row precisely columns 4 through 7 are quiet. -/
theorem quiet {x : ℕ} (hx : x ∈ P) :
    ¬ NearCover P (C 4) x ↔ 4 ≤ x ∧ x ≤ 7 := by
  simp only [P, Finset.mem_Icc] at hx
  constructor
  · intro h
    by_contra h'
    apply h
    by_cases he : x = 2 ∨ x = 9
    · exact .inl he
    by_cases hl : x < 4
    · refine .inr ⟨2, by simp [P], Or.inl rfl, ?_⟩
      rcases lt_or_gt_of_ne (show x ≠ 2 by omega) with lt | gt
      · exact .inl ⟨lt, by intro u _; omega⟩
      · exact .inr ⟨gt, by intro u _; omega⟩
    · exact .inr ⟨9, by simp [P], Or.inr rfl, .inl ⟨by omega, by intro u _; omega⟩⟩
  · rintro h (hc | ⟨y, _, hc, hxy | hyx⟩)
    · change x = 2 ∨ x = 9 at hc
      omega
    · change y = 2 ∨ y = 9 at hc
      have := hxy.1
      exact hxy.2 8 (by simp [P]) (by omega) (by omega)
    · change y = 2 ∨ y = 9 at hc
      have := hyx.1
      exact hyx.2 3 (by simp [P]) (by omega) (by omega)

/-- The run is 4 through 7. Its indices are exactly the distances to the ends. -/
theorem positions {x : ℕ} (ha : 4 ≤ x) (hb : x ≤ 7) :
    runA P (C 4) x = x - 4 ∧ runB P (C 4) x = 7 - x := by
  have hl : runPart P (· < ·) (fun z => ¬NearCover P (C 4) z) x = Finset.Ico 4 x := by
    ext y
    simp only [runPart, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hy, hyx, h⟩
      exact ⟨((quiet hy).mp (h y hy hyx (lt_irrefl _))).1, hyx⟩
    · rintro ⟨hy, hyx⟩
      exact ⟨by simp only [P, Finset.mem_Icc]; omega, hyx,
        fun z hz hzx hzy => (quiet hz).mpr (by omega)⟩
  have hr : runPart P (· > ·) (fun z => ¬NearCover P (C 4) z) x = Finset.Ioc x 7 := by
    ext y
    simp only [runPart, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hy, hyx, h⟩
      exact ⟨hyx, ((quiet hy).mp (h y hy hyx (lt_irrefl _))).2⟩
    · rintro ⟨hyx, hy⟩
      exact ⟨by simp only [P, Finset.mem_Icc]; omega, hyx,
        fun z hz hzx hzy => (quiet hz).mpr (by omega)⟩
  simp only [runA, runB, hl, hr, Nat.card_Ico, Nat.card_Ioc, and_self]

private theorem rate {x : ℕ} (ha : 4 ≤ x) (hb : x ≤ 7) :
    runRate (1/2) P (C 4) x = -runCost (1/2) (x - 4) (7 - x) := by
  have hx : x ∈ P := by simp only [P, Finset.mem_Icc]; omega
  rw [runRate_quiet ((quiet hx).mpr ⟨ha,hb⟩), (positions ha hb).1, (positions ha hb).2]

/-- All four payments as exact fractions. -/
theorem payments :
    let pay := fun x => -runRate (1/2) P (C 4) x
    pay 4 = 15/32 ∧ pay 5 = 21/32 ∧ pay 6 = 21/32 ∧ pay 7 = 15/32 := by
  dsimp only
  rw [rate (x:=4) (by decide) (by decide), rate (x:=5) (by decide) (by decide),
      rate (x:=6) (by decide) (by decide), rate (x:=7) (by decide) (by decide)]
  norm_num [runCost]

/-- Column 6 is the only deletion. -/
theorem at_four : (state 4).live = P.erase 6 := by
  rw [next (h:=3) (by decide)]
  ext x
  simp only [State.step, at_three.1, Finset.mem_filter, Finset.mem_erase]
  by_cases hx : x ∈ P
  · rw [at_three.2 x hx]
    by_cases he : x = 6
    · subst x
      have hq := (quiet hx).mpr (by decide)
      have hr := payments.2.2.1
      dsimp only at hr
      have hn : ¬ (0 : ℝ) ≤ 0 + runRate (1/2) P (C 4) 6 := by linarith
      constructor
      · exact fun h => (h.2.elim hq hn).elim
      · exact fun h => (h.1 rfl).elim
    · rw [if_neg he]
      by_cases hq : NearCover P (C 4) x
      · simp [hx, he, hq]
      have hcost := runCost_lt (q := 1/2) (by norm_num) (by norm_num)
        (runA P (C 4) x) (runB P (C 4) x)
      have hpay : 0 ≤ 2 + runRate (1/2) P (C 4) x := by
        rw [runRate_quiet hq]
        linarith
      exact ⟨fun _ => ⟨he, hx⟩, fun _ => ⟨hx, .inr hpay⟩⟩
  · simp [hx]

/-- The predecessor of 7 changes from 6 to 5. -/
theorem predecessor :
    Side (state 3).live 7 false 6 ∧ Side (state 4).live 7 false 5 := by
  rw [at_three.1, at_four]
  simp only [Side, P, Finset.mem_erase, Finset.mem_Icc, Bool.false_eq_true,
    ↓reduceIte, Nearest]
  constructor
  · exact ⟨by decide, by decide, by intro z _; omega⟩
  · exact ⟨by decide, by decide, by intro z hz; omega⟩

end
end FirstFit.FigureOne
