import Main
import Example -- Reuse the generated equation for State.step during combined replay.
/-!
# Additional checks for Sections 4 and 5

The final theorem
treats every maximizer on the specified trajectory, including ties.
-/

open scoped Classical
namespace FirstFit.Spot
noncomputable section
variable {α V : Type} [LinearOrder α] [Fintype V]
variable (s : State α) (C : α → Prop) (r : α → ℝ) (x : α)

/-- The filter implements the simultaneous update, including equality at the payment threshold. -/
theorem live_iff :
    x ∈ (s.step C r).live ↔ x ∈ s.live ∧
      (NearCover s.live C x ∨ (¬ NearCover s.live C x ∧ - r x ≤ s.bank x)) := by
  simp only [State.step, Finset.mem_filter]
  by_cases hn : NearCover s.live C x
  · simp [hn]
  simp only [hn, not_false_eq_true, true_and, false_or]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- No predecessor can appear after a deletion. -/
theorem missing_left (hs : ¬∃ y, Side s.live x false y) :
    ¬∃ y, Side (s.step C r).live x false y := by
  rintro ⟨y, hy, hyx⟩
  have hlt : y < x := (show Nearest (s.step C r).live y x from hyx).1
  let T := s.live.filter (· < x)
  have hn : T.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨s.sub C r hy, hlt⟩⟩
  have hm := Finset.mem_filter.mp (show T.max' hn ∈ T from T.max'_mem hn)
  exact hs ⟨_, hm.1, show Nearest s.live (T.max' hn) x from
       ⟨hm.2, fun z hz lt l => not_le_of_gt lt (T.le_max' z (Finset.mem_filter.mpr ⟨hz,l⟩))⟩⟩

/-- No successor can appear after a deletion. -/
theorem missing_right (hs : ¬∃ y, Side s.live x true y) :
    ¬∃ y, Side (s.step C r).live x true y := by
  rintro ⟨y, hy, hxy⟩
  have hlt : x < y := (show Nearest (s.step C r).live x y from hxy).1
  let T := s.live.filter (x < ·)
  have hn : T.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨s.sub C r hy, hlt⟩⟩
  have hm := Finset.mem_filter.mp (show T.min' hn ∈ T from T.min'_mem hn)
  exact hs ⟨_, hm.1, show Nearest s.live x (T.min' hn) from
       ⟨hm.2, fun z hz l lt => not_le_of_gt lt (T.min'_le z (Finset.mem_filter.mpr ⟨hz,l⟩))⟩⟩

/-- Lemma 5.4 on an arbitrary matrix. Only the inequality at the chosen live position is needed. -/
theorem one_height_arbitrary (P : Finset α) (M : ℕ → α → Prop)
    (R : Finset α → (α → Prop) → α → ℝ)
    (safe : ∀ s D x, x ∈ s → NearCover s D x → 0 ≤ R s D x)
    (L θ ν μ : ℝ) (hm : 0 ≤ μ) (h : ℕ) (hh : 1 ≤ h) (e : α)
    (he : e ∈ (process P M R (h+1)).live)
    (hk : let S := (process P M R h).live
          let v := R S (M (h+1))
          ν * v e - μ * (nv S e false v + nv S e true v) ≤
            L * (if M (h+1) e then 1 else 0) - θ) :
    (process P M R (h+1)).potential ν μ e - (process P M R h).potential ν μ e ≤
        L * (if M (h+1) e then 1 else 0) - θ := by
  rw [process_next _ _ _ hh] at he ⊢
  exact State.one_height_local _ _ _ (process_ok P M R safe _) (safe _ _) hm e he hk

/-- Lemma 5.2 applied to the original process for an arbitrary rule. -/
theorem actual_tall (G : Wall V α) (R : Finset α → (α → Prop) → α → ℝ)
    (h : ℕ) (hh : 1 ≤ h) (v : V) (hv : h ≤ G.col v) :
    ∃ x ∈ (process (Finset.univ.image G.left) G.covered R h).live, G.contains v x :=
  G.tall (fun i => (process (Finset.univ.image G.left) G.covered R i).live)
    (by simp only [process_one]) (fun _ hp _ _ hx hn => process_retains _ _ _ hp hx hn) h hh v hv

/-- The intermediate quotient in the proof of Theorem 1.1. -/
theorem star_mid : runK qStar = (2+Real.sqrt 2) / (2-Real.sqrt 2) := by
  have he := run_nu_star
  have eq : 1 + 1 / qStar = 2 + Real.sqrt 2 := by
    unfold qStar at *
    linarith
  unfold runK
  rw [eq]
  unfold qStar
  ring

/-- Every final maximizer survives at every earlier height and satisfies the
full chain in Theorem 5.1. The proof adapts the telescoping argument of
Trajectory.lean, allowing an arbitrary supplied maximizer. -/
theorem all_final_maximizers (G : Wall V α)
    (r : Finset α → (α → Prop) → α → ℝ) {L θ ν μ : ℝ}
    (cert : ∀ s C, (∃ x ∈ s, C x) → Cert s C (r s C) L θ ν μ)
    (hm : 0 ≤ μ) (hn : 2 * μ ≤ ν) :
    let s := process (Finset.univ.image G.left) G.covered r
    ∀ x ∈ (s G.m).live,
      (∀ y ∈ (s G.m).live, (s G.m).bank y ≤ (s G.m).bank x) →
      (∀ h, 1 ≤ h → h ≤ G.m → x ∈ (s h).live) ∧
      G.covered 1 x ∧ G.load x G.m ≤ (G.omega : ℝ) ∧
      (s 1).potential ν μ x = 0 ∧
      0 ≤ (ν - 2*μ) * (s G.m).bank x ∧
      (ν - 2*μ) * (s G.m).bank x ≤ (s G.m).potential ν μ x - (s 1).potential ν μ x ∧
      (s G.m).potential ν μ x - (s 1).potential ν μ x ≤
        L * (G.load x G.m - 1) - θ * (G.m - (1:ℝ)) := by
  intro s x hx mx
  let S (h : ℕ) := (s h).live
  have hi : S 1 = (Finset.univ.image G.left).filter (G.covered 1) := by
    simp only [S, s, process_one]
  have hr : ∀ h, 1 ≤ h → h < G.m → ∀ x ∈ S h,
      NearCover (S h) (G.covered (h+1)) x → x ∈ S (h+1) :=
    fun h hh _ _ hx hn => process_retains _ _ _ hh hx hn
  have hc (h : ℕ) (hh : 1 ≤ h) (hu : h < G.m) :
      Cert (S h) (G.covered (h+1)) (r (S h) (G.covered (h+1))) L θ ν μ :=
    cert _ _ (G.covered_exists S hi hr h hh hu)
  have next (h : ℕ) (hh : 1 ≤ h) :
      s (h+1) = (s h).step (G.covered (h+1)) (r (S h) (G.covered (h+1))) :=
    process_next _ _ _ hh
  have ok (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ G.m) : (s h).ok := by
    induction h, hh using Nat.le_induction with
    | base =>
      simp only [s, process_one]
      exact fun _ _ => le_rfl
    | succ h hp ih =>
      rw [next h hp]
      exact State.step_ok _ _ _ (ih (Nat.le_of_succ_le hu)) (hc h hp hu)
  have mem (h : ℕ) (hp : 1 ≤ h) (hu : h ≤ G.m) : x ∈ S h := by
    refine Nat.decreasingInduction' (P := fun j => x ∈ S j) ?_ hu hx
    exact fun _ _ hj y => process_sub _ _ _ (hp.trans hj) y
  let F (h : ℕ) := (s h).potential ν μ x - L * G.load x h + θ * (h:ℝ)
  have back : x ∈ S 1 ∧ F G.m ≤ F 1 := by
    refine Nat.decreasingInduction' (P := fun h => x ∈ S h ∧ F G.m ≤ F h)
      ?_ G.m_pos ⟨hx, le_rfl⟩
    intro h hu hp ih
    have old : x ∈ S h := process_sub _ _ _ hp ih.1
    refine ⟨old, ih.2.trans ?_⟩
    have step := State.one_height (s h) _ _ (ok h hp hu.le) (hc h hp hu) hm x
      (show x ∈ ((s h).step _ _).live from (next h hp) ▸ ih.1)
    unfold F
    rw [next h hp, G.load_next, Nat.cast_succ]
    linarith only [step]
  have start : G.covered 1 x := (Finset.mem_filter.mp (hi ▸ back.1)).2
  have load : G.load x G.m ≤ (G.omega : ℝ) := by
    unfold Wall.load
    rw [Finset.sum_boole]
    exact_mod_cast G.load_le x
  obtain ⟨pos,lo⟩ := State.final_potential _ (ok _ G.m_pos le_rfl) hm hn x hx mx
  have init : (s 1).potential ν μ x = 0 := by
    have nb (b : Bool) : nv (s 1).live x b (s 1).bank = 0 := by
      simp only [s, process_one]
      unfold nv
      split <;> rfl
    simp [State.potential, nb, show (s 1).bank x = 0 by simp [s, process_one]]
  refine ⟨mem, start, load, init, pos, by simpa only [init, sub_zero] using lo, ?_⟩
  have initial : F 1 = -L + θ := by
    simp [F, init, Wall.load, start, Finset.filter_singleton]
  have bound := back.2.trans_eq initial
  unfold F at bound
  linarith only [bound, init]

#print axioms all_final_maximizers
#print axioms live_iff
#print axioms missing_left
#print axioms missing_right
#print axioms one_height_arbitrary
#print axioms actual_tall
#print axioms star_mid
#print axioms FirstFit.Wall.trajectory_witness
#print axioms FirstFit.Wall.trajectory_bound
#print axioms FirstFit.firstFit_bound
#print axioms FirstFit.performance_bound
#check @FirstFit.Wall.trajectory_bound
#check @FirstFit.State.one_height_local
#check @FirstFit.Wall.tall
#check @FirstFit.Wall.runProcess_witness
#check @FirstFit.Wall.load_le
#check @FirstFit.grundy_bound
end
end FirstFit.Spot
