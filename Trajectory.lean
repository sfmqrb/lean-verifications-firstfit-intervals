import Process
import Greedy

/-!
# Direct check on the specified trajectory

Fix the rule before constructing any state. Choose an actual final
maximizer and work backwards to height one. No selection of a new rule
or rates, and no result about the final bound, is used in this proof.
-/

namespace FirstFit
open scoped Classical
noncomputable section

variable {V α : Type} [Fintype V] [LinearOrder α]

/-- Relabel the live columns arbitrarily, preserving their order and the
covered subset. Gaps, numerical labels, and coverage off the live set
cannot affect the rate of any live column. -/
theorem runRate_relabel {β : Type} [LinearOrder β] {s : Finset α} {t : Finset β}
    {C : α → Prop} {D : β → Prop} (f : α → β)
    (hmap : ∀ x ∈ s, f x ∈ t) (onto : ∀ y ∈ t, ∃ x ∈ s, f x = y)
    (ord : ∀ x ∈ s, ∀ y ∈ s, f x < f y ↔ x < y)
    (mark : ∀ x ∈ s, C x ↔ D (f x)) (q : ℝ) {x : α} (hx : x ∈ s) :
    runRate q s C x = runRate q t D (f x) := by
  have near (a : α) (ha : a ∈ s) (b : α) (hb : b ∈ s) :
      Nearest s a b ↔ Nearest t (f a) (f b) := by
    constructor
    · rintro ⟨lt, gap⟩
      refine ⟨(ord a ha b hb).mpr lt, ?_⟩
      intro u hu l r
      obtain ⟨v,hv,rfl⟩ := onto u hu
      exact gap v hv ((ord a ha v hv).mp l) ((ord v hv b hb).mp r)
    · rintro ⟨lt, gap⟩
      exact ⟨(ord a ha b hb).mp lt, fun v hv l r =>
        gap _ (hmap v hv) ((ord a ha v hv).mpr l) ((ord v hv b hb).mpr r)⟩
  have prot (a : α) (ha : a ∈ s) : NearCover s C a ↔ NearCover t D (f a) := by
    refine or_congr (mark a ha) ⟨?_,?_⟩
    · rintro ⟨b,hb,hc,hn⟩
      exact ⟨_, hmap b hb, (mark b hb).mp hc,
        hn.imp (near a ha b hb).mp (near b hb a ha).mp⟩
    · rintro ⟨u,hu,hc,hn⟩
      obtain ⟨b,hb,rfl⟩ := onto u hu
      exact ⟨b,hb,(mark b hb).mpr hc, hn.imp (near a ha b hb).mpr (near b hb a ha).mpr⟩
  have lengths (r : α → α → Prop) (p : β → β → Prop)
      (hr : ∀ a ∈ s, ∀ b ∈ s, p (f a) (f b) ↔ r a b) :
      (runPart s r (fun z => ¬NearCover s C z) x).card =
      (runPart t p (fun z => ¬NearCover t D z) (f x)).card := by
    have mem (a : α) (ha : a ∈ s) :
        a ∈ runPart s r (fun z => ¬NearCover s C z) x ↔
        f a ∈ runPart t p (fun z => ¬NearCover t D z) (f x) := by
      simp only [runPart, Finset.mem_filter, ha, hmap a ha, true_and, hr a ha x hx]
      refine and_congr_right fun _ => ⟨?_,?_⟩
      · intro h u hu l g
        obtain ⟨b,hb,rfl⟩ := onto u hu
        exact (not_congr (prot b hb)).mp
          (h b hb ((hr b hb x hx).mp l) ((not_congr (hr b hb a ha)).mp g))
      · intro h b hb l g
        exact (not_congr (prot b hb)).mpr
          (h _ (hmap b hb) ((hr b hb x hx).mpr l) ((not_congr (hr b hb a ha)).mpr g))
    apply Finset.card_bij (fun a _ => f a)
    · exact fun a ha => (mem a (Finset.mem_filter.mp ha).1).mp ha
    · intro a ha b hb eq
      have ha' := (Finset.mem_filter.mp ha).1
      have hb' := (Finset.mem_filter.mp hb).1
      exact le_antisymm (le_of_not_gt fun lt => ((ord b hb' a ha').mpr lt).ne eq.symm)
        (le_of_not_gt fun lt => ((ord a ha' b hb').mpr lt).ne eq)
    · intro u hu
      obtain ⟨a,ha,rfl⟩ := onto u (Finset.mem_filter.mp hu).1
      exact ⟨a, (mem a ha).mpr hu, rfl⟩
  have left : runA s C x = runA t D (f x) := lengths (· < ·) (· < ·) ord
  have right : runB s C x = runB t D (f x) :=
    lengths (· > ·) (· > ·) (fun a ha b hb => ord b hb a ha)
  simp only [runRate, mark x hx, prot x hx, left, right]

/-- The proof of Theorem 5.1 with the final witness exhibited. We only
require certification when the live row contains a covered position. -/
theorem Wall.trajectory_witness (G : Wall V α)
    (r : Finset α → (α → Prop) → α → ℝ) {L θ ν μ : ℝ}
    (cert : ∀ s C, (∃ x ∈ s, C x) → Cert s C (r s C) L θ ν μ)
    (hm : 0 ≤ μ) (hn : 2 * μ ≤ ν) :
    let s := process (Finset.univ.image G.left) G.covered r
    ∃ x ∈ (s G.m).live,
      (∀ y ∈ (s G.m).live, (s G.m).bank y ≤ (s G.m).bank x) ∧
      G.covered 1 x ∧ G.load x G.m ≤ (G.omega : ℝ) ∧
      0 ≤ (s G.m).potential ν μ x ∧
      (s G.m).potential ν μ x ≤ L * (G.load x G.m - 1) - θ * (G.m - (1:ℝ)) := by
  intro s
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
  obtain ⟨x,hx,mx⟩ := Finset.exists_max_image (S G.m) (s G.m).bank
    (G.tall_nonempty S hi hr)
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
  refine ⟨x, hx, mx, start, load,
    State.max_nonneg _ (ok _ G.m_pos le_rfl) hm hn x hx mx, ?_⟩
  have initial : F 1 = -L + θ := by
    have nb (b : Bool) : nv (s 1).live x b (s 1).bank = 0 := by
      simp only [s, process_one]
      unfold nv
      split <;> rfl
    simp [F, State.potential, nb, Wall.load, start, Finset.filter_singleton,
      show (s 1).bank x = 0 by simp [s, process_one]]
  have bound := back.2.trans_eq initial
  unfold F at bound
  linarith only [bound]

/-- Theorem 5.1. Fix the certified rule, follow its final maximizer back
to the first height, and bound its number of covered heights by ω. -/
theorem Wall.trajectory_bound (G : Wall V α)
    (r : Finset α → (α → Prop) → α → ℝ) {L θ ν μ : ℝ}
    (cert : ∀ s C, (∃ x ∈ s, C x) → Cert s C (r s C) L θ ν μ)
    (hL : 0 ≤ L) (ht : 0 < θ) (hm : 0 ≤ μ) (hn : 2 * μ ≤ ν) :
    (G.m : ℝ) ≤ 1 + (L / θ) * ((G.omega : ℝ) - 1) := by
  obtain ⟨x, _, _, _, load, pos, bound⟩ := G.trajectory_witness r cert hm hn
  have h := mul_le_mul_of_nonneg_left load hL
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith only [pos, bound, h]

/-- In particular, the run rule itself supplies a final maximizer satisfying
the charged-height inequality, including walls with just one color. -/
theorem Wall.runProcess_witness (G : Wall V α) {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    let last := runProcess q (Finset.univ.image G.left) G.covered G.m
    ∃ x ∈ last.live, (∀ y ∈ last.live, last.bank y ≤ last.bank x) ∧
      G.covered 1 x ∧ G.load x G.m ≤ (G.omega : ℝ) ∧
      0 ≤ last.potential (q+1/q) 1 x ∧
      last.potential (q+1/q) 1 x ≤
        (1+1/q) * (G.load x G.m - 1) - (1-q) * (G.m - (1:ℝ)) :=
  G.trajectory_witness (runRate q) (fun s C _ => run_cert hq h1 s C)
    zero_le_one (by simpa using run_nu_ge_two hq)

/-- Theorem 1.1 obtained directly from the chosen run trajectory. -/
theorem Wall.runProcess_bound (G : Wall V α) :
    (G.m : ℝ) ≤ 1 + (3 + 2 * Real.sqrt 2) * ((G.omega : ℝ) - 1) := by
  obtain ⟨x, _, _, _, load, pos, bound⟩ := G.runProcess_witness qStar_pos qStar_lt_one
  have cost : 0 ≤ 1 + 1/qStar := add_nonneg zero_le_one (one_div_pos.mpr qStar_pos).le
  have h := mul_le_mul_of_nonneg_left load cost
  rw [← runK_star, runK, div_mul_eq_mul_div, ← sub_le_iff_le_add',
    le_div_iff₀ (sub_pos.mpr qStar_lt_one)]
  linarith only [pos, bound, h]

/-- The image of the recursive First-Fit coloring is bounded in every order. -/
theorem firstFit_runProcess_bound [Nonempty V] (G : Representation V α)
    (rank : V → ℕ) (hr : Function.Injective rank) :
    ((Finset.univ.image (G.firstFit rank)).card : ℝ) ≤
      1 + (3 + 2 * Real.sqrt 2) * ((G.omega : ℝ) - 1) := by
  rw [G.firstFit_color_count rank hr]
  simpa only [Representation.greedyWall_m, Representation.greedyWall_omega]
    using (G.greedyWall rank hr).runProcess_bound

end
end FirstFit
