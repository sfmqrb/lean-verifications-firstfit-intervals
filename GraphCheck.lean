import Main
import Closure
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Independent graph formulation of Theorem 1.1

The input is a Mathlib simple graph. Its clique number is Mathlib's cliqueNum.
The order, assignment, adjacency relation, and least-free-color condition do
not refer to a choice of endpoints. A real interval representation is required
only to exist. The proof from the least-free condition to the bound passes
through the Grundy property independently of the recursive implementation.
-/

namespace FirstFit.GraphCheck
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

/-- A witness may use nonempty open, half-open, closed or unbounded intervals. -/
def IsIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ I : V → Set ℝ, (∀ v, (I v).Nonempty) ∧ (∀ v, (I v).OrdConnected) ∧
    ∀ v w, v ≠ w → (G.Adj v w ↔ (I v ∩ I w).Nonempty)

/-- The least positive integer absent at earlier adjacent vertices. -/
def Follows (G : SimpleGraph V) (rank c : V → ℕ) : Prop :=
  ∀ v, IsLeast {k : ℕ | 0 < k ∧ ∀ w, G.Adj v w → rank w < rank v → c w ≠ k} (c v)

/-- No numerical upper bound or prescribed number of colors is assumed. -/
def Grundy (G : SimpleGraph V) (c : V → ℕ) : Prop :=
  (∀ v, 0 < c v) ∧ (∀ v w, G.Adj v w → c v ≠ c w) ∧
  (∀ v k, 0 < k → k < c v → ∃ w, G.Adj v w ∧ c w = k)

theorem follows_grundy {rank c : V → ℕ} (hr : Function.Injective rank)
    (hc : Follows G rank c) : Grundy G c := by
  refine ⟨fun v => (hc v).1.1, ?_, ?_⟩
  · intro v w he
    rcases lt_or_gt_of_ne (hr.ne he.ne) with hv | hw
    · exact (hc w).1.2 v he.symm hv
    · exact ((hc v).1.2 w he hw).symm
  · intro v k hk hv
    by_contra h
    exact (not_le_of_gt hv) ((hc v).2 ⟨hk, fun w hw _ he => h ⟨w,hw,he⟩⟩)

/-- Distinct vertices intersect exactly on the edges of G. -/
def Represents (R : Representation V ℝ) (G : SimpleGraph V) : Prop :=
  ∀ v w, v ≠ w → (G.Adj v w ↔ R.meets v w)

variable [Fintype V]

theorem representation (hG : IsIntervalGraph G) : ∃ R, Represents R G := by
  obtain ⟨I, hn, ho, he⟩ := hG
  obtain ⟨R, _, hm⟩ := closed_subintervals I hn ho
  exact ⟨R, fun v w h => (he v w h).trans (hm v w).symm⟩

/-- Compare the two definitions in both directions, including singleton cliques. -/
theorem omega_eq {R : Representation V ℝ} (h : Represents R G) :
    R.omega = G.cliqueNum := by
  unfold Representation.omega
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    have hc : G.IsClique (s : Set V) := by
      intro x hx y hy hne
      exact (h x y hne).mpr ((Finset.mem_filter.mp hs).2 x hx y hy hne)
    exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hc)
  · obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
    rw [← hs.card_eq]
    apply Finset.le_sup (f := Finset.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro x hx y hy hne
    exact (h x y hne).mp (hs.isClique hx hy hne)

/-- A check that the recursive program realizes precisely the graph specification.
Uniqueness uses induction on ranks and does not require consecutive ranks. -/
theorem follows_iff {R : Representation V ℝ} (h : Represents R G) (rank c : V → ℕ) :
    Follows G rank c ↔ c = R.firstFit rank := by
  have hm (v w : V) (hw : rank w < rank v) : G.Adj v w ↔ R.meets v w :=
    h _ _ (fun e => hw.ne (congrArg rank e.symm))
  constructor
  · intro hc
    suffices g : ∀ n, ∀ v, rank v = n → c v = R.firstFit rank v from
      funext fun v => g _ v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      apply IsLeast.unique _ (R.firstFit_isLeast rank v)
      constructor
      · refine ⟨(hc v).1.1, ?_⟩
        intro w hw he
        rw [← ih (rank w) (hw.trans_eq hv) w rfl]
        exact (hc v).1.2 w ((hm v w hw).mpr he) hw
      · intro k hk
        apply (hc v).2
        refine ⟨hk.1, ?_⟩
        intro w he hw
        rw [ih (rank w) (hw.trans_eq hv) w rfl]
        exact hk.2 w hw ((hm v w hw).mp he)
  · rintro rfl v
    have hl := R.firstFit_isLeast rank v
    exact ⟨⟨hl.1.1, fun w he hw => hl.1.2 w hw ((hm v w hw).mp he)⟩,
      fun k hk => hl.2 ⟨hk.1, fun w hw he => hk.2 w ((hm v w hw).mpr he) hw⟩⟩

theorem exists_unique (hG : IsIntervalGraph G) (rank : V → ℕ) :
    ∃! c, Follows G rank c := by
  obtain ⟨R,h⟩ := representation hG
  exact ⟨R.firstFit rank, (follows_iff h rank _).mpr rfl,
    fun c hc => (follows_iff h rank c).mp hc⟩

variable [Nonempty V]

/-- Theorem 1.1 with Mathlib's clique number and only graph-side hypotheses. -/
theorem grundy_bound (hG : IsIntervalGraph G) (c : V → ℕ) (hc : Grundy G c) :
    ((Finset.univ.image c).card : ℝ) ≤
      1 + (3 + 2 * Real.sqrt 2) * ((G.cliqueNum : ℝ) - 1) := by
  obtain ⟨R,h⟩ := representation hG
  let W : Wall V ℝ :=
    { left := R.left, right := R.right, nonempty := R.nonempty
      col := c, m := Finset.univ.sup c
      bounds := fun v => ⟨hc.1 v, Finset.le_sup (Finset.mem_univ v)⟩
      top := by
        obtain ⟨v, _, hv⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty c
        exact ⟨v, hv.symm⟩
      proper := fun v w hne he => hc.2.1 _ _ ((h v w hne).mpr he)
      lower := by
        intro v k hp hk
        obtain ⟨w,hw,he⟩ := hc.2.2 v k hp hk
        exact ⟨w,he,(h v w hw.ne).mp hw⟩ }
  have he : W.omega = R.omega := by
    unfold Wall.omega Representation.omega
    congr 1
    ext s
    simp only [Finset.mem_filter]
    rfl
  change ((Finset.univ.image W.col).card : ℝ) ≤ _
  rw [W.number_of_colors, ← omega_eq h, ← he]
  exact FirstFit.grundy_bound W

/-- Every least-free assignment in every arrival order is covered. -/
theorem firstFit_bound (hG : IsIntervalGraph G) (rank c : V → ℕ)
    (hr : Function.Injective rank) (hc : Follows G rank c) :
    ((Finset.univ.image c).card : ℝ) ≤
      1 + (3 + 2 * Real.sqrt 2) * ((G.cliqueNum : ℝ) - 1) :=
  grundy_bound hG c (follows_grundy hr hc)

/-- Any explicit permutation of the vertices has a unique valid coloring,
and that coloring obeys the claimed inequality. -/
theorem permutation_bound (hG : IsIntervalGraph G) {n : ℕ} (order : Fin n ≃ V) :
    (∃! c, Follows G (Fin.val ∘ order.symm) c) ∧
    (∀ c, Follows G (Fin.val ∘ order.symm) c →
      ((Finset.univ.image c).card : ℝ) ≤
        1 + (3 + 2 * Real.sqrt 2) * ((G.cliqueNum : ℝ) - 1)) :=
  ⟨exists_unique hG _, fun c => firstFit_bound hG _ c
    (Fin.val_injective.comp order.symm.injective)⟩

/-- Define the worst-order count directly from the abstract graph. -/
noncomputable def chiFF (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ rank c : V → ℕ, Function.Injective rank ∧ Follows G rank c ∧
    (Finset.univ.image c).card = n}

omit [Nonempty V] in
theorem chiFF_eq {R : Representation V ℝ} (h : Represents R G) : chiFF G = R.chiFF := by
  unfold chiFF Representation.chiFF
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨rank, c, hr, hc, rfl⟩
    rw [(follows_iff h rank c).mp hc]
    exact ⟨rank, hr, rfl⟩
  · rintro ⟨rank, hr, rfl⟩
    exact ⟨rank, _, hr, (follows_iff h rank _).mpr rfl, rfl⟩

/-- The ratio set defined over Mathlib graphs with interval representations. -/
def ratios : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
    IsIntervalGraph H ∧ r = (chiFF H : ℝ) / H.cliqueNum}

/-- The endpoint formulation includes every interval graph and no other graph. -/
theorem ratios_eq : ratios = FirstFit.ratios := by
  ext r
  constructor
  · rintro ⟨W, f, n, H, hi, rfl⟩
    obtain ⟨R, hr⟩ := representation hi
    exact ⟨W, f, n, R, by rw [chiFF_eq hr, omega_eq hr]⟩
  · rintro ⟨W, f, n, R, rfl⟩
    let H : SimpleGraph W :=
      ⟨fun x y => x ≠ y ∧ R.meets x y,
        fun _ _ he => ⟨he.1.symm, R.meets_symm he.2⟩, fun _ he => he.1 rfl⟩
    have hr : Represents R H :=
      fun _ _ hne => ⟨fun he => he.2, fun hm => ⟨hne,hm⟩⟩
    refine ⟨W, f, n, H, ?_, by rw [chiFF_eq hr, omega_eq hr]⟩
    refine ⟨fun v => Set.Icc (R.left v) (R.right v),
      fun v => Set.nonempty_Icc.mpr (R.nonempty v), fun _ => Set.ordConnected_Icc, ?_⟩
    intro v w hne
    exact hr v w hne

theorem performance_bound :
    sSup ratios ≤ 3 + 2 * Real.sqrt 2 ∧ 3 + 2 * Real.sqrt 2 < (5.83 : ℝ) := by
  rw [ratios_eq]
  exact FirstFit.performance_bound

end FirstFit.GraphCheck
