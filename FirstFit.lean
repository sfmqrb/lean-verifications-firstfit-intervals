import Main
import Bridge
import Asymmetric
import Direct
import Realization
import Closure
import Offline
import Example
import HalfCredits
import DistanceWeights
import GraphCheck
import Trajectory
import Uniform
import SignTests
import WeightCheck
import GraphAttacks

/-!
# First-Fit on interval graphs

The main result already follows in Main, independently of the obstruction.
The primary Section 6 proofs are in Direct.lean. The alternative
recurrence argument is imported separately only by Audit.lean.
-/
namespace FirstFit
open scoped Classical
variable {α V : Type} [LinearOrder α] [Fintype V] {L θ ν μ : ℝ}

/-- The same certificate hypothesis gives both the coloring bound and
the lower bound on its coefficient. No assumption ν ≥ 2μ is needed. -/
theorem certificate_theorem (G : Wall V α) (h : PerHeightCertificate L θ ν μ) :
    (G.m : ℝ) ≤ 1 + (L/θ) * ((G.omega : ℝ) - 1) ∧ 3 + 2 * Real.sqrt 2 ≤ L/θ :=
  ⟨h.wall_bound G, (perHeightCertificate_barrier h).2.2.2.1⟩

theorem PerHeightCertificate.asymmetric (h : PerHeightCertificate L θ ν μ) :
    AsymmetricCertificate L θ ν μ μ := by
  refine ⟨h.theta_pos, h.lambda_nonneg, h.nu_nonneg, h.mu_nonneg, h.mu_nonneg, ?_⟩
  intro a b C hs hn
  obtain ⟨r, hr, hp, hq, hb⟩ := h.row a b C hs hn
  exact ⟨r, hr, hp, hq, fun i ia ib => by simpa only [mul_add] using hb i ia ib⟩

theorem asymmetric_attained :
    AsymmetricCertificate (1+1/qStar) (1-qStar) (2*Real.sqrt 2) 1 1 ∧
      (1+1/qStar)/(1-qStar) = 3 + 2 * Real.sqrt 2 :=
  ⟨perHeightCertificate_minimum.2.1.asymmetric, perHeightCertificate_minimum.2.2⟩

/-- After a full second row all columns are still present and all are
quiet at the third height, which is above the last color. -/
theorem realize_quiet (s : Finset α) (hs : s.Nonempty)
    (r : Finset α → (α → Prop) → α → ℝ) :
    ∃ G : Wall (↥s ⊕ ↥s) α, G.m = 2 ∧
      (process (Finset.univ.image G.left) G.covered r 2).live = s ∧
      ∀ x ∈ s, ¬ NearCover s (G.covered 3) x := by
  obtain ⟨G, hm, _, hi, hc, _⟩ := realize_row (Finset.Subset.refl s) hs
  refine ⟨G, hm, ?_, ?_⟩
  · change (process _ _ _ (1+1)).live = s
    rw [process_next _ _ _ (le_refl 1), process_one]
    simp only [State.step, hi, hc]
    exact Finset.filter_true_of_mem fun x hx => Or.inl (Or.inl hx)
  · have h3 (x : α) : ¬ G.covered 3 x := by
      rintro ⟨v, hv, _⟩
      have := (G.bounds v).2
      omega
    rintro x _ (h | ⟨y, _, h, _⟩)
    · exact h3 x h
    · exact h3 y h

/-- The minimum refers to exactly the ratios achievable by one rule on
all finite status words. The membership part supplies an attaining rule. -/
theorem Words.minimum :
    IsLeast {t : ℝ | ∃ L θ ν μ : ℝ, 0 < θ ∧ 0 ≤ L ∧ 0 ≤ ν ∧ 0 ≤ μ ∧
      Words.HasRule (Words.nearest ν μ) L θ ∧ t = L/θ} (3 + 2 * Real.sqrt 2) := by
  constructor
  · obtain ⟨_, h, he⟩ := perHeightCertificate_minimum
    exact ⟨_, _, _, _, h.theta_pos, h.lambda_nonneg, h.nu_nonneg, h.mu_nonneg,
      (Words.symmetric_iff h.theta_pos h.lambda_nonneg h.nu_nonneg h.mu_nonneg).mp h, he.symm⟩
  · rintro _ ⟨L, θ, ν, μ, ht, hl, hn, hm, hr, rfl⟩
    exact perHeightCertificate_minimum.1 L θ ν μ ((Words.symmetric_iff ht hl hn hm).mpr hr)

/-- Theorem 1.2 using only a graph, a coloring and a fixed rule on words.
This cross-check uses the independent graph formulation of Theorem 1.1. -/
theorem GraphCheck.certificate_bound [Nonempty V] {G : SimpleGraph V}
    (hg : GraphCheck.IsIntervalGraph G) (c : V → ℕ) (hc : GraphCheck.Grundy G c)
    (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν) (hm : 0 ≤ μ)
    (hr : Words.HasRule (Words.nearest ν μ) L θ) :
    ((Finset.univ.image c).card : ℝ) ≤ 1 + (L/θ) * ((G.cliqueNum : ℝ) - 1) ∧
      3 + 2 * Real.sqrt 2 ≤ L/θ := by
  have h : 3 + 2 * Real.sqrt 2 ≤ L/θ :=
    Words.minimum.2 ⟨L, θ, ν, μ, ht, hl, hn, hm, hr, rfl⟩
  obtain ⟨R, he⟩ := GraphCheck.representation hg
  have hp : 1 ≤ G.cliqueNum := (GraphCheck.omega_eq he) ▸ clique_positive R
  have hp' : (1 : ℝ) ≤ G.cliqueNum := by exact_mod_cast hp
  exact ⟨(GraphCheck.grundy_bound hg c hc).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hp'))), h⟩

end FirstFit
