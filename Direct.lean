import PaperGeometric
import PaperParameter
import PaperTriangle
import PaperTilt
import RangeBridge

/-!
# Section 6. One weighted proof for Theorem 6.1 and Proposition 6.3

Use only the consequences of Lemma 6.2 in Tests. The finite-range
certificate gives these by averaging. The asymmetric certificate gives
the same tests after tilting the weights. Neither proof needs recurrences.
Index d in a finite sum denotes distance d + 1 in the manuscript.
-/

namespace FirstFit
open Finset Filter

variable {D : ℕ} {μ : ℕ → ℝ} {L θ ν : ℝ}

namespace FiniteRange.Tests

/-- When only the first weight is nonzero, the test is exactly the
nearest-neighbor test, with the same zero extension at both boundaries. -/
theorem nearest (h : Tests D μ L θ ν)
    (hf : ∀ d ∈ range D, 1 ≤ d → μ d = 0) : Tests 1 μ L θ ν := by
  have hi (w : ℤ → ℝ) (i : ℤ) : interp D μ w i = interp 1 μ w i := by
    unfold interp
    rw [sum_eq_single_of_mem 0 (mem_range.mpr h.positive)]
    · simp
    · intro d hd hd0
      rw [hf d hd (by omega), zero_mul]
  refine ⟨by decide, fun d hd => h.hμ _ (mem_range.mpr
    ((mem_range.mp hd).trans_le h.positive)), h.hθ, h.first, ?_⟩
  intro a b ha hb w hw hn hs hq hx
  exact h.bound ha hb w hw hn (by simpa only [hi] using hs) (by simpa only [hi] using hq) hx

/-- The tent rules out ν < 2τ. If equality holds, the triangular
weights rule out a stencil supported only at distance one. -/
theorem strict_or_far (h : Tests D μ L θ ν) :
    2 * (∑ d ∈ range D, μ d) < ν ∨ ∃ k ∈ range D, 1 ≤ k ∧ 0 < μ k := by
  by_cases he : ∃ k ∈ range D, 1 ≤ k ∧ 0 < μ k
  · exact Or.inr he
  have hf (d : ℕ) (hd : d ∈ range D) (hd1 : 1 ≤ d) : μ d = 0 :=
    le_antisymm (not_lt.mp (fun hp => he ⟨d,hd,hd1,hp⟩)) (h.hμ d hd)
  left
  refine lt_of_le_of_ne h.dominate ?_
  intro eq
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h.positive)] at eq
  · exact (h.nearest hf).triangle eq.symm
  · intro d hd hd0
    exact hf d hd (by omega)

/-- Equation (6.2) for each root. The parameter remains fixed as N grows. -/
theorem root_bound (h : Tests D μ L θ ν) {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (he : (1+q^2)*(∑ d ∈ range D, μ d*q^d) = ν*q) :
    runK q ≤ L / θ := by
  let A := (q + 1/q)/2
  have ha : 1 ≤ A := by
    unfold A
    linarith only [run_nu_ge_two hq]
  have hA : 2*A*q = 1+q^2 := by
    unfold A
    field_simp [hq.ne']
    ring
  have hAq : A*q ≤ 1 := by nlinarith only [hA,hq,h1]
  have hc : 2*A*(∑ d ∈ range D, μ d*q^d) = ν := by
    apply mul_right_cancel₀ hq.ne'
    rw [mul_right_comm, hA]
    exact he
  apply le_of_tendsto (exact_weight_limit_runK hq h1)
  exact (eventually_gt_atTop (0 : ℕ)).mono
    (fun N hN => geometric_test h hq h1 ha hAq hc he.ge N hN)

/-- A single application of the parameter and weight arguments. -/
theorem weighted_bound (h : Tests D μ L θ ν) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (1+q^2)*(∑ d ∈ range D, μ d*q^d) = ν*q ∧ runK q ≤ L/θ := by
  obtain ⟨q,hq,h1,he⟩ :=
    paper_parameter_sum h.positive h.hμ h.first h.dominate h.strict_or_far
  -- Convert the equation in the manuscript to the equivalent form used
  -- for the two shift inequalities, clearing the positive denominator q.
  rw [← paperEta_eq D μ hq] at he
  have hp := (div_eq_iff hq.ne').mp he
  exact ⟨q,hq,h1,hp,h.root_bound hq h1 hp⟩

/-- With D = 1 the characteristic equation gives the specified root,
and equality in (5.4) forces the claimed weight ratio. -/
theorem one (h : Tests 1 μ L θ ν) :
    0 < μ 0 ∧ 2 * μ 0 < ν ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = ν / μ 0 ∧ runK q ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    (L/θ = 3 + 2 * Real.sqrt 2 → ν / μ 0 = 2 * Real.sqrt 2) := by
  have ht : 2 * μ 0 < ν := by
    rcases h.strict_or_far with hs | ⟨k,hk,hk1,_⟩
    · simpa using hs
    · exact (not_le.mpr (mem_range.mp hk) hk1).elim
  obtain ⟨q,hq,h1,he,hk⟩ := h.weighted_bound
  have hr : q + 1/q = ν / μ 0 := by
    simp at he
    apply (eq_div_iff h.first.ne').mpr
    apply mul_right_cancel₀ hq.ne'
    rw [← he]
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ hq.ne']
    ring
  have hl := runK_lower hq h1
  refine ⟨h.first, ht, ⟨q,hq,h1,hr,hk⟩, hl.trans hk, ?_⟩
  intro eq
  have hs := (runK_eq_min_iff hq h1).mp (le_antisymm (hk.trans eq.le) hl)
  rw [← hr, hs, run_nu_star]

end FiniteRange.Tests

/-- Parameter-specific form of Proposition 6.3(b). -/
theorem finiteRangeCertificate_direct (h : FiniteRangeCertificate D μ L θ ν) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (1+q^2)*(∑ d ∈ range D, μ d*q^d) = ν*q ∧ runK q ≤ L/θ :=
  h.single.tests.weighted_bound

/-- Proposition 6.3(b). -/
theorem finiteRangeCertificate_barrier (h : FiniteRangeCertificate D μ L θ ν) :
    3 + 2 * Real.sqrt 2 ≤ L/θ := by
  obtain ⟨_,hq,h1,_,hbound⟩ := finiteRangeCertificate_direct h
  exact (runK_lower hq h1).trans hbound

/-- Theorem 6.1, symmetric immediate neighbors. The matching construction
uses the run rule with parameters (1+1/q, 1-q, q+1/q, 1). -/
theorem perHeightCertificate_barrier {L θ ν μ : ℝ}
    (h : PerHeightCertificate L θ ν μ) :
    0 < μ ∧ 2 * μ < ν ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = ν/μ ∧ runK q ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    (L/θ = 3 + 2 * Real.sqrt 2 → ν/μ = 2 * Real.sqrt 2) := by
  exact ((finiteRangeCertificate_one_iff (μ := fun _ => μ)).mpr h).single.tests.one

/-- Proposition 6.3(a). Both weights are positive and the parameter-specific
lower bound uses their geometric mean. -/
theorem asymmetricCertificate_barrier {L θ ν μL μR : ℝ}
    (h : AsymmetricCertificate L θ ν μL μR) :
    0 < μL ∧ 0 < μR ∧ 0 < Real.sqrt (μL * μR) ∧ 2 * Real.sqrt (μL * μR) < ν ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = ν / Real.sqrt (μL * μR) ∧
      3 + 2 * Real.sqrt 2 ≤ runK q ∧ runK q ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    (L/θ = 3 + 2 * Real.sqrt 2 → ν / Real.sqrt (μL * μR) = 2 * Real.sqrt 2) := by
  obtain ⟨hl, hr⟩ := h.weights_pos
  obtain ⟨hm, hν, ⟨q, hq, hq', ht, hk⟩, hb, he⟩ :=
    h.tests.one
  exact ⟨hl, hr, hm, hν, ⟨q, hq, hq', ht, runK_lower hq hq', hk⟩, hb, he⟩

/-- The exact minimum and an explicit attaining quadruple. -/
theorem perHeightCertificate_minimum :
    (∀ L θ ν μ : ℝ, PerHeightCertificate L θ ν μ → 3 + 2 * Real.sqrt 2 ≤ L/θ) ∧
    (PerHeightCertificate (1+1/qStar) (1-qStar) (2*Real.sqrt 2) 1 ∧
      (1+1/qStar)/(1-qStar) = 3 + 2 * Real.sqrt 2) := by
  refine ⟨fun _ _ _ _ h => (perHeightCertificate_barrier h).2.2.2.1, ?_, runK_star⟩
  rw [← run_nu_star]
  exact (run_perHeightCertificate qStar_pos qStar_lt_one).1

/-- The run rule attains the lower bound in the class with any positive D.
For D greater than one the witness uses zero at all farther distances. -/
theorem finiteRangeCertificate_attained (hD : 0 < D) :
    FiniteRangeCertificate D (fun d => if d = 0 then 1 else 0)
      (1 + 1/qStar) (1-qStar) (2*Real.sqrt 2) ∧
    (1 + 1/qStar)/(1-qStar) = 3 + 2 * Real.sqrt 2 :=
  ⟨perHeightCertificate_minimum.2.1.extend_range hD, perHeightCertificate_minimum.2.2⟩

/-- In particular the constant-one coefficient function works for D = 1. -/
theorem finiteRangeCertificate_example :
    FiniteRangeCertificate 1 (fun _ => 1)
      (1 + 1/qStar) (1-qStar) (2*Real.sqrt 2) :=
  finiteRangeCertificate_one_iff.mpr perHeightCertificate_minimum.2.1

end FirstFit
