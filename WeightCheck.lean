import Direct

namespace FirstFit.FiniteRange
open Finset Filter
open scoped Topology
/-- Literal signs in Lemma 6.2 on the integer row 1,...,n. -/
theorem stress_average {n : ℤ} {C : ℤ → Bool} {r w : ℤ → ℝ} {ν L θ : ℝ}
    {Δ : Finset ℤ} {m : ℤ → ℝ}
    (hw0 : ∀ i ∉ Icc 1 n, w i = 0) (hr0 : ∀ i ∉ Icc 1 n, r i = 0)
    (hw : ∀ i ∈ Icc 1 n, 0 ≤ w i)
    (hf : ∀ i ∈ Icc 1 n, ν*r i - ∑ d ∈ Δ, m d*r (i+d) ≤ (if C i then L else 0) - θ)
    (hs : ∀ i ∈ Icc 1 n, (C (i-1) ∨ C i ∨ C (i+1)) →
      0 ≤ r i ∧ 0 ≤ ν*w i - ∑ d ∈ Δ, m d*w (i-d))
    (hq : ∀ i ∈ Icc 1 n, C (i-1) = false → C i = false → C (i+1) = false →
      r i ≤ 0 ∧ ν*w i - ∑ d ∈ Δ, m d*w (i-d) ≤ 0) :
    θ * ∑ i ∈ Icc 1 n, w i ≤ L * ∑ i ∈ Icc 1 n, (if C i then w i else 0) := by
  apply average Δ id m hw0 hr0 hw hf
  intro i hi
  by_cases he : C (i-1) ∨ C i ∨ C (i+1)
  · exact mul_nonneg (hs i hi he).2 (hs i hi he).1
  · push_neg at he
    obtain ⟨hl,hc,ht⟩ := he
    simp at hl hc ht
    exact mul_nonneg_of_nonpos_of_nonpos (hq i hi hl hc ht).2 (hq i hi hl hc ht).1

/-- The same q works simultaneously for all finite truncations, and the
closed-form sums are exactly those in Eq. (6.2). -/
theorem stress_uniform {D : ℕ} {μ : ℕ → ℝ} {L θ ν : ℝ}
    (h : FiniteRangeCertificate D μ L θ ν) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (∀ N : ℕ, 0 < N → 1 + (q+1/q)*((∑ i ∈ range (N+1), q^i) - N*q^N) ≤ L/θ) ∧
      Tendsto (fun N : ℕ => 1 + (q+1/q)*((∑ i ∈ range (N+1), q^i) - N*q^N))
        atTop (𝓝 ((1+1/q)/(1-q))) := by
  obtain ⟨q,hq,h1,he,_⟩ := finiteRangeCertificate_direct h
  let A := (q+1/q)/2
  have ha : 1 ≤ A := by unfold A; linarith [run_nu_ge_two hq]
  have ha2 : 2*A*q = 1+q^2 := by unfold A; field_simp; ring
  have ham : A*q ≤ 1 := by nlinarith
  have hp : 2*A*(∑ d ∈ range D, μ d*q^d) = ν := by
    apply mul_right_cancel₀ hq.ne'
    rw [mul_right_comm, ha2]
    exact he
  have ha' : 2*A = q+1/q := by unfold A; ring
  have hid (N : ℕ) : (∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), finiteWeight q A N i) =
      1 + (q+1/q)*((∑ i ∈ range (N+1), q^i) - N*q^N) := by
    rw [exact_weight_sum, ha']
  refine ⟨q, hq, h1, ?_, ?_⟩
  · intro N hN
    rw [← hid]
    exact geometric_test h.single.tests hq h1 ha ham hp he.ge N hN
  · rw [← funext hid]
    exact exact_weight_limit_runK hq h1

end FirstFit.FiniteRange
