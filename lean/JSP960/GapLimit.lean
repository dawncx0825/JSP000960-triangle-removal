import JSP960.Defect

/-! An expectation estimate used for all global properties. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

open Six

lemma base_limit : Tendsto (fun n => expectation n base) atTop (𝓝 (1/8)) := by
  have h := (sharp_terminal_leave_expectation.const_mul (12*s^5)).sub_const (5*s^6)
  rw [show 12*s^5*sharpConstant-5*s^6 = 1/8 by
    rw [← s_six]; unfold s; ring] at h
  refine h.congr' ?_
  filter_upwards with n
  change _ = pmfMean (terminalLaw n) base
  unfold base normalizedLeave expectation
  simp_rw [pmfMean_sub,pmfMean_const_mul,pmfMean_const,div_eq_mul_inv,pmfMean_mul_const]
  rfl

theorem gap_limit : Tendsto (fun n => expectation n gap) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ha.trans_le (pmfMean_nonneg (terminalLaw n) (fun G hG =>
      gap_nonneg G (terminal_support_subset hG) (by exact_mod_cast hn)))
  · intro b hb
    filter_upwards [trace_upper (show (1:ℝ)/8 < 1/8+b/2 by linarith),
      base_limit.eventually_const_lt (show (1:ℝ)/8-b/2 < 1/8 by linarith)] with n hu hl
    have h : expectation n gap = expectation n scaledTrace - expectation n base :=
      pmfMean_sub _ _ _
    rw [h]
    linarith

lemma controls (A : ∀ n, Graph n → Prop) {b : ℝ} (hb : 0 < b)
    (h : ∀ n : ℕ, 0 < (n : ℝ) → ∀ G : Graph n, G ⊆ completeGraph n →
      gap G ≤ b → ¬ A n G) :
    Tendsto (fun n => probability n (A n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => expectation n gap / b) atTop (𝓝 0) := by
    simpa using gap_limit.div_const b
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards with n
    apply pmfMean_nonneg (terminalLaw n)
    intro G _
    split <;> norm_num
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hb).mpr
    change pmfMean (terminalLaw n) (fun G => if A n G then (1 : ℝ) else 0)*b ≤
      pmfMean (terminalLaw n) gap
    rw [← pmfMean_mul_const]
    apply pmfMean_mono
    intro G hG
    by_cases ha : A n G
    · rw [ite_eq_left ha,one_mul]
      exact le_of_not_ge (fun hl => h n hn' G (terminal_support_subset hG) hl ha)
    · rw [ite_eq_right ha,zero_mul]
      exact gap_nonneg G (terminal_support_subset hG) hn'

end
end JSP960.Spectral
