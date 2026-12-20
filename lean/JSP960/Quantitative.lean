import OAI.Combinatorics.TriangleRemoval.Main

/-! The two numerical assertions of Bollobás and Erdős with explicit quantifiers. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology
namespace JSP960

theorem expected_order :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ (3 / 2 : ℝ) ≤ expectation n (fun G => (G.card : ℝ)) ∧
      expectation n (fun G => (G.card : ℝ)) ≤ b * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hp := sharpConstant_pos
  refine ⟨sharpConstant / 2, 2 * sharpConstant, by positivity, by positivity, ?_⟩
  obtain ⟨hl, hu⟩ := tendsto_order.mp sharp_terminal_leave_expectation
  filter_upwards [hl _ (show sharpConstant / 2 < sharpConstant by linarith),
    hu _ (show sharpConstant < 2 * sharpConstant by linarith),
    eventually_gt_atTop (0 : ℕ)] with n h₁ h₂ hn
  exact ⟨(le_div_iff₀ (normalization_pos hn)).mp h₁.le,
    (div_le_iff₀ (normalization_pos hn)).mp h₂.le⟩

theorem terminal_tail (C : ℝ) (hC : sharpConstant < C) :
    Tendsto (fun n => probability n (fun G =>
      C * (n : ℝ) ^ (3 / 2 : ℝ) < (G.card : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (sharp_terminal_leave_probability (C - sharpConstant)
    (sub_pos.mpr hC))
  · filter_upwards with n
    apply pmfMean_nonneg (terminalLaw n)
    intro G _
    split_ifs <;> norm_num
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply pmfMean_mono (terminalLaw n)
    intro G _
    by_cases h : C * normalization n < (G.card : ℝ)
    · have h' : C < normalizedLeave n G := (lt_div_iff₀ (normalization_pos hn)).mpr h
      have hh := (sub_lt_sub_right h' sharpConstant).trans_le (le_abs_self _)
      change (if C * normalization n < (G.card : ℝ) then (1 : ℝ) else 0) ≤
        (if C - sharpConstant < |normalizedLeave n G - sharpConstant| then 1 else 0)
      rw [ite_eq_left h, ite_eq_left hh]
    · change (if C * normalization n < (G.card : ℝ) then (1 : ℝ) else 0) ≤
        (if C - sharpConstant < |normalizedLeave n G - sharpConstant| then 1 else 0)
      rw [ite_eq_right h]
      split_ifs <;> norm_num

end JSP960
