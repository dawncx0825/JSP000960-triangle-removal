import JSP960.Chords
import JSP960.GapLimit

/-! Labelled and induced six-cycle counts in L¹. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}
open Spectral

def scaledCount (S : Finset (Word n)) := (S.card : ℝ)/(n:ℝ)^3
def edgeError (G : Graph n) := |normalizedLeave n G - sharpConstant|

lemma edge_L1 : Tendsto (fun n => expectation n edgeError) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [sharp_terminal_leave_l2.eventually_lt_const (sq_pos_of_pos hε)] with n hn
  have h := pmfMean_sq_le (terminalLaw n) edgeError
  simp only [edgeError,sq_abs] at h
  rw [Real.dist_eq,sub_zero]
  exact abs_lt_of_sq_lt_sq (h.trans_lt hn) hε.le

lemma trace_abs (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n:ℝ)) :
    |scaledTrace G - 1/8| ≤ gap G + 12*s^5*edgeError G := by
  have h : scaledTrace G - 1/8 = gap G + 12*s^5*(normalizedLeave n G - sharpConstant) := by
    rw [← s_six]; unfold gap base s; ring
  have hs := s_pos
  rw [h]
  apply (abs_add_le _ _).trans_eq
  rw [abs_of_nonneg (gap_nonneg G hg hn),abs_mul,abs_of_nonneg (by positivity : 0 ≤ 12*s^5)]
  rfl

lemma exceptional_cost {G : Graph n} (hg : LocalCaps n G)
    (hp : 0 < prefixDensity n) (hd : 1 ≤ prefixD n) (hs : prefixDensity n * prefixD n^4 ≤ 1)
    (hn : 0 < (n : ℝ)) :
    scaledTrace G ≤ scaledCount (induced G) + 864*(1/prefixD n) := by
  have hd' : 0 ≤ prefixD n := zero_le_one.trans hd
  have h : Caps G (2*prefixD n) (2*((n:ℝ)*prefixDensity n)) := by
    simpa [Caps,mul_assoc] using hg.2
  have he := (exceptions_bound (by positivity) (by positivity) h hg.1).trans
    (exception_scale hp hd hs)
  have hc := (chords_bound (by positivity) (by positivity) h).trans
    (exception_scale hp hd hs)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (split_induced G hg.1)
  push_cast at h₁
  unfold scaledTrace traceSix scaledCount
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)^3),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [h₁,he,hc]

lemma pointwise (G : Graph n) (hg : G ⊆ completeGraph n)
    (hp : 0 < prefixDensity n) (hd : 1 ≤ prefixD n) (hs : prefixDensity n * prefixD n^4 ≤ 1)
    (hn : 0 < (n : ℝ)) (F : Finset (Word n)) (hF : induced G ⊆ F) (hW : F ⊆ walks G) :
    |scaledCount F - 1/8| ≤ gap G + 12*s^5*edgeError G + 864*(1/prefixD n) +
      (n:ℝ)^3*(if ¬ LocalCaps n G then 1 else 0) := by
  have h₁ : scaledCount (induced G) ≤ scaledCount F := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hF)) (by positivity)
  have h₂ : scaledCount F ≤ scaledTrace G := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hW)) (by positivity)
  have h₃ : 0 ≤ scaledCount F := by unfold scaledCount; positivity
  have h₄ : 0 ≤ 864*(1/prefixD n) := by have := zero_lt_one.trans_le hd; positivity
  apply (abs_sub_le (scaledCount F) (scaledTrace G) (1/8)).trans
  rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
  have h := trace_abs G hg hn
  by_cases hc : LocalCaps n G
  · simp only [ite_eq_right (not_not.mpr hc),mul_zero,add_zero]
    linarith only [h,h₁,exceptional_cost hc hp hd hs hn]
  · rw [ite_eq_left hc,mul_one]
    linarith only [h,h₃,h₄,crude G]

theorem between_L1 (F : ∀ {n}, Graph n → Finset (Word n))
    (hi : ∀ {n} (G : Graph n), induced G ⊆ F G)
    (hw : ∀ {n} (G : Graph n), F G ⊆ walks G) :
    Tendsto (fun n => expectation n (fun G => |scaledCount (F G) - 1/8|)) atTop (𝓝 0) := by
  have hbad := localCaps_superpolynomial (3:ℕ)
  simp only [Real.rpow_natCast] at hbad
  have ht := ((gap_limit.add (edge_L1.const_mul (12*s^5))).add
    (prefixD_inv_tendsto.const_mul 864)).add hbad
  simp only [mul_zero,add_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards with n
    exact pmfMean_nonneg (terminalLaw n) (fun _ _ => abs_nonneg _)
  · filter_upwards [prefix_scales_eventually_pos,prefixTemplateFactor_mixed_gain 0 4 (by norm_num),
      eventually_gt_atTop (0 : ℕ)] with n hp hs hn
    simp only [prefixTemplateFactor,Real.rpow_zero,one_mul] at hs
    have h := pmfMean_mono (terminalLaw n) (fun G hG =>
      pointwise G (terminal_support_subset hG) hp.1 hp.2 hs (by exact_mod_cast hn)
        (F G) (hi G) (hw G))
    simp only [pmfMean_add,pmfMean_const_mul,pmfMean_const] at h
    have hprob : pmfMean (terminalLaw n) (fun G => if ¬ LocalCaps n G then 1 else 0) =
        probability n (fun G => ¬ LocalCaps n G) := by
      unfold probability expectation pmfMean
      apply Finset.sum_congr rfl
      intro G _
      by_cases hg : LocalCaps n G <;> simp [hg]
    rw [hprob] at h
    exact h

theorem induced_L1 :
    Tendsto (fun n => expectation n (fun G => |scaledCount (induced G) - 1/8|)) atTop (𝓝 0) :=
  between_L1 induced (fun _ => le_rfl) (fun _ => (Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))

theorem labelled_L1 :
    Tendsto (fun n => expectation n (fun G => |scaledCount (labelled G) - 1/8|)) atTop (𝓝 0) :=
  between_L1 labelled (fun _ => Finset.filter_subset _ _) (fun _ => Finset.filter_subset _ _)

end
end JSP960.Six
