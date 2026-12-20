import JSP960.GapLimit

/-! Uniform estimate for the normalized adjacency operator minus the rank-one limit. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

def residual (G : Graph n) (x : Vec n) : Vec n :=
  fun i => T G x i - s * avg x

lemma residual_split (G : Graph n) (x : Vec n) (i : Fin n) :
    residual G x i = T G (fun j => x j - avg x) i + avg x * degreeError G i := by
  simp only [residual,T,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    adj_row,degreeError,s]
  ring

lemma residual_bound (G : Graph n) (hn : 0 < (n : ℝ)) (x : Vec n) (hx : E x ≤ n) :
    E (residual G x) ≤ 2*E (T G (fun j => x j - avg x)) + 2*(n*degreeMSE G) := by
  have h : (avg x)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hx,variance hn x,E_nonneg (fun i => x i - avg x)]
  unfold degreeMSE E
  rw [mul_div_cancel₀ _ hn.ne',Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [residual_split]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (degreeError G i)),
    sq_nonneg (T G (fun j => x j - avg x) i - avg x * degreeError G i)]

def threshold (ε : ℝ) := min ((ε^2/4)^3) (3*s^4*(ε^2/4))

lemma threshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < threshold ε := by
  have := s_pos
  unfold threshold
  positivity

lemma small_operator (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hd : gap G ≤ threshold ε)
    (x : Vec n) (hx : E x ≤ n) :
    E (residual G x) ≤ ε^2*n := by
  let y : Vec n := fun i => x i - avg x
  let r := ε^2/4
  have hr : 0 < r := by unfold r; positivity
  have hy : ∑ i, y i = 0 := by simp [y,avg_spec hn]
  have he : E y ≤ n := by
    have h : 0 ≤ (n:ℝ)*(avg x)^2 := by positivity
    unfold y
    linarith only [variance hn x,h,hx]
  have h := gap_controls G hg hn y hy he
  have hm := degreeMSE_nonneg G
  have hb : n*degreeMSE G ≤ r*n := by
    have hs := s_pos
    apply le_of_mul_le_mul_left _ (show 0 < 3*s^4 by positivity)
    have h₁ : gap G ≤ 3*s^4*r := hd.trans (min_le_right _ _)
    linarith only [h,E_nonneg (T G (T G (T G y))),mul_le_mul_of_nonneg_left h₁ hn.le]
  have hc : E (T G y) ≤ r*n := by
    apply le_of_mul_le_mul_left _ (show 0 < 3*r^2 by positivity)
    have h₂ : gap G ≤ r^3 := hd.trans (min_le_left _ _)
    have ht : 0 ≤ 3*s^4*(n*degreeMSE G) := by positivity
    linarith only [h,ht,mul_le_mul_of_nonneg_left h₂ hn.le,
      power_bound G y hr.le,mul_le_mul_of_nonneg_left he (show 0 ≤ r^3 by positivity)]
  apply (residual_bound G hn x hx).trans
  change 2*E (T G y) + 2*(n*degreeMSE G) ≤ _
  unfold r at hb hc
  linarith only [hb,hc]

/-- The operator norm of A/√n - s J/n converges to zero in probability.
Test on the ball of radius √n, so indicator vectors are admissible directly. -/
theorem operator_limit (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun G =>
      ∃ x : Vec n, E x ≤ n ∧ ε^2*n < E (residual G x))) atTop (𝓝 0) := by
  apply controls _ (threshold_pos hε)
  rintro n hn G hg hd ⟨x,hx,h⟩
  exact h.not_ge (small_operator G hg hn hε hd x hx)

end
end JSP960.Spectral
