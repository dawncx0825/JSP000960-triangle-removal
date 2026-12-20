import JSP960.SixCount
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}

def budget : ℝ := 12*2048*8192*(3 : ℝ)^89

lemma scale_q (hd : 1 ≤ prefixD n) :
    scale n * (cavityReference (prefixD n) 1)^6 ≤ (n : ℝ)^3 * (1/8) := by
  have hq : (cavityReference (prefixD n) 1)^2 = 1/(1+2*prefixD n) := by
    rw [cavityReference_sq (zero_le_one.trans hd) (by norm_num)]
    simp only [cavityWeight,mul_one]
  have hD : 0 < prefixD n := zero_lt_one.trans_le hd
  have h : prefixD n * 1/(1+2*prefixD n) ≤ 1/2 := by
    field_simp
    linarith
  rw [scale,pow_mul (cavityReference (prefixD n) 1) 2 3,hq,mul_assoc,← mul_pow,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) h 3).trans_eq (by norm_num)) (by positivity)

lemma collapse {D q N S a ε : ℝ} (_hD : 1 ≤ D) (hq : 0 < q)
    (_hN : 0 ≤ N) (hS : 0 ≤ S) (hε : 0 < ε)
    (hA : (1+2*D)^75/D^90 ≤ ((3 : ℝ)^89*(1/D))*q^6)
    (hB : budget * (1/D) ≤ ε) (hscale : S*q^6 ≤ N*(1/8))
    (h : a ≤ 12*(2048*(8192*S)*((1+2*D)^75/D^90)) +
      S*(1+ε)^3*((1+ε)*q^6)) :
    a ≤ N*((ε+(1+ε)^4)/8) := by
  have hu := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ 12*2048*8192*S by positivity)
  have hv := mul_le_mul_of_nonneg_left hB (show 0 ≤ S*q^6 by positivity)
  unfold budget at hv
  calc
    _ ≤ (ε+(1+ε)^4)*(S*q^6) := by linarith only [h,hu,hv]
    _ ≤ (ε+(1+ε)^4)*(N*(1/8)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

theorem clean_upper (c C : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
      ∀ S : Finset (Fin 6 ↪ Fin n), (∀ x ∈ S, Clean G x) →
      ∑ x ∈ S, focusSurvival G (queries x) ≤ (n : ℝ)^3*((ε+(1+ε)^4)/8) := by
  have hδ : Tendsto (fun n : ℕ => (n : ℝ)^(-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := prefixD_inv_tendsto.const_mul budget
  rw [mul_zero] at ht
  filter_upwards [product_stability c C hc 6 ε hε,clean_error c C hc,
    hδ.eventually_le_const hε,ht.eventually_le_const hε,prefix_scales_eventually_pos]
    with n hp he hδ ht hn
  intro G hg S hs
  let q := cavityReference (prefixD n) 1
  have hq : 0 < q := cavityReference_pos (zero_lt_one.trans_le hn.2) (by norm_num)
  have h₀ : 0 ≤ scale n := by unfold scale prefixD; positivity
  apply collapse hn.2 hq (by positivity) h₀ hε (relative_collision_power hn.2 (by norm_num))
    ht (scale_q hn.2)
  calc
    _ ≤ ∑ x ∈ S, (|focusSurvival G (queries x) - cavityProduct G (queries x)| +
        (1+ε)*q^6) := by
      apply Finset.sum_le_sum
      intro x hx
      have hb : (queries x).card = 6 := (place_card x hex).trans hex_card
      have hv : |cavityProduct G (queries x) - q^6| ≤ ε*q^6 :=
        hp G hg _ (hs x hx).1 hb
      linarith only [(abs_le.mp hv).2,le_abs_self
        (focusSurvival G (queries x) - cavityProduct G (queries x))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (he G hg S hs) (mul_le_mul_of_nonneg_right
        (query_scale hg hδ hε.le S (fun x hx => (hs x hx).1)) (by positivity))

end
end JSP960.Six
