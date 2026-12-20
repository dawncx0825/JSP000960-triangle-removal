import JSP960.BlockBound

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

lemma product_stability (c C : ℝ) (hc : 0 < c) (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
      ∀ F : Graph n, F ⊆ G → F.card = b →
      |cavityProduct G F - (cavityReference (prefixD n) 1)^b| ≤
        ε*(cavityReference (prefixD n) 1)^b := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₁ : Tendsto (fun t : ℝ => (1+t)^b) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => (1+t)^b) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₂ : Tendsto (fun t : ℝ => (1-t)^b) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => (1-t)^b) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₃ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const zero_lt_one
  obtain ⟨t,ht,hlt,hhi,hlo⟩ := (hp.and (h₃.and
    ((h₁.eventually_lt_const (show (1 : ℝ) < 1+ε by linarith)).and
      (h₂.eventually_const_lt (show 1-ε < (1 : ℝ) by linarith))))).exists
  filter_upwards [goodPrefix_cavity_stability hc ht,prefix_scales_eventually_pos] with n hs hn
  intro G hg F hf hb
  let q := cavityReference (prefixD n) 1
  let u := fun e => cavityLimit (triangleHypergraph G) e none 1
  have hq : 0 < q := cavityReference_pos (zero_lt_one.trans_le hn.2) (by norm_num)
  have rel (e) (he : e ∈ F) : |u e - q| ≤ t*q := by
    apply relative_error_absolute hq
    have h := (hs C G hg 1 ⟨zero_le_one,le_rfl⟩).1 ⟨e,hf he⟩
    rw [← active_cavity_eq] at h
    exact h
  have hlo' : (1-ε)*q^b ≤ cavityProduct G F := by
    apply (mul_le_mul_of_nonneg_right hlo.le (pow_nonneg hq.le b)).trans
    rw [← mul_pow,← hb,← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sub_nonneg.mpr hlt.le) hq.le)
    intro e he
    change (1-t)*q ≤ u e
    linarith only [(abs_le.mp (rel e he)).1]
  have hhi' : cavityProduct G F ≤ (1+ε)*q^b := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hhi.le (pow_nonneg hq.le b))
    rw [← mul_pow,← hb,← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => (cavityLimit_mem_unit _ _ _ _).1)
    intro e he
    change u e ≤ (1+t)*q
    linarith only [(abs_le.mp (rel e he)).2]
  change |cavityProduct G F - q^b| ≤ ε*q^b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma relative_collision_power {D : ℝ} (hD : 1 ≤ D) {b : ℕ} (hb : b ≤ 28) :
    (1+2*D)^75/D^90 ≤ ((3 : ℝ)^89*(1/D)) * (cavityReference D 1)^b := by
  have hd := zero_lt_one.trans_le hD
  have hq := cavityReference_pos hd (show (0 : ℝ) ≤ 1 by norm_num)
  have hq1 := cavityReference_le_one hd (show (0 : ℝ) ≤ 1 by norm_num)
  have hq2 : (cavityReference D 1)^2 = 1/(1+2*D) := by
    rw [cavityReference_sq hd.le (by norm_num)]
    simp only [cavityWeight,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1 hb)
    (by positivity : 0 ≤ (3 : ℝ)^89*(1/D)))
  rw [show 28 = 2*14 by norm_num,pow_mul,hq2]
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*D) (by linarith : 1+2*D ≤ 3*D) 89
  rw [mul_pow] at hn
  field_simp
  rw [mul_comm (D^89)]
  exact hn

/-- Uniform mean absolute error relative to q^b. L is allowed to vary with n.
The cost comparison is a separate hypothesis, not an assumption of
independence of the edge survival indicators. -/
theorem family_relative_error (c C : ℝ) (hc : 0 < c) {b : ℕ} (hb : b ≤ 28)
    (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
    ∀ {X A : Type} [Fintype A] (S : Finset X) (Q : X → Graph n) (B : A → X → Graph n)
      (L : ℝ), ForestCover G S Q B L → (∀ x ∈ S, (Q x).card = b) →
      Fintype.card A * L ≤ K * S.card →
    ∑ x ∈ S, |focusSurvival G (Q x) - (cavityReference (prefixD n) 1)^b| ≤
      (S.card : ℝ) * ε * (cavityReference (prefixD n) 1)^b := by
  have ht := prefixD_inv_tendsto.const_mul (2048*K*(3 : ℝ)^89)
  rw [mul_zero] at ht
  filter_upwards [family_cavity_error c C hc,product_stability c C hc b (ε/2) (by positivity),
    ht.eventually_le_const (half_pos hε),prefix_scales_eventually_pos] with n he hp ht hn
  intro G hg X A inst S Q B L h hcard hL
  let D := prefixD n
  let q := cavityReference D 1
  have hd : 0 < D := zero_lt_one.trans_le hn.2
  have hq : 0 < q := cavityReference_pos hd (by norm_num)
  have hm : 0 ≤ (1+2*D)^75/D^90 := by positivity
  have hmain : Fintype.card A * (2048*L*((1+2*D)^75/D^90)) ≤
      (S.card : ℝ)*(ε/2)*q^b := by
    calc
      _ = 2048*((Fintype.card A : ℝ)*L)*((1+2*D)^75/D^90) := by ring
      _ ≤ 2048*(K*S.card)*(((3 : ℝ)^89*(1/D))*q^b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num))
          (relative_collision_power hn.2 hb) hm (by positivity)
      _ = (S.card : ℝ)*(2048*K*(3 : ℝ)^89*(1/D))*q^b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
        (by positivity)
  calc
    _ ≤ ∑ x ∈ S, (|focusSurvival G (Q x) - cavityProduct G (Q x)| + ε/2*q^b) := by
      apply Finset.sum_le_sum
      intro x hx
      exact (abs_sub_le _ (cavityProduct G (Q x)) _).trans
        (add_le_add_right (hp G hg _ (h.valid x hx) (hcard x hx)) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      apply (add_le_add_left ((he G hg S Q B L h).trans hmain) _).trans_eq
      dsimp only [q,D]
      ring

end
end JSP960
