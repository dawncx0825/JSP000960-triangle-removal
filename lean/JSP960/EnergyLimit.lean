import JSP960.ForkBound

/-! Normalized upper bound for the sum of squared degrees. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

def scaledEnergy (G : Graph n) : ℝ := degreeEnergy G / (n : ℝ)^2
def energyLoss : ℝ := 16384*(3 : ℝ)^75 + 7

lemma exceptional_small (hD : 1 ≤ prefixD n)
    (hs : prefixDensity n ≤ (prefixD n ^ 50)⁻¹) :
    prefixM n * (2*(1+6*prefixD n)) ≤ (n : ℝ)^2 * (7*(1/prefixD n)) := by
  have hd := zero_lt_one.trans_le hD
  have h₂ : prefixDensity n ≤ (prefixD n ^ 2)⁻¹ :=
    hs.trans (by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hD (show 2 ≤ (50 : ℕ) by norm_num)))
  have h : prefixDensity n * (1+6*prefixD n) ≤ 7*(1/prefixD n) := by
    apply (mul_le_mul h₂ (show 1+6*prefixD n ≤ 7*prefixD n by linarith)
      (by positivity) (by positivity)).trans_eq
    field_simp
  unfold prefixM
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ)))
  exact le_of_eq (by ring)


lemma wide_collision_power_bound {D : ℝ} (hD : 1 ≤ D) :
    (1+2*D)^75/D^90 ≤ (3 : ℝ)^75/D^2 := by
  have hd := zero_lt_one.trans_le hD
  calc
    _ ≤ (3*D)^75/D^90 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = (3 : ℝ)^75/D^15 := by rw [mul_pow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hD (by norm_num))

lemma charge_small (hD : 1 ≤ prefixD n) :
    4096*forestMass n 3 2*((1+2*prefixD n)^75/prefixD n^90) ≤
    (n : ℝ)^2 * ((16384*(3 : ℝ)^75)*(1/prefixD n)) := by
  have hd := zero_lt_one.trans_le hD
  have hid : forestMass n 3 2 = 4*(n : ℝ)^2*prefixD n := by
    unfold forestMass prefixD
    norm_num
    ring
  rw [hid]
  apply (mul_le_mul_of_nonneg_left (wide_collision_power_bound hD) (by positivity :
    0 ≤ 4096 * (4*(n : ℝ)^2*prefixD n))).trans_eq
  field_simp
  ring

lemma energy_main {c C ε : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (hp : 0 < prefixDensity n) (hδ : (n : ℝ)^(-c) ≤ ε) (hD : 1 ≤ prefixD n) :
    degreeEnergy G*((1+ε)^2*(cavityReference (prefixD n) 1)^2) ≤
      (n : ℝ)^2 * ((1+ε)^4/2) := by
  have hd := zero_lt_one.trans_le hD
  have hq : (cavityReference (prefixD n) 1)^2 = 1/(1+2*prefixD n) := by
    rw [cavityReference_sq hd.le (by norm_num)]
    simp only [cavityWeight,mul_one]
  have hhalf : prefixD n * (cavityReference (prefixD n) 1)^2 ≤ 1/2 := by
    rw [hq]
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_right (prefix_energy_bound hg hp hδ)
    (by positivity : 0 ≤ (1+ε)^2*(cavityReference (prefixD n) 1)^2)).trans
  calc
    _ = ((n : ℝ)^2 * (1+ε)^4) * (prefixD n * (cavityReference (prefixD n) 1)^2) := by ring
    _ ≤ ((n : ℝ)^2 * (1+ε)^4) * (1/2) :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = _ := by ring

theorem conditional_energy (c C : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
      pmfMean (finish G) scaledEnergy ≤ (1+ε)^4/2 + energyLoss*(1/prefixD n) := by
  have hδ : Tendsto (fun n : ℕ => (n : ℝ)^(-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [energy_bound c C hc hε,hδ.eventually_le_const hε,prefix_short_suppression 0,
    prefix_scales_eventually_pos,eventually_gt_atTop (0 : ℕ)] with n h hδ hs hp hn
  intro G hg
  have hp' := hp.1
  have hm : 0 < (G.card : ℝ) := by
    rw [hg.2.1]
    unfold prefixM
    positivity
  have hne : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hm)
  have he := h G hg hne
  rw [hg.2.1] at he
  simp only [prefixTemplateFactor,Real.rpow_zero,one_mul] at hs
  have hm' := energy_main hg hp.1 hδ hp.2
  have h₁ := exceptional_small hp.2 hs
  have h₂ := charge_small hp.2
  unfold scaledEnergy
  simp_rw [div_eq_mul_inv,pmfMean_mul_const]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr
  apply (he.trans (add_le_add (add_le_add h₂ h₁) hm')).trans_eq
  unfold energyLoss
  ring

lemma scaled_le (G : Graph n) : scaledEnergy G ≤ n := by
  by_cases h : n = 0
  · simp [scaledEnergy,h]
  unfold scaledEnergy degreeEnergy
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr
  calc
    _ ≤ ∑ _v : Fin n, (n : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro v _
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show currentDegree G v ≤ n from
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    _ = _ := by simp

def energyRemainder (n : ℕ) : ℝ := energyLoss * (1/prefixD n) +
  (n : ℝ) * Real.exp (- (Real.log n)^(4/3 : ℝ))

lemma energyRemainder_tendsto : Tendsto energyRemainder atTop (𝓝 0) := by
  unfold energyRemainder
  simpa only [Real.rpow_one,mul_zero,zero_add] using
    (prefixD_inv_tendsto.const_mul energyLoss).add (prefix_failure_envelope_superpolynomial 1)

theorem total_energy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, pmfMean (terminalLaw n) scaledEnergy ≤
      (1+ε)^4/2 + energyRemainder n := by
  obtain ⟨c,hc,C,hpre⟩ := uniform_prefix_obligation
  filter_upwards [hpre,conditional_energy c C hc hε] with n hp he
  let K := (1+ε)^4/2 + energyLoss * (1/prefixD n)
  have hk : 0 ≤ K := by unfold K energyLoss prefixD; positivity
  rw [terminalLaw_prefix_disintegration,pmfMean_bind]
  calc
    _ ≤ pmfMean (prefixLaw n) (fun G => K + (n : ℝ)*
        (if GoodPrefixGraph n c C G then 0 else 1)) := by
      apply pmfMean_mono
      intro G _
      by_cases h : GoodPrefixGraph n c C G
      · rw [ite_eq_left h,mul_zero,add_zero]
        exact he G h
      · rw [ite_eq_right h,mul_one]
        apply le_trans _ (le_add_of_nonneg_left hk)
        rw [← pmfMean_const (finish G) (n : ℝ)]
        exact pmfMean_mono _ (fun H _ => scaled_le H)
    _ = K + n*prefixFailure n c C := by
      rw [pmfMean_add,pmfMean_const,pmfMean_const_mul]
      rfl
    _ ≤ _ := by
      unfold K energyRemainder
      rw [add_assoc]
      exact add_le_add_right (add_le_add_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) _) _

end
end JSP960
