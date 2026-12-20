import JSP960.Walks

/-! Upper bound on the normalized sixth trace averaged over the terminal law. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}

def scaledTrace (G : Graph n) := traceSix G / (n : ℝ)^3

lemma crude (G : Graph n) : scaledTrace G ≤ (n : ℝ)^3 := by
  by_cases h : n = 0
  · simp [scaledTrace,h]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^3)).mpr
  unfold traceSix
  apply (Nat.cast_le.mpr (Finset.card_le_univ (walks G))).trans_eq
  simp [Word,← pow_add]

lemma exception_scale (hp : 0 < prefixDensity n) (hd : 1 ≤ prefixD n)
    (hs : prefixDensity n * prefixD n^4 ≤ 1) :
    6*((n : ℝ)*(2*((n : ℝ)*prefixDensity n))^3*(1+2*prefixD n)^2) ≤
      (n : ℝ)^3 * (432*(1/prefixD n)) := by
  have hd' := zero_lt_one.trans_le hd
  have hh : prefixDensity n * prefixD n^3 ≤ 1/prefixD n := by
    rw [le_div_iff₀ hd',mul_assoc,← pow_succ]
    exact hs
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*prefixD n)
    (by linarith : 1+2*prefixD n ≤ 3*prefixD n) 2
  calc
    _ ≤ 6*((n : ℝ)*(2*((n : ℝ)*prefixDensity n))^3*(3*prefixD n)^2) := by gcongr
    _ = (n : ℝ)^3*(432*(prefixDensity n*prefixD n^3)) := by unfold prefixD; ring
    _ ≤ _ := by gcongr

def target (ε : ℝ) : ℝ := (ε+(1+ε)^4)/8

lemma trace_conditional (c C : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
      pmfMean (finish G) scaledTrace ≤ target ε + 432*(1/prefixD n) := by
  filter_upwards [clean_upper c C hc hε,prefixTemplateFactor_mixed_gain 0 4 (by norm_num),
    prefix_scales_eventually_pos,eventually_ge_atTop (1 : ℕ)] with n hu hs hp hn
  intro G hg
  have hh : (n : ℝ)^(-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hc.le)
  have h₁ := good_caps hg hh hp.1
  simp only [prefixTemplateFactor,Real.rpow_zero,one_mul] at hs
  have hp' := hp.1
  have hd : 0 ≤ prefixD n := zero_le_one.trans hp.2
  have h₂ := (exceptions_bound (by positivity) (by positivity) h₁ hg.1).trans
    (exception_scale hp.1 hp.2 hs)
  have h₃ := hu G hg (copies G) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have h := (mean_walks G hg.1).trans (add_le_add h₂ h₃)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold scaledTrace
  simp_rw [div_eq_mul_inv,pmfMean_mul_const]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^3)).mpr
  apply h.trans_eq
  unfold target
  ring

def loss (n : ℕ) : ℝ := 432*(1/prefixD n) +
  (n : ℝ)^3*Real.exp (- (Real.log n)^(4/3 : ℝ))

lemma loss_zero : Tendsto loss atTop (𝓝 0) := by
  have ht := prefix_failure_envelope_superpolynomial (3 : ℕ)
  simp only [Real.rpow_natCast] at ht
  unfold loss
  simpa only [mul_zero,zero_add] using (prefixD_inv_tendsto.const_mul 432).add ht

lemma trace_total {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, pmfMean (terminalLaw n) scaledTrace ≤ target ε + loss n := by
  obtain ⟨c,hc,C,hpre⟩ := uniform_prefix_obligation
  filter_upwards [hpre,trace_conditional c C hc hε] with n hp he
  let K := target ε + 432*(1/prefixD n)
  have hk : 0 ≤ K := by unfold K target prefixD; positivity
  rw [terminalLaw_prefix_disintegration,pmfMean_bind]
  calc
    _ ≤ pmfMean (prefixLaw n) (fun G => K + (n : ℝ)^3*
        (if GoodPrefixGraph n c C G then 0 else 1)) := by
      apply pmfMean_mono
      intro G _
      by_cases h : GoodPrefixGraph n c C G
      · rw [ite_eq_left h,mul_zero,add_zero]
        exact he G h
      · rw [ite_eq_right h,mul_one]
        apply le_trans _ (le_add_of_nonneg_left hk)
        rw [← pmfMean_const (finish G) ((n : ℝ)^3)]
        exact pmfMean_mono _ (fun H _ => crude H)
    _ = K + (n : ℝ)^3*prefixFailure n c C := by
      rw [pmfMean_add,pmfMean_const,pmfMean_const_mul]
      rfl
    _ ≤ _ := by
      unfold K loss
      rw [add_assoc]
      exact add_le_add_right (add_le_add_right
        (mul_le_mul_of_nonneg_left hp (by positivity)) _) _

theorem trace_upper {b : ℝ} (hb : 1/8 < b) :
    ∀ᶠ n : ℕ in atTop, expectation n scaledTrace < b := by
  have ht : Tendsto target (𝓝[>] 0) (𝓝 (1/8)) := by
    have hc : Continuous target := by unfold target; fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [show target 0 = 1/8 by norm_num [target]] at ht
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h⟩ := (hpos.and (ht.eventually_lt_const hb)).exists
  filter_upwards [trace_total hε,(loss_zero.const_add (target ε)).eventually_lt_const
    (show target ε + 0 < b by simpa)] with n he hl
  exact he.trans_lt hl

end
end JSP960.Six
