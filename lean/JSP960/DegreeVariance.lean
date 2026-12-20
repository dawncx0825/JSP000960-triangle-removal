import JSP960.EnergyLimit

/-! The normalized degree of a typical vertex has vanishing mean-square
error. No joint choice of the processes across different n is required. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

def degreeError (G : Graph n) (u : Fin n) : ℝ :=
  (currentDegree G u : ℝ) / Real.sqrt n - 2*sharpConstant

def degreeMSE (G : Graph n) : ℝ :=
  (∑ u, (degreeError G u)^2) / n

lemma degreeMSE_nonneg (G : Graph n) : 0 ≤ degreeMSE G := by
  unfold degreeMSE
  positivity

lemma degreeMSE_identity (hn : 0 < n) (G : Graph n) (hg : G ⊆ completeGraph n) :
    degreeMSE G = scaledEnergy G - 8*sharpConstant*normalizedLeave n G +
      4*sharpConstant^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ v, (currentDegree G v : ℝ)) = 2*(G.card : ℝ) := by
    simp_rw [currentDegree_eq_edgeFamilyDegree G hg]
    exact_mod_cast sum_edgeFamilyDegree G (fun _ he => mem_completeGraph.mp (hg he))
  have hnorm : normalization n = n * Real.sqrt n := by
    unfold normalization
    rw [Real.sqrt_eq_rpow,show (3/2 : ℝ) = 1+1/2 by norm_num,
      Real.rpow_add hn',Real.rpow_one]
  have hpt (v : Fin n) : (degreeError G v)^2 =
      (currentDegree G v : ℝ)^2 * (n : ℝ)⁻¹ -
      (currentDegree G v : ℝ) * (4*sharpConstant/Real.sqrt n) +
      4*sharpConstant^2 := by
    unfold degreeError
    rw [sub_sq,div_pow,Real.sq_sqrt hn'.le]
    ring
  unfold degreeMSE scaledEnergy degreeEnergy normalizedLeave
  simp_rw [hpt,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsum,hnorm]
  field_simp
  ring

lemma mse_expectation (hn : 0 < n) :
    expectation n degreeMSE = pmfMean (terminalLaw n) scaledEnergy -
      8*sharpConstant*(expectation n (fun G => (G.card : ℝ))/normalization n) +
      4*sharpConstant^2 := by
  have he := pmfMean_congr (terminalLaw n) (f := degreeMSE)
    (g := fun G => scaledEnergy G - 8*sharpConstant*normalizedLeave n G + 4*sharpConstant^2)
    (fun G h => degreeMSE_identity hn G (terminal_support_subset h))
  change pmfMean (terminalLaw n) degreeMSE = _
  rw [he,pmfMean_add,pmfMean_sub,pmfMean_const_mul,pmfMean_const]
  unfold normalizedLeave
  simp_rw [div_eq_mul_inv,pmfMean_mul_const]
  rfl

lemma constant_identity : 4*sharpConstant^2 = 1/2 := by
  unfold sharpConstant
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem degree_mse_tendsto : Tendsto (fun n => expectation n degreeMSE) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le
      (pmfMean_nonneg (terminalLaw n) (fun G _ => degreeMSE_nonneg G)))
  · intro b hb
    have ht : Tendsto (fun ε : ℝ => (1+ε)^4/2 - 1/2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => (1+ε)^4/2 - 1/2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε,hε,hb'⟩ := (hpos.and (ht.eventually_lt_const hb)).exists
    have he := (((energyRemainder_tendsto.const_add ((1+ε)^4/2)).sub
      (sharp_terminal_leave_expectation.const_mul (8*sharpConstant))).add_const (4*sharpConstant^2))
    have hl : (1+ε)^4/2 + 0 - 8*sharpConstant*sharpConstant + 4*sharpConstant^2 < b := by
      linarith only [hb',constant_identity]
    filter_upwards [he.eventually_lt_const hl,total_energy (show 0 < ε from hε),
      eventually_gt_atTop (0 : ℕ)] with n hlim hen hn
    rw [mse_expectation hn]
    exact lt_of_le_of_lt (add_le_add_left (sub_le_sub hen le_rfl) _) hlim

/-- A deterministic bound on the proportion of atypical vertices. -/
def atypical (G : Graph n) (ε : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun u => ε < |degreeError G u|

lemma frequency_bound (G : Graph n) {ε : ℝ} (hε : 0 < ε) :
    ((atypical G ε).card : ℝ) / n * ε^2 ≤ degreeMSE G := by
  unfold degreeMSE
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  calc
    _ = ∑ _u ∈ atypical G ε, ε^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ atypical G ε, degreeError G u ^ 2 := by
      apply Finset.sum_le_sum
      intro u hu
      have h := (Finset.mem_filter.mp hu).2
      exact (pow_le_pow_left₀ hε.le h.le 2).trans_eq (sq_abs _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

theorem mse_controls (A : ∀ n, Graph n → Prop) {b : ℝ} (hb : 0 < b)
    (h : ∀ n, 0 < n → ∀ G : Graph n, G ∈ (terminalLaw n).support →
      A n G → b ≤ degreeMSE G) :
    Tendsto (fun n => probability n (A n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => expectation n degreeMSE / b) atTop (𝓝 0) := by
    simpa using degree_mse_tendsto.div_const b
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards with n
    apply pmfMean_nonneg (terminalLaw n)
    intro G _
    split <;> norm_num
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (le_div_iff₀ hb).mpr
    change pmfMean (terminalLaw n) (fun G => if A n G then (1 : ℝ) else 0)*b ≤
      pmfMean (terminalLaw n) degreeMSE
    rw [← pmfMean_mul_const]
    apply pmfMean_mono
    intro G hG
    by_cases ha : A n G
    · rw [ite_eq_left ha,one_mul]
      exact h n hn G hG ha
    · rw [ite_eq_right ha,zero_mul]
      exact degreeMSE_nonneg G

/-- For each fixed tolerance, the exceptional fraction tends to zero in probability. -/
theorem typical_degree (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun n => probability n (fun G =>
      δ < ((atypical G ε).card : ℝ) / n)) atTop (𝓝 0) := by
  apply mse_controls _ (show 0 < δ*ε^2 by positivity)
  intro n _ G _ h
  exact (mul_le_mul_of_nonneg_right h.le (sq_nonneg _)).trans (frequency_bound G hε)

end
end JSP960
