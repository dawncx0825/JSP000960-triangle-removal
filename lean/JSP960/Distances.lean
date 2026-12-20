import JSP960.WalkVariance
import JSP960.PrefixStructure

/-! Typical ordered pairs are at graph distance two or three. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960
noncomputable section
variable {n : ℕ}
open Spectral

def twoSteps (G : Graph n) (i j : Fin n) :=
  ∃ k, {i,k} ∈ G ∧ {k,j} ∈ G

def threeSteps (G : Graph n) (i j : Fin n) :=
  ∃ k l, {i,k} ∈ G ∧ {k,l} ∈ G ∧ {l,j} ∈ G

def distanceTwo (G : Graph n) (i j : Fin n) :=
  i ≠ j ∧ {i,j} ∉ G ∧ twoSteps G i j

def distanceThree (G : Graph n) (i j : Fin n) :=
  i ≠ j ∧ {i,j} ∉ G ∧ ¬ twoSteps G i j ∧ threeSteps G i j

lemma two_iff (G : Graph n) (i j : Fin n) : twoSteps G i j ↔ 0 < currentCodegree G i j := by
  simp [currentCodegree,commonNeighbors,twoSteps,Finset.card_pos,Finset.Nonempty,
    Finset.pair_comm j]

def missed (G : Graph n) (i j : Fin n) : ℝ :=
  if distanceTwo G i j ∨ distanceThree G i j then 0 else 1

def missedFraction (G : Graph n) := (∑ i, ∑ j, missed G i j)/(n:ℝ)^2

lemma missed_le (G : Graph n) (i j : Fin n) (hn : 0 < (n : ℝ)) :
    missed G i j ≤ (if i = j then (1:ℝ) else 0) + adj G i j +
      (8*(n:ℝ)^2)*(walkEntry G i j - s^3/n)^2 := by
  have ha : 0 ≤ adj G i j := by unfold adj; split <;> norm_num
  have hw : 0 ≤ (8*(n:ℝ)^2)*(walkEntry G i j - s^3/n)^2 := by positivity
  unfold missed
  split
  · split <;> linarith
  next h =>
    by_cases e : i = j
    · rw [ite_eq_left e]; linarith
    rw [ite_eq_right e,zero_add]
    by_cases f : {i,j} ∈ G
    · rw [adj,ite_eq_left f]; linarith
    have ht : ¬ threeSteps G i j := by
      intro hw'
      by_cases g : twoSteps G i j
      · exact h (Or.inl ⟨e,f,g⟩)
      · exact h (Or.inr ⟨e,f,g,hw'⟩)
    have hz : paths G i j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro l _
      have hh : ¬ ({i,k} ∈ G ∧ {k,l} ∈ G ∧ {l,j} ∈ G) := fun a => ht ⟨k,l,a⟩
      unfold adj
      split_ifs <;> first | norm_num1; done | exact (hh (by exact ⟨by assumption,by assumption,by assumption⟩)).elim
    rw [walkEntry,hz,zero_div,zero_sub,neg_sq,div_pow,← pow_mul]
    norm_num [s_six]
    field_simp
    nlinarith only [mul_nonneg ha (sq_nonneg (n:ℝ)),ha]

lemma missed_bound (G : Graph n) (hg : LocalCaps n G) (hn : 0 < (n : ℝ)) :
    missedFraction G ≤ 1/(n:ℝ) + 2*prefixDensity n + 8*walkError G := by
  unfold missedFraction
  rw [div_le_iff₀ (sq_pos_of_pos hn)]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => missed_le G i j hn))).trans
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,adj_row,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hg.2.1 i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold walkError
  rw [add_mul,add_mul,one_div,inv_mul_eq_div, show (n:ℝ)^2/n=n by field_simp]
  linarith only [h]

theorem typical_distance (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun G => ε < missedFraction G)) atTop (𝓝 0) := by
  have hl := localCaps_superpolynomial 0
  simp only [Real.rpow_zero,one_mul] at hl
  have hw := walk_concentration (ε/16) (by positivity)
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)+2*(1/prefixD n)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (prefixD_inv_tendsto.const_mul 2)
  refine squeeze_zero' ?_ ?_ (show Tendsto _ _ (𝓝 (0:ℝ)) by
    simpa only [add_zero] using hl.add hw)
  · filter_upwards with n
    apply pmfMean_nonneg (terminalLaw n)
    intro G _
    split <;> norm_num
  · filter_upwards [ht.eventually_lt_const (show 0 < ε/2 by positivity),
      prefixTemplateFactor_mixed_gain 0 1 (by norm_num),prefix_scales_eventually_pos,
      eventually_gt_atTop (0 : ℕ)] with n he hp hd hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [prefixTemplateFactor,Real.rpow_zero,one_mul,pow_one] at hp
    have hρ := (le_div_iff₀ (zero_lt_one.trans_le hd.2)).mpr hp
    unfold probability
    change pmfMean (terminalLaw n) _ ≤ pmfMean (terminalLaw n) _ + pmfMean (terminalLaw n) _
    rw [← pmfMean_add]
    apply pmfMean_mono
    intro G _
    by_cases hg : LocalCaps n G
    · have hm := missed_bound G hg hn'
      split_ifs <;> first | norm_num1; done | contradiction | linarith
    · split_ifs <;> norm_num

end
end JSP960
