import JSP960.DegreeVariance
import JSP960.Mixing

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

/-- All vertex sets, including sets chosen after observing the terminal graph. -/
def volumeError (G : Graph n) (S : Finset (Fin n)) : ℝ :=
  (∑ u ∈ S, degreeError G u) / n

lemma volume_bound (G : Graph n) (S : Finset (Fin n)) :
    (volumeError G S)^2 ≤ degreeMSE G := by
  by_cases h : n = 0
  · simp [volumeError,degreeMSE,h]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (degreeError G)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have ht : (S.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hd : (∑ u ∈ S, (degreeError G u)^2) ≤ ∑ u, (degreeError G u)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold volumeError degreeMSE
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr
  apply (hc.trans (mul_le_mul ht hd (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg n))).trans_eq
  field_simp

theorem uniform_volume (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun G =>
      ∃ S : Finset (Fin n), ε < |volumeError G S|)) atTop (𝓝 0) := by
  apply mse_controls _ (sq_pos_of_pos hε)
  rintro n _ G _ ⟨S,hS⟩
  exact (pow_le_pow_left₀ hε.le hS.le 2).trans
    ((sq_abs _).le.trans (volume_bound G S))

def codegreeMean (G : Graph n) : ℝ :=
  (∑ u, ∑ v, (currentCodegree G u v : ℝ)) / (n : ℝ)^2

lemma codegree_energy (G : Graph n) : codegreeMean G = scaledEnergy G := by
  unfold codegreeMean scaledEnergy degreeEnergy
  congr 1
  simp_rw [← adj_gram]
  calc
    _ = ∑ w, ∑ u, ∑ v, adj G u w * adj G v w := by
      rw [Finset.sum_comm (f := fun w u => ∑ v, adj G u w * adj G v w)]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have hs (u : Fin n) : adj G u w = adj G w u := by
        unfold adj
        rw [Finset.pair_comm u w]
      simp_rw [hs,← Finset.mul_sum,← Finset.sum_mul,adj_row,sq]

lemma energy_error (hn : 0 < n) (G : Graph n) :
    |codegreeMean G - 1/2| ≤ degreeMSE G + 4*sharpConstant*|volumeError G Finset.univ| := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have id (v : Fin n) :
      (currentDegree G v : ℝ)^2 / n =
        degreeError G v ^ 2 + 4*sharpConstant*degreeError G v + 4*sharpConstant^2 := by
    have hh := Real.sq_sqrt hn'.le
    calc
      _ = ((currentDegree G v : ℝ) / Real.sqrt n)^2 := by rw [div_pow,hh]
      _ = _ := by unfold degreeError; ring
  have he : codegreeMean G - 1/2 = degreeMSE G + 4*sharpConstant*volumeError G Finset.univ := by
    rw [codegree_energy,scaledEnergy,degreeEnergy,sq,← div_div,Finset.sum_div]
    simp only [id,constant_identity,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    unfold degreeMSE volumeError
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans_eq
  rw [abs_of_nonneg (degreeMSE_nonneg G),abs_mul,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) sharpConstant_pos)]

/-- The empirical mean over ordered pairs sampled with replacement. -/
theorem codegree_mean_limit (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun G =>
      ε < |codegreeMean G - 1/2|)) atTop (𝓝 0) := by
  have hk := sharpConstant_pos
  let t := ε / (8*sharpConstant)
  have ht : 0 < t := by unfold t; positivity
  apply mse_controls _ (show 0 < min (ε/2) (t^2) by positivity)
  intro n hn G _ h
  by_contra! hx
  have hm := lt_of_lt_of_le hx (min_le_left _ _)
  have hv := abs_lt_of_sq_lt_sq ((volume_bound G Finset.univ).trans_lt
    (lt_of_lt_of_le hx (min_le_right _ _))) ht.le
  have ht' : 4*sharpConstant*t = ε/2 := by unfold t; field_simp; norm_num
  linarith only [h,energy_error hn G,hm,ht',mul_lt_mul_of_pos_left hv hk]

end
end JSP960
