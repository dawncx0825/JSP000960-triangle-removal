import JSP960.Spectral
import JSP960.TerminalCut

/-! Simultaneous mixing and exclusion of independent sets of positive density. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

def ind (S : Finset (Fin n)) : Vec n := fun i => if i ∈ S then 1 else 0

lemma ind_sum (S : Finset (Fin n)) : ∑ i, ind S i = S.card := by
  simp [ind]

lemma ind_bound (S : Finset (Fin n)) : E (ind S) ≤ n := by
  have h : E (ind S) = S.card := by simp [E,ind,ite_pow]
  rw [h]
  exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)

def discrepancy (G : Graph n) (S U : Finset (Fin n)) :=
  (∑ i ∈ U, residual G (ind S) i) / n

lemma discrepancy_eq (G : Graph n) (hn : 0 < (n : ℝ)) (S U : Finset (Fin n)) :
    discrepancy G S U = (∑ i ∈ U, ∑ j ∈ S, adj G j i) / normalization n -
      sharpConstant * cutFraction S U := by
  have hs (i : Fin n) : T G (ind S) i = (∑ j ∈ S, adj G j i) / Real.sqrt n := by
    unfold T
    simp only [ind,mul_ite,mul_one,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact congrArg (· / Real.sqrt n) (Finset.sum_congr rfl fun j _ => symm G i j)
  simp only [discrepancy,residual,hs,avg,ind_sum,Finset.sum_sub_distrib,
    ← Finset.sum_div,Finset.sum_const,nsmul_eq_mul,s,cutFraction,norm_eq hn]
  field_simp

lemma discrepancy_bound (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hd : gap G ≤ threshold ε) (S U : Finset (Fin n)) :
    |discrepancy G S U| ≤ ε := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ind U) (residual G (ind S))
  have hh := hc.trans (mul_le_mul (ind_bound U)
    (small_operator G hg hn hε hd (ind S) (ind_bound S)) (E_nonneg _) hn.le)
  have hu (x : Vec n) : ∑ i, ind U i * x i = ∑ i ∈ U, x i := by
    simp [ind,ite_mul]
  rw [hu] at hh
  have hs : (discrepancy G S U)^2 ≤ ε^2 := by
    unfold discrepancy
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hn)]
    exact hh.trans_eq (by ring)
  nlinarith only [hs,sq_abs (discrepancy G S U),abs_nonneg (discrepancy G S U),hε]

end
end JSP960.Spectral
open JSP960.Spectral
namespace JSP960

theorem uniform_cut (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun G =>
      ∃ S U : Finset (Fin n), Disjoint S U ∧ ε < cutDeviation S U G)) atTop (𝓝 0) := by
  apply controls _ (threshold_pos hε)
  rintro n hn G hg hd ⟨S,U,hs,h⟩
  have hb := discrepancy_bound G hg hn hε hd S U
  rw [discrepancy_eq G hn,← cut_count G hs] at hb
  exact h.not_ge hb

/-- Relative error for every pair of disjoint sets of positive linear size. -/
theorem linear_cuts (α ε : ℝ) (ha : 0 < α) (he : 0 < ε) :
    Tendsto (fun n => probability n (fun G =>
      ∃ S U : Finset (Fin n), Disjoint S U ∧ α*n ≤ (S.card : ℝ) ∧ α*n ≤ (U.card : ℝ) ∧
        ε*(sharpConstant*cutFraction S U) < cutDeviation S U G)) atTop (𝓝 0) := by
  have hk := sharpConstant_pos
  have ht : 0 < ε*(sharpConstant*(2*α^2)) := by positivity
  apply controls _ (threshold_pos ht)
  rintro n hn G hg hd ⟨S,U,hs,hS,hU,h⟩
  have hb := discrepancy_bound G hg hn ht hd S U
  rw [discrepancy_eq G hn,← cut_count G hs] at hb
  have hf : 2*α^2 ≤ cutFraction S U := by
    unfold cutFraction
    rw [le_div_iff₀ (sq_pos_of_pos hn)]
    linarith only [mul_le_mul hU hS (by positivity) (by positivity)]
  exact h.not_ge (hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf hk.le) he.le))

def Independent {n : ℕ} (G : Graph n) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j ∈ S, ({i,j} : Finset (Fin n)) ∉ G

theorem independent_sublinear (α : ℝ) (ha : 0 < α) :
    Tendsto (fun n => probability n (fun G =>
      ∃ S : Finset (Fin n), Independent G S ∧ α*n ≤ (S.card : ℝ))) atTop (𝓝 0) := by
  have hk := sharpConstant_pos
  have he : 0 < sharpConstant*α^2 := by positivity
  apply controls _ (threshold_pos he)
  rintro n hn G hg hd ⟨S,hi,hS⟩
  have hb := discrepancy_bound G hg hn he hd S S
  have hz : ∑ i ∈ S, ∑ j ∈ S, adj G j i = 0 := by
    apply Finset.sum_eq_zero
    intro i h
    exact Finset.sum_eq_zero (fun j hj => by simp [adj,hi j hj i h])
  rw [discrepancy_eq G hn,hz,zero_div,zero_sub,abs_neg] at hb
  have hf : 2*α^2 ≤ cutFraction S S := by
    unfold cutFraction
    rw [le_div_iff₀ (sq_pos_of_pos hn)]
    linarith only [pow_le_pow_left₀ (by positivity) hS 2]
  linarith only [he,(le_abs_self _).trans hb,mul_le_mul_of_nonneg_left hf hk.le]

end JSP960
