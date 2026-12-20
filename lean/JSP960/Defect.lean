import JSP960.TraceIdentity
import JSP960.DegreeVariance

/-! The tangent line to the sixth moment controls both the constant
direction and the entire orthogonal complement. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

open Six

def s := 2*sharpConstant
lemma s_pos : 0 < s := mul_pos (by norm_num) sharpConstant_pos
lemma s_sq : s^2 = 1/2 := by unfold s; linarith only [constant_identity]
lemma s_six : s^6 = 1/8 := by change s^(2*3) = _; rw [pow_mul,s_sq]; norm_num

def base (G : Graph n) := 12*s^5*normalizedLeave n G - 5*s^6
def gap (G : Graph n) := scaledTrace G - base G

lemma norm_eq (hn : 0 < (n : ℝ)) : normalization n = n * Real.sqrt n := by
  unfold normalization
  rw [Real.sqrt_eq_rpow,show (3/2 : ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hn,Real.rpow_one]

lemma first (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ)) :
    dot (T G 1) 1 = n * (2*normalizedLeave n G) := by
  have hsum : (∑ v, (currentDegree G v : ℝ)) = 2*(G.card : ℝ) := by
    simp_rw [currentDegree_eq_edgeFamilyDegree G hg]
    exact_mod_cast sum_edgeFamilyDegree G (fun _ he => mem_completeGraph.mp (hg he))
  simp only [dot,T,Pi.one_apply,mul_one,adj_row,← Finset.sum_div,hsum,normalizedLeave,norm_eq hn]
  field_simp

lemma E_one : E (1 : Vec n) = (n : ℝ) := by simp [E]

lemma lower (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ)) :
    n * base G + 3*s^4*(n*degreeMSE G) ≤ E (T G (T G (T G 1))) := by
  have h₁ : n * degreeMSE G = E (T G 1) - 2*s*dot (T G 1) 1 + s^2*n := by
    unfold degreeMSE
    rw [mul_div_cancel₀ _ hn.ne']
    have hpt (i : Fin n) : degreeError G i = T G 1 i - s := by
      simp [degreeError,T,s,adj_row]
    simp only [hpt,E,dot,Pi.one_apply,mul_one,sub_sq,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [h₁,first G hg hn]
  have h := power_bound G 1 (sq_nonneg s)
  rw [E_one] at h
  unfold base
  linarith only [h]

lemma gap_controls (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ))
    (y : Vec n) (hy : ∑ i, y i = 0) (he : E y ≤ n) :
    3*s^4*(n*degreeMSE G) + E (T G (T G (T G y))) ≤ n * gap G := by
  unfold gap
  linarith only [lower G hg hn,trace_controls G hn y hy he]

lemma gap_nonneg (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ)) :
    0 ≤ gap G := by
  have hh := gap_controls G hg hn 0 (by simp) (by simp [E])
  have ht := degreeMSE_nonneg G
  exact nonneg_of_mul_nonneg_right
    ((add_nonneg (by positivity) (E_nonneg _)).trans hh) hn

end
end JSP960.Spectral
