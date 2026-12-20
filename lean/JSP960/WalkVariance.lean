import JSP960.GapLimit

/-! Three-step walk counts concentrate in mean square over ordered pairs.
The proof uses the same sixth-moment defect as the operator estimate. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

open Six

lemma tangent_aux (a b : Vec n) :
    n*s^6 - 2*s^3*(∑ i, a i) + 12*s^5*dot b 1 - 10*n*s^6 +
      4*s^2*(dot a b - 2*s^2*E b + s^4*n) ≤ E a := by
  have h (i : Fin n) :
      s^6 - 2*s^3*a i + 12*s^5*b i - 10*s^6 +
        4*s^2*(a i*b i - 2*s^2*(b i)^2 + s^4) ≤ (a i)^2 := by
    linarith only [sq_nonneg (a i - 2*s^2*b i + s^3),sq_nonneg (2*s^2*(b i-s))]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
  simp only [dot,Pi.one_apply,mul_one,E]
  linarith only [ht]

lemma sum_lower (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ)) :
    n*s^6 - 2*s^3*(∑ i, T G (T G (T G 1)) i) + 2*n*base G ≤ n*scaledTrace G := by
  have ha := tangent_aux (T G (T G (T G 1))) (T G 1)
  rw [first G hg hn,self_adjoint G (T G (T G 1)) (T G 1),self_dot] at ha
  have h := sq_bound (T G (T G 1)) 1 (s^2)
  rw [self_adjoint,self_dot,E_one] at h
  have ht := trace_controls G hn 0 (by simp) (by simp [E])
  unfold base
  linarith only [ha,mul_le_mul_of_nonneg_left h (sq_nonneg s),ht,
    E_nonneg (T G (T G (T G 0)))]

def walkEntry (G : Graph n) (i j : Fin n) := paths G i j / Real.sqrt n ^ 3

def walkError (G : Graph n) := ∑ i, ∑ j, (walkEntry G i j - s^3/n)^2

lemma walk_identity (G : Graph n) (hn : 0 < (n : ℝ)) :
    walkError G = scaledTrace G - 2*s^3/n*(∑ i, T G (T G (T G 1)) i) + s^6 := by
  have ht : ∑ i, ∑ j, walkEntry G i j ^ 2 = scaledTrace G := by
    simp only [walkEntry,div_pow,← Finset.sum_div,trace_eq,
      show (Real.sqrt n ^ 3)^2 = (n:ℝ)^3 by rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hn.le],
      scaledTrace]
  have hc (i : Fin n) : T G (T G (T G 1)) i = ∑ j, walkEntry G i j := by
    simp [cube,walkEntry,Finset.sum_div]
  simp only [walkError,hc,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,ht]
  field_simp

lemma walk_bound (G : Graph n) (hg : G ⊆ completeGraph n) (hn : 0 < (n : ℝ)) :
    walkError G ≤ 2*gap G := by
  rw [walk_identity G hn]
  apply le_of_mul_le_mul_left _ hn
  unfold gap
  field_simp
  linarith only [sum_lower G hg hn]

theorem walk_concentration (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun G => ε < walkError G)) atTop (𝓝 0) := by
  apply controls _ (show 0 < ε/2 by positivity)
  intro n hn G hg hd
  exact not_lt_of_ge (by linarith only [walk_bound G hg hn,hd])

end
end JSP960.Spectral
