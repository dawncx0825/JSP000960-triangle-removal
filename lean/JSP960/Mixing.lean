import OAI.Combinatorics.TriangleRemoval.Main

/-! A deterministic mixing bound for the good prefix. We center each row of
the adjacency matrix and control its Gram matrix by the codegree estimates. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

def adj (G : Graph n) (u v : Fin n) : ℝ := if {u,v} ∈ G then 1 else 0

def center (G : Graph n) (u v : Fin n) : ℝ := adj G u v - prefixDensity n

lemma adj_row (G : Graph n) (u : Fin n) :
    ∑ v, adj G u v = (currentDegree G u : ℝ) := by
  simp [adj,currentDegree,neighbors]

lemma adj_gram (G : Graph n) (u v : Fin n) :
    ∑ w, adj G u w * adj G v w = (currentCodegree G u v : ℝ) := by
  have hh (w : Fin n) : adj G u w * adj G v w =
      if {u,w} ∈ G ∧ {v,w} ∈ G then (1 : ℝ) else 0 := by
    unfold adj
    by_cases hu : {u,w} ∈ G <;> simp [hu]
  simp [hh,currentCodegree,commonNeighbors]

lemma center_gram (G : Graph n) (u v : Fin n) :
    ∑ w, center G u w * center G v w =
      ((currentCodegree G u v : ℝ) - prefixD n) -
      ((currentDegree G u : ℝ) - n*prefixDensity n)*prefixDensity n -
      ((currentDegree G v : ℝ) - n*prefixDensity n)*prefixDensity n := by
  unfold center
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,adj_gram,adj_row,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,prefixD]
  ring

lemma gram_bound {c C : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (hp : 0 < prefixDensity n) (u v : Fin n) :
    ∑ w, center G u w * center G v w ≤
      3 * (n : ℝ)^(-c) * prefixD n + (if u = v then (n : ℝ) else 0) := by
  have row (x : Fin n) :
      -(n : ℝ)^(-c) * prefixD n ≤
        ((currentDegree G x : ℝ) - n*prefixDensity n)*prefixDensity n := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp (hg.2.2.1 x)).1 hp.le
    unfold prefixD
    linarith only [h]
  have codeg : (currentCodegree G u v : ℝ) - prefixD n ≤
      (n : ℝ)^(-c)*prefixD n + (if u = v then (n : ℝ) else 0) := by
    split
    · have h : (currentCodegree G u v : ℝ) ≤ n := by
        exact_mod_cast (show currentCodegree G u v ≤ n from
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      have hd : 0 ≤ prefixD n := by unfold prefixD; positivity
      linarith [show 0 ≤ (n : ℝ)^(-c)*prefixD n by positivity]
    · rename_i huv
      rw [add_zero]
      exact (abs_le.mp (hg.2.2.2.1 u v huv)).2
  rw [center_gram]
  linarith only [row u,row v,codeg]

lemma column_energy {c C : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (hp : 0 < prefixDensity n) (S : Finset (Fin n)) :
    ∑ w, (∑ u ∈ S, center G u w)^2 ≤
      (n : ℝ)^2 * (3 * (n : ℝ)^(-c) * prefixD n + 1) := by
  let a := 3 * (n : ℝ)^(-c) * prefixD n
  have ha : 0 ≤ a := by unfold a prefixD; positivity
  have hs : (S.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  calc
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w, center G u w * center G v w := by
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, (a + (if u = v then (n : ℝ) else 0)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => gram_bound hg hp u v
    _ = ∑ _u ∈ S, ((S.card : ℝ)*a + n) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp [Finset.sum_add_distrib,hu]
    _ = (S.card : ℝ) * ((S.card : ℝ)*a + n) := by simp [mul_add]
    _ ≤ (n : ℝ)*((n : ℝ)*a+n) :=
      mul_le_mul hs (add_le_add_left (mul_le_mul_of_nonneg_right hs ha) _)
        (by positivity) (by positivity)
    _ = _ := by unfold a; ring

end
end JSP960
