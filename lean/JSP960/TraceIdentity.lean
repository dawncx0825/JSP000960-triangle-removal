import JSP960.TraceUpper
import JSP960.Operator

/-! A pair of three-step walks with common endpoints is a six-step closed walk. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

open Six

abbrev Tuple (n : ℕ) := Fin n × Fin n × Fin n × Fin n × Fin n × Fin n

def perm (n : ℕ) : Tuple n ≃ Word n where
  toFun := fun (i,j,k,l,u,v) => ![i,k,l,j,v,u]
  invFun := fun x => (x 0,x 3,x 1,x 2,x 5,x 4)
  left_inv := by rintro ⟨i,j,k,l,u,v⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

lemma weight (G : Graph n) (i j k l u v : Fin n) :
    adj G i k * adj G k l * adj G l j * (adj G i u * adj G u v * adj G v j) =
    if Walk G (perm n (i,j,k,l,u,v)) then (1:ℝ) else 0 := by
  have h : Walk G (perm n (i,j,k,l,u,v)) ↔
      {i,k} ∈ G ∧ {k,l} ∈ G ∧ {l,j} ∈ G ∧ {i,u} ∈ G ∧ {u,v} ∈ G ∧ {v,j} ∈ G := by
    rw [Finset.pair_comm i u,Finset.pair_comm u v,Finset.pair_comm v j]
    constructor
    · intro hx
      exact ⟨hx 0,hx 1,hx 2,hx 5,hx 4,hx 3⟩
    · rintro ⟨a,b,c,d,e,f⟩ t
      fin_cases t
      · exact a
      · exact b
      · exact c
      · exact f
      · exact e
      · exact d
  simp only [adj,mul_ite,mul_zero,mul_one,← ite_and,h,
    and_assoc,and_left_comm,and_comm]

lemma trace_eq (G : Graph n) : ∑ i, ∑ j, (paths G i j)^2 = traceSix G := by
  unfold traceSix walks
  rw [← Finset.sum_boole,← Equiv.sum_comp (perm n)]
  simp only [paths,sq,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
  iterate 6
    apply Finset.sum_congr rfl
    intro _ _
  rw [mul_comm]
  exact weight _ _ _ _ _ _ _

lemma trace_controls (G : Graph n) (hn : 0 < (n : ℝ)) (y : Vec n)
    (hy : ∑ i, y i = 0) (he : E y ≤ n) :
    E (T G (T G (T G 1))) + E (T G (T G (T G y))) ≤ n * scaledTrace G := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => bessel hn (paths G i) y hy he)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,E,trace_eq] at hh
  simp only [E,cube,Pi.one_apply,mul_one,div_pow,← Finset.sum_div,← add_div,
    show (Real.sqrt n ^ 3)^2 = (n:ℝ)^3 by rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hn.le],
    scaledTrace,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by positivity)

end
end JSP960.Spectral
