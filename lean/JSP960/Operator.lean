import JSP960.Mixing

/-! A symmetric operator and a sixth-moment inequality by completing squares. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Spectral
noncomputable section
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
def E (x : Vec n) := ∑ i, x i ^ 2
def dot (x y : Vec n) := ∑ i, x i * y i
def T (G : Graph n) (x : Vec n) : Vec n :=
  fun i => (∑ j, adj G i j * x j) / Real.sqrt n
def paths (G : Graph n) (i j : Fin n) : ℝ :=
  ∑ k, ∑ l, adj G i k * adj G k l * adj G l j

lemma symm (G : Graph n) (i j : Fin n) : adj G i j = adj G j i := by
  unfold adj
  rw [Finset.pair_comm]

lemma self_adjoint (G : Graph n) (x y : Vec n) :
    dot (T G x) y = dot x (T G y) := by
  simp only [dot,T,div_mul_eq_mul_div,← mul_div_assoc,← Finset.sum_div,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symm G j i]
  ring

lemma cube (G : Graph n) (x : Vec n) (i : Fin n) :
    T G (T G (T G x)) i = (∑ j, paths G i j * x j) / Real.sqrt n ^ 3 := by
  simp only [T,paths,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum,Finset.sum_mul,
    div_div,← mul_assoc]
  conv => rhs; lhs; rw [Finset.sum_comm]
  simp_rw [show ∀ k : Fin n, (∑ j, ∑ l, adj G i k * adj G k l * adj G l j * x j) =
    ∑ l, ∑ j, adj G i k * adj G k l * adj G l j * x j from fun _ => Finset.sum_comm]
  ring

lemma sq_bound (x y : Vec n) (r : ℝ) :
    2*r*dot x y ≤ E x + r^2*E y := by
  unfold dot E
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (x i - r*y i)]

lemma self_dot (x : Vec n) : dot x x = E x := by simp [dot,E,sq]

lemma power_bound (G : Graph n) (x : Vec n) {r : ℝ} (hr : 0 ≤ r) :
    3*r^2*E (T G x) - 2*r^3*E x ≤ E (T G (T G (T G x))) := by
  have h₁ := sq_bound (T G (T G x)) x r
  have h₂ := sq_bound (T G (T G (T G x))) (T G x) r
  rw [self_adjoint,self_dot] at h₁ h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hr]

def avg (x : Vec n) := (∑ i, x i) / n

lemma avg_spec (hn : 0 < (n : ℝ)) (x : Vec n) :
    (n : ℝ) * avg x = ∑ i, x i := mul_div_cancel₀ _ hn.ne'

lemma variance (hn : 0 < (n : ℝ)) (x : Vec n) :
    E (fun i => x i - avg x) + n * (avg x)^2 = E x := by
  simp only [E,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ← avg_spec hn x]
  ring

lemma E_nonneg (x : Vec n) : 0 ≤ E x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bessel (hn : 0 < (n : ℝ)) (x y : Vec n) (hy : ∑ i, y i = 0) (he : E y ≤ n) :
    (∑ i, x i)^2 + (∑ i, x i * y i)^2 ≤ n * E x := by
  let z := fun i => x i - avg x
  have h : (∑ i, z i * y i)^2 ≤ E z * E y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z y
  have hh := h.trans (mul_le_mul_of_nonneg_left he (E_nonneg _))
  simp only [z,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hy,mul_zero,sub_zero] at hh
  rw [← avg_spec hn x,← variance hn x]
  linarith only [hh]

end
end JSP960.Spectral
