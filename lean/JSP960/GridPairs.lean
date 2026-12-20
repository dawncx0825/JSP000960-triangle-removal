import JSP960.PairReduction


/-! Reducing multi-edge grid collision to two-edge grid collisions. -/
open Filter OAI.SharpTerminalLeave OAI.SharpTerminalLeave.ExposureTree
open scoped Classical Topology
namespace JSP960
noncomputable section
variable {I K : Type} [Fintype K] [DecidableEq K] [DecidableEq I]

lemma collision_event (H : K → Finset I) (E : Finset I) (p : Option K) (j : ℕ) :
    gridCollision H E p j =
      pmfMean (productPMF (gridPriorities (τ := K) (j+1)))
        (fun ω => if ¬ Safe ω (gridQueryDepth H (j+1) (j+1) (j+1) E p) ∅ then 1 else 0) := by
  rw [gridCollision,flag_law,trueProbability_map]
  simp only [decide_eq_true_eq]
  rfl

/-- A union bound at a common finite grid size. This avoids exchanging a
liminf with a sum in the direction that would be needed for separate grids. -/
theorem grid_cover_bound {A : Type} [Fintype A] (H : K → Finset I)
    (E : Finset I) (p : Option K) (B : A → Finset I)
    (hsub : ∀ i, B i ⊆ E)
    (hc : ∀ e ∈ E, ∀ f ∈ E, ∃ i, e ∈ B i ∧ f ∈ B i)
    (hsep : (QueryCall.mk [] E p).Separated H) (j : ℕ) :
    gridCollision H E p j ≤
      (Fintype.card K : ℝ)^2 / (j+1 : ℕ) +
        ∑ i, gridCollision H (B i) p j := by
  let P := productPMF (gridPriorities (τ := K) (j+1))
  let bad := fun (ω : K → Fin (j+1)) (S : Finset I) =>
    ¬ Safe ω (gridQueryDepth H (j+1) (j+1) (j+1) S p) ∅
  have ht : pmfMean P (fun ω => if ¬ Function.Injective ω then 1 else 0) ≤
      (Fintype.card K : ℝ)^2 / (j+1 : ℕ) := by
    have h := grid_table_ties_bound (K := K) (j+1)
    rw [trueProbability_map] at h
    simp only [decide_eq_true_eq] at h
    exact h
  apply le_trans _ (add_le_add_left ht _)
  simp_rw [collision_event]
  have swap {α β : Type} [Fintype α] (μ : PMF α) (S : Finset β) (f : β → α → ℝ) :
      (∑ a ∈ S, pmfMean μ (f a)) = pmfMean μ (fun ω => ∑ a ∈ S, f a ω) := by
    simp only [pmfMean,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [swap]
  rw [← pmfMean_add]
  apply pmfMean_mono
  intro ω _
  change (if bad ω E then (1 : ℝ) else 0) ≤ (if ¬ Function.Injective ω then 1 else 0) +
    ∑ i, if bad ω (B i) then 1 else 0
  have hn (i : A) : (0 : ℝ) ≤ if bad ω (B i) then 1 else 0 := by split <;> norm_num
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hn i
  by_cases hb : bad ω E
  · rw [ite_eq_left hb]
    by_cases hi : Function.Injective ω
    · rw [ite_eq_right (not_not.mpr hi),zero_add]
      have hx : ∃ i, bad ω (B i) := by
        by_contra! h
        exact hb (safe_of_cover H ω j (j+1) E p B hsub hc hi hsep
          (fun i => not_not.mp (h i)))
      obtain ⟨i,hbad⟩ := hx
      have h₁ := Finset.single_le_sum (fun x _ => hn x) (Finset.mem_univ i)
      rw [ite_eq_left hbad] at h₁
      exact h₁
    · rw [ite_eq_left hi]
      exact le_add_of_nonneg_right hs
  · rw [ite_eq_right hb]
    exact add_nonneg (by split <;> norm_num) hs

/-- A union bound at a common finite grid size. This avoids exchanging a
liminf with a sum in the direction that would be needed for separate grids. -/
theorem grid_pair_bound (H : K → Finset I) (E : Finset I) (p : Option K)
    (hsep : (QueryCall.mk [] E p).Separated H) (j : ℕ) :
    gridCollision H E p j ≤
      (Fintype.card K : ℝ)^2 / (j+1 : ℕ) +
        ∑ e ∈ E, ∑ f ∈ E, gridCollision H {e,f} p j := by
  let P := productPMF (gridPriorities (τ := K) (j+1))
  let bad := fun (ω : K → Fin (j+1)) (S : Finset I) =>
    ¬ Safe ω (gridQueryDepth H (j+1) (j+1) (j+1) S p) ∅
  have ht : pmfMean P (fun ω => if ¬ Function.Injective ω then 1 else 0) ≤
      (Fintype.card K : ℝ)^2 / (j+1 : ℕ) := by
    have h := grid_table_ties_bound (K := K) (j+1)
    rw [trueProbability_map] at h
    simp only [decide_eq_true_eq] at h
    exact h
  apply le_trans _ (add_le_add_left ht _)
  simp_rw [collision_event]
  have swap {α β : Type} [Fintype α] (μ : PMF α) (S : Finset β) (f : β → α → ℝ) :
      (∑ a ∈ S, pmfMean μ (f a)) = pmfMean μ (fun ω => ∑ a ∈ S, f a ω) := by
    simp only [pmfMean,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [swap]
  rw [← pmfMean_add]
  apply pmfMean_mono
  intro ω _
  change (if bad ω E then (1 : ℝ) else 0) ≤ (if ¬ Function.Injective ω then 1 else 0) +
    ∑ e ∈ E, ∑ f ∈ E, if bad ω {e,f} then 1 else 0
  have hn (e f : I) : (0 : ℝ) ≤ if bad ω {e,f} then 1 else 0 := by split <;> norm_num
  have hr (e : I) : (0 : ℝ) ≤ ∑ f ∈ E, if bad ω {e,f} then 1 else 0 :=
    Finset.sum_nonneg fun f _ => hn e f
  have hs := Finset.sum_nonneg (s := E) fun e _ => hr e
  by_cases hb : bad ω E
  · rw [ite_eq_left hb]
    by_cases hi : Function.Injective ω
    · rw [ite_eq_right (not_not.mpr hi),zero_add]
      have hx : ∃ e ∈ E, ∃ f ∈ E, bad ω {e,f} := by
        by_contra! h
        exact hb (safe_of_pairs H ω j (j+1) E p hi hsep
          (fun e he f hf => not_not.mp (h e he f hf)))
      obtain ⟨e,he,f,hf,hbad⟩ := hx
      have h₁ := Finset.single_le_sum (s := E) (fun x _ => hn e x) hf
      have h₂ := Finset.single_le_sum (s := E) (fun x _ => hr x) he
      rw [ite_eq_left hbad] at h₁
      exact h₁.trans h₂
    · rw [ite_eq_left hi]
      exact le_add_of_nonneg_right hs
  · rw [ite_eq_right hb]
    exact add_nonneg (by split <;> norm_num) hs

end
end JSP960
