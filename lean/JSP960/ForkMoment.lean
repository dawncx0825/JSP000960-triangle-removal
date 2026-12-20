import JSP960.ForkCost

/-! Second degree moment by summation over ordered pairs of incident edges. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

def degreeEnergy (G : Graph n) : ℝ := ∑ v, (currentDegree G v : ℝ)^2

def mult (e f : Finset (Fin n)) : ℝ := (e ∩ f).card

lemma energy_sum (G : Graph n) (hG : G ⊆ completeGraph n) :
    degreeEnergy G = ∑ e ∈ G, ∑ f ∈ G, mult e f := by
  have h (v : Fin n) : (currentDegree G v : ℝ) =
      ∑ e ∈ G, if v ∈ e then (1 : ℝ) else 0 := by
    rw [currentDegree_eq_edgeFamilyDegree G hG]
    simp [edgeFamilyDegree]
  have hm (e f : Finset (Fin n)) : mult e f =
      ∑ v, (if v ∈ f then (1 : ℝ) else 0) * (if v ∈ e then 1 else 0) := by
    have he : e ∩ f = Finset.univ.filter fun v => v ∈ e ∧ v ∈ f := by ext; simp
    unfold mult
    rw [he,← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ f <;> simp [hv]
  unfold degreeEnergy
  simp only [h,sq,Finset.sum_mul,Finset.mul_sum,hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]

lemma energy_restrict {G H : Graph n} (hG : G ⊆ completeGraph n) (hH : H ⊆ G) :
    degreeEnergy H = ∑ e ∈ G, ∑ f ∈ G,
      mult e f * (if e ∈ H ∧ f ∈ H then 1 else 0) := by
  rw [energy_sum H (hH.trans hG)]
  have he : G.filter (· ∈ H) = H := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hH]
  conv => lhs; rw [← he]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ H <;> simp [h]

lemma mean_finset {α β : Type} [Fintype α] (P : PMF α) (S : Finset β)
    (f : β → α → ℝ) : pmfMean P (fun a => ∑ b ∈ S, f b a) = ∑ b ∈ S, pmfMean P (f b) := by
  simp only [pmfMean,Finset.mul_sum]
  exact Finset.sum_comm

lemma energy_expectation (G : Graph n) (hG : G ⊆ completeGraph n) :
    pmfMean (finish G) degreeEnergy =
      ∑ e ∈ G, ∑ f ∈ G, mult e f * focusSurvival G {e,f} := by
  have hh := pmfMean_congr (finish G) (f := degreeEnergy)
    (g := fun H => ∑ e ∈ G, ∑ f ∈ G, mult e f * (if e ∈ H ∧ f ∈ H then 1 else 0))
    (fun _ h => energy_restrict hG (finish_support_subset h))
  rw [hh]
  simp_rw [mean_finset,pmfMean_const_mul,focusSurvival_pair_mean]

/-- Self-pairs and pairs belonging to a common triangle at the prefix. -/
def exceptional (G : Graph n) (e : Finset (Fin n)) : Graph n :=
  insert e ((incidentTriangles G e).biUnion fun T => T.powersetCard 2)

lemma separated_outside {G : Graph n} {e f : Finset (Fin n)}
    (hf : f ∉ exceptional G e) :
    (QueryCall.mk [] ({e,f} : Graph n) none).Separated (triangleHypergraph G) := by
  have hnot (T : Finset (Fin n)) (he : e ∈ triangleHypergraph G T)
      (hf' : f ∈ triangleHypergraph G T) : False := by
    unfold triangleHypergraph at he hf'
    split_ifs at he hf' with ht
    · exact hf (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨T,Finset.mem_filter.mpr ⟨ht,he⟩,hf'⟩))
    · simp at he
  intro T _
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haT,h₁⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbT,h₂⟩ := Finset.mem_inter.mp hb
  change a ∈ ({e,f} : Graph n) at h₁
  change b ∈ ({e,f} : Graph n) at h₂
  simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;>
    first | rfl | exact (hnot T haT hbT).elim | exact (hnot T hbT haT).elim

lemma exceptional_bound {c C : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (hc : (n : ℝ)^(-c) ≤ 1) (e : Finset (Fin n)) (he : e ∈ G) :
    ((exceptional G e).card : ℝ) ≤ 1 + 6 * prefixD n := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp (mem_completeGraph.mp (hg.1 he))
  have hi : ((incidentTriangles G {u,v}).card : ℝ) ≤ 2*prefixD n := by
    rw [incidentTriangles_eq_image hg.1 he]
    apply (Nat.cast_le.mpr Finset.card_image_le).trans
    have hh := (abs_le.mp (hg.2.2.2.1 u v huv)).2
    have hp : 0 ≤ prefixD n := by unfold prefixD; positivity
    change (currentCodegree G u v : ℝ) ≤ _
    linarith [mul_le_mul_of_nonneg_right hc hp]
  have hh : (exceptional G {u,v}).card ≤ (incidentTriangles G {u,v}).card * 3 + 1 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply Finset.card_biUnion_le_card_mul
    intro t ht
    exact (triangle_edge_card (Finset.mem_filter.mp ht).1).le
  apply (Nat.cast_le.mpr hh).trans
  push_cast
  linarith

end
end JSP960
