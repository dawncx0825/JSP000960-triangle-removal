import JSP960.ForkMoment

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

def forkCharge (G : Graph n) (e f : Finset (Fin n)) : ℝ :=
  if OpenFork G e f then collisionCost (triangleHypergraph G) {e,f} none else 0

lemma pair_upper {G : Graph n} (hG : G ⊆ completeGraph n) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 ≤ ε)
    (hrel : ∀ e : G, |cavityLimit (activeHypergraph G) e none 1 /
      cavityReference D 1 - 1| ≤ ε)
    (e f : Finset (Fin n)) (he : e ∈ G) (hf : f ∈ G) :
    mult e f * focusSurvival G {e,f} ≤
      forkCharge G e f + (if f ∈ exceptional G e then 2 else 0) +
      mult e f * ((1+ε)^2*(cavityReference D 1)^2) := by
  have hm : 0 ≤ mult e f := by unfold mult; positivity
  have hp : 0 ≤ forkCharge G e f := by
    unfold forkCharge
    split
    · exact (collisionCost_mem_unit _ _ _).1
    · exact le_rfl
  by_cases hx : f ∈ exceptional G e
  · rw [ite_eq_left hx]
    have hm' : mult e f ≤ 2 := by
      unfold mult
      exact_mod_cast (Finset.card_le_card (show e ∩ f ⊆ e from Finset.inter_subset_left)).trans
        (mem_completeGraph.mp (hG he)).le
    apply (mul_le_of_le_one_right hm (focusSurvival_mem_unit G {e,f}).2).trans
    exact hm'.trans ((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right hx,add_zero]
  by_cases hd : Disjoint e f
  · have h0 : mult e f = 0 := by simp [mult,Finset.disjoint_iff_inter_eq_empty.mp hd]
    rw [h0,zero_mul,zero_mul,add_zero]
    exact hp
  have hef : e ≠ f := by
    rintro rfl
    exact hx (Finset.mem_insert_self _ _)
  have hfork : OpenFork G e f := ⟨hef,hd,separated_outside hx⟩
  have hm' : mult e f = 1 := by
    unfold mult
    rw [shared_inter_card (mem_completeGraph.mp (hG he)) (mem_completeGraph.mp (hG hf)) hef hd]
    norm_num
  rw [hm',one_mul,one_mul,forkCharge,ite_eq_left hfork]
  linarith only [(abs_le.mp (pair_survival_error G D ε hD hε hrel e f he hf hef)).2]

lemma fork_sum (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G → G.Nonempty →
      ∑ e ∈ G, ∑ f ∈ G, forkCharge G e f ≤
        4096*forestMass n 3 2*((1+2*prefixD n)^75/prefixD n^90) := by
  filter_upwards [averaged_fork_collisionCost c C hc] with n hh
  intro G hg hne
  have hm : 0 < (G.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have h := hh G hg hne
  simp_rw [pmfMean_uniformOfFinset,← Finset.sum_div,div_div,← sq] at h
  apply ((div_le_iff₀ (sq_pos_of_pos hm)).mp h).trans_eq
  field_simp

lemma energy_bound (c C : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G → G.Nonempty →
      pmfMean (finish G) degreeEnergy ≤
        4096*forestMass n 3 2*((1+2*prefixD n)^75/prefixD n^90) +
        (G.card : ℝ)*(2*(1+6*prefixD n)) +
        degreeEnergy G*((1+ε)^2*(cavityReference (prefixD n) 1)^2) := by
  filter_upwards [fork_sum c C hc,goodPrefix_cavity_stability hc hε,
    prefix_scales_eventually_pos,eventually_ge_atTop (1 : ℕ)] with n hf hstab hp hn
  intro G hg hne
  have hsmall : (n : ℝ)^(-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hc.le)
  have hD : 0 < prefixD n := zero_lt_one.trans_le hp.2
  have hr := (hstab C G hg 1 ⟨by norm_num,le_rfl⟩).1
  rw [energy_expectation G hg.1]
  apply (Finset.sum_le_sum (s := G) fun e he =>
    Finset.sum_le_sum (s := G) fun f h => pair_upper hg.1 hD hε.le hr e f he h).trans
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  rw [← energy_sum G hg.1]
  apply add_le_add_left
  apply add_le_add (hf G hg hne)
  calc
    _ ≤ ∑ _e ∈ G, (2*(1+6*prefixD n)) := by
      apply Finset.sum_le_sum
      intro e he
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ (exceptional_bound hg hsmall e he)
      exact Nat.cast_le.mpr (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma prefix_energy_bound {c C ε : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (hp : 0 < prefixDensity n) (hδ : (n : ℝ)^(-c) ≤ ε) :
    degreeEnergy G ≤ (n : ℝ)^2 * prefixD n * (1+ε)^2 := by
  calc
    _ ≤ ∑ _u : Fin n, ((n : ℝ)*prefixDensity n*(1+ε))^2 := by
      apply Finset.sum_le_sum
      intro u _
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
      linarith [(abs_le.mp (hg.2.2.1 u)).2,
        mul_le_mul_of_nonneg_right hδ (show 0 ≤ n*prefixDensity n by positivity)]
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,prefixD]
      ring

end
end JSP960
