import JSP960.ForestCollision
import JSP960.ForestWeight

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

lemma wide_collision_exponential_identity {D : ℝ} (hD : 0 < D) :
    (1+2*D)^3*Real.exp (72*D*(2*witnessMu D)) = (1+2*D)^75 := by
  have he : 72*D*(2*witnessMu D) = 72*Real.log (1+2*D) := by
    unfold witnessMu
    field_simp
  rw [he,show (72 : ℝ) = (72 : ℕ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < 1+2*D),← pow_add]


lemma wide_grid_collision_majorant_tendsto (K : ℝ) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun j : ℕ => (K*(1+2*D)^3/D^90)*
      Real.exp (72*D*prefixWeight (fun t => (2/((j+1 : ℕ) : ℝ))*
        cavityWeight D ((t : ℝ)/(j+1 : ℕ))) (j+1)))
      atTop (𝓝 (K*(1+2*D)^75/D^90)) := by
  have hh := (Real.continuous_exp.continuousAt.tendsto.comp
    ((grid_prefixWeight_tendsto hD).const_mul (72*D))).const_mul
    (K*(1+2*D)^3/D^90)
  have he : (K*(1+2*D)^3/D^90)*Real.exp (72*D*(2*witnessMu D)) =
      K*(1+2*D)^75/D^90 := by
    calc
      _ = K*((1+2*D)^3*Real.exp (72*D*(2*witnessMu D)))/D^90 := by ring
      _ = _ := by rw [wide_collision_exponential_identity hD]
  rwa [he] at hh

def OpenFork {n : ℕ} (G : Graph n) (e f : Finset (Fin n)) : Prop :=
  e ≠ f ∧ ¬ Disjoint e f ∧
    (QueryCall.mk [] ({e,f} : Graph n) none).Separated (triangleHypergraph G)

lemma shared_inter_card {n : ℕ} {e f : Finset (Fin n)} (he : e.card = 2)
    (hf : f.card = 2) (hne : e ≠ f) (hd : ¬ Disjoint e f) :
    (e ∩ f).card = 1 := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hd
  have hlo := Finset.card_pos.mpr (show (e ∩ f).Nonempty from ⟨z,Finset.mem_inter.mpr ⟨hz,hz'⟩⟩)
  have hlt : (e ∩ f).card < 2 := by
    by_contra! h
    have e₁ : e ∩ f = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (he.le.trans h)
    have e₂ : e ∩ f = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hf.le.trans h)
    exact hne (e₁.symm.trans e₂)
  omega

theorem canonical_collision_fork_sum (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), GoodPrefixGraph n c₀ C₀ G →
    ∀ (e f : Finset (Fin n)), e ∈ G → f ∈ G → OpenFork G e f →
    ∀ (N : ℕ) [NeZero N] (b : ℕ → ℝ) (_hb : ∀ t, 0 ≤ b t)
    (_hq : GridRowQuality (triangleHypergraph G) N b)
    (C : ℝ) (_hC : 1 ≤ C) (_hlower : ∀ t ≤ N, 1 ≤ C*b t)
    (d k : ℕ) (_hkd : k ≤ d) (_hkN : k ≤ N),
    tracedCollisionProbability (triangleHypergraph G) N d k {e,f} none ≤
      ∑ W : wide_BoundedEmbeddedWitness G 3 d,
        if forest_WitnessEmbeddingBound 2 W ∧ wide_embeddedWitnessRoots W = {e,f} then
          C^3 * ((3*prefixWeight (fun t => (2/(N : ℝ))*b t) k)^W.1.val.2.val /
            (W.1.val.2.val.factorial : ℝ)) else 0 := by
  classical
  filter_upwards [forest_canonical_collision_sum c₀ C₀ hc₀] with n hn
  intro G hGood e f he hf hd N _ b hb hq C hC hlower d k hkd hkN
  have he2 := mem_completeGraph.mp (hGood.1 he)
  have hf2 := mem_completeGraph.mp (hGood.1 hf)
  obtain ⟨hef,hover,hsep⟩ := hd
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hover
  have hm : ForestSeed ({e,f} : Graph n) := by
    apply star_forest_seed _ z
    · exact Finset.mem_biUnion.mpr ⟨e,by simp,hz⟩
    · simp [hz,hz']
    · simp [he2,hf2]
  have hcard : ({e,f} : Graph n).card = 2 := Finset.card_pair hef
  have hbi : (({e,f} : Graph n).biUnion id).card = 3 := by
    have hb : (({e,f} : Graph n).biUnion id) = e ∪ f := by ext; simp
    rw [hb]
    have hi := shared_inter_card he2 hf2 hef hover
    have hu := Finset.card_union_add_card_inter e f
    omega
  have hh := hn G hGood {e,f} none hm (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption)
    (by rw [hcard]; norm_num) (by rw [hbi,hcard]; norm_num) (by rw [hbi]; norm_num) hsep
    N b hb hq C hC hlower d k hkd hkN
  rw [hbi] at hh
  simpa only [hcard] using hh

theorem averaged_fork_grid_collision (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), GoodPrefixGraph n c₀ C₀ G →
    ∀ (hne : G.Nonempty) (N : ℕ) [NeZero N]
    (b : ℕ → ℝ) (_hb : ∀ t, 0 ≤ b t) (_hq : GridRowQuality (triangleHypergraph G) N b)
    (C : ℝ) (_hC : 1 ≤ C) (_hlower : ∀ t ≤ N, 1 ≤ C*b t)
    (d k : ℕ) (_hkd : k ≤ d) (_hkN : k ≤ N),
    pmfMean (PMF.uniformOfFinset G hne) (fun e =>
      pmfMean (PMF.uniformOfFinset G hne) (fun f => if OpenFork G e f then
        tracedCollisionProbability (triangleHypergraph G) N d k {e,f} none else 0)) ≤
      ((4096*forestMass n 3 2/(G.card : ℝ)^2)*C^3/prefixD n^90)*
        Real.exp (72*prefixD n*prefixWeight (fun t => (2/(N : ℝ))*b t) k) := by
  classical
  filter_upwards [canonical_collision_fork_sum c₀ C₀ hc₀, prefix_scales_eventually_pos] with n hn hp
  intro G hGood hne N _ b hb hq C hC hlower d k hkd hkN
  let x := prefixWeight (fun t => (2/(N : ℝ))*b t) k
  have hx : 0 ≤ x := by
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (by positivity) (hb t)
  let w (W : wide_BoundedEmbeddedWitness G 3 d) : ℝ :=
    if forest_WitnessEmbeddingBound 2 W then C^3*((3*x)^W.1.val.2.val/(W.1.val.2.val.factorial : ℝ)) else 0
  have hw (W : wide_BoundedEmbeddedWitness G 3 d) : 0 ≤ w W := by
    dsimp only [w]
    split_ifs <;> positivity
  have hcover : pmfMean (PMF.uniformOfFinset G hne) (fun e =>
      pmfMean (PMF.uniformOfFinset G hne) (fun f => if OpenFork G e f then
        tracedCollisionProbability (triangleHypergraph G) N d k {e,f} none else 0)) ≤
      pmfMean (PMF.uniformOfFinset G hne) (fun e =>
      pmfMean (PMF.uniformOfFinset G hne) (fun f =>
        ∑ W : wide_BoundedEmbeddedWitness G 3 d,
          if e ≠ f ∧ wide_embeddedWitnessRoots W = {e,f} then w W else 0)) := by
    apply pmfMean_mono
    intro e he
    apply pmfMean_mono
    intro f hf
    have heG := (PMF.mem_support_uniformOfFinset_iff hne e).mp he
    have hfG := (PMF.mem_support_uniformOfFinset_iff hne f).mp hf
    by_cases hd : OpenFork G e f
    · rw [ite_eq_left hd]
      have hef : e ≠ f := hd.1
      have hh := hn G hGood e f heG hfG hd N b hb hq C hC hlower d k hkd hkN
      apply hh.trans_eq
      apply Finset.sum_congr rfl
      intro W _
      by_cases hW : forest_WitnessEmbeddingBound 2 W <;>
        by_cases hroot : wide_embeddedWitnessRoots W = {e,f} <;>
          simp [w,x,hef,hW,hroot]
    · rw [ite_eq_right hd]
      apply Finset.sum_nonneg
      intro W _
      split_ifs <;> first | exact hw W | rfl
  have hsample := uniform_two_root_weighted_sum G hne wide_embeddedWitnessRoots w hw
  have hsum := forest_witness_total_weight_bound (d := d) (r := 2) G (by norm_num : 3 ≤ 4) (forestMass_nonneg hp.1.le 3 2)
    (show 0 ≤ C by linarith) hx
  apply (hcover.trans hsample).trans
  change (2/(G.card : ℝ)^2)*(∑ W, w W) ≤ _
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2/(G.card : ℝ)^2)).trans_eq
  dsimp only [x]
  ring

theorem averaged_fork_collisionCost (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), GoodPrefixGraph n c₀ C₀ G →
    ∀ hne : G.Nonempty,
    pmfMean (PMF.uniformOfFinset G hne) (fun e =>
      pmfMean (PMF.uniformOfFinset G hne) (fun f => if OpenFork G e f then
        collisionCost (triangleHypergraph G) {e,f} none else 0)) ≤
      (4096*forestMass n 3 2/(G.card : ℝ)^2)*(1+2*prefixD n)^75/prefixD n^90 := by
  classical
  filter_upwards [averaged_fork_grid_collision c₀ C₀ hc₀,
    goodPrefix_full_grid_rows hc₀,goodPrefix_full_continuous_rows hc₀] with n hfinite hrows hn
  intro G hGood hne
  let D := prefixD n
  let P := PMF.uniformOfFinset G hne
  let PP := P.bind (fun e => P.map (Prod.mk e))
  let f : (Finset (Fin n) × Finset (Fin n)) → ℕ → ℝ := fun ef j =>
    if OpenFork G ef.1 ef.2 then gridCollision (triangleHypergraph G) {ef.1,ef.2} none j else 0
  let g : ℕ → ℝ := fun j => ((4096*forestMass n 3 2/(G.card : ℝ)^2)*(1+2*D)^3/D^90)*
    Real.exp (72*D*prefixWeight (fun t => (2/((j+1 : ℕ) : ℝ))*
      cavityWeight D ((t : ℝ)/(j+1 : ℕ))) (j+1))
  have hbound (ef : Finset (Fin n) × Finset (Fin n)) (j : ℕ) : 0 ≤ f ef j := by
    dsimp only [f]
    split_ifs <;> first | exact (gridCollision_mem_unit _ _ _ _).1 | rfl
  obtain ⟨N₀,hN₀⟩ := hrows C₀ G hGood
  have hupper : ∀ᶠ j : ℕ in atTop, pmfMean PP (fun ef => f ef j) ≤ g j := by
    filter_upwards [eventually_ge_atTop N₀] with j hj
    dsimp only [PP]
    rw [pmfMean_bind]
    simp_rw [pmfMean_map]
    have hh := hfinite G hGood hne (j+1)
      (fun t => cavityWeight D ((t : ℝ)/(j+1 : ℕ)))
      (fun t => (cavityWeight_pos hn.1.le (by positivity)).le)
      (hN₀ (j+1) (by omega)) (1+2*D)
      (by dsimp only [D]; linarith [hn.1]) (grid_cavityWeight_lower hn.1.le (j+1))
      (j+1) (j+1) le_rfl le_rfl
    simpa only [gridCollision_eq_trace,P,f,g,D] using hh
  have hh := pmfMean_liminf_le_of_tendsto_upper PP f hbound g
    (wide_grid_collision_majorant_tendsto (4096*forestMass n 3 2/(G.card : ℝ)^2) hn.1) hupper
  dsimp only [PP] at hh
  rw [pmfMean_bind] at hh
  simp_rw [pmfMean_map] at hh
  have hf (e f' : Finset (Fin n)) : Filter.liminf (f (e,f')) atTop =
      if OpenFork G e f' then collisionCost (triangleHypergraph G) {e,f'} none else 0 := by
    by_cases hd : OpenFork G e f'
    · simp only [f,hd,ite_true,collisionCost]
    · simp only [f,hd,ite_false,Filter.liminf_const]
  simp_rw [hf] at hh
  exact hh

end OAI.SharpTerminalLeave
