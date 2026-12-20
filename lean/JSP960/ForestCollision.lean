import JSP960.ForestSeed
import JSP960.ForestCount

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

theorem forest_rooted_counted_traced_repeat_cover (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), GoodPrefixGraph n c₀ C₀ G →
    ∀ (focus : Graph n)
    (parent : Option (Finset (Fin n))) (_hM : ForestSeed focus) (_hG : focus ⊆ G)
    (_hr : focus.card ≤ 3)
    (_hl : focus.card ≤ (focus.biUnion id).card) (_hu : (focus.biUnion id).card ≤ 4)
    (_hc : (QueryCall.mk [] focus parent).Separated (triangleHypergraph G))
    (N d k : ℕ) (ν : Finset (Fin n) → PMF (Fin N))
    (z : (Bool × List (QueryCall (Finset (Fin n)) (Finset (Fin n)))) × List (Finset (Fin n)))
    (_hz : z ∈ (ExposureTree.freshLog ν
      (tracedGridQuery (triangleHypergraph G) N d k ⟨[],focus,parent⟩)).support)
    (_hrep : ExposureTree.repeats ∅ z.2 = true),
    ∃ W : wide_BoundedEmbeddedWitness G (focus.biUnion id).card d,
      forest_WitnessEmbeddingBound focus.card W ∧ wide_embeddedWitnessRoots W = focus ∧
      (∃ a ∈ z.1.2, a.address = (wide_embeddedWitnessPaths W).1.reverse) ∧
      (∃ b ∈ z.1.2, b.address = (wide_embeddedWitnessPaths W).2.reverse) := by
  classical
  filter_upwards [forest_actual_witness_count_eventually c₀ C₀ hc₀] with n hn
  intro G hGood focus parent hM hG hr hlow hupp hc N d k ν z hz hrep
  let c : QueryCall (Finset (Fin n)) (Finset (Fin n)) := ⟨[],focus,parent⟩
  let F := extractCallForest (triangleHypergraph G) N d k c ν z hz
  let A := F.forest_toTriangleGrowth hM hG
  have hR : F.rootCount ≤ F.vertexCount := Nat.le_add_right _ _
  obtain ⟨a,b,he,hi⟩ := forest_traced_graph_path_collision_witness G N d k c hM hG hc ν z hz hrep
  have hdepth (i : Fin F.size) : (F.call i).address.length ≤ d := by
    obtain ⟨p,hp,he⟩ := tracedGridQuery_legal_path (triangleHypergraph G) N d k c ν hz
      (F.call i) (List.get_mem z.1.2 i)
    rw [he,callAtPath_address]
    simpa only [c,List.append_nil,List.length_reverse] using
      (mem_legalPaths (triangleHypergraph G) d focus parent p).mp hp |>.2
  let key := indexedTriangleKey (A.pathBirthIndex a b hR) (A.pathAttachments a b hR)
    (A.pathAssignment a b hi)
  have hs : (A.pathSuffix a b F.rootCount).card ≤ 2*d := by
    have h := (A.pathForest a b).two_mark_size key
      (suffixProjection (A.path_card_split a b hR) (A.pathIndex a b a (A.left_mem_pathUnion a b)))
      (suffixProjection (A.path_card_split a b hR) (A.pathIndex a b b (A.right_mem_pathUnion a b)))
      (A.pathWitnessCode a b hR).2.1.property
    rw [F.forest_decoded_mark_address hM hG rfl a b hR hi a (A.left_mem_pathUnion a b),
      F.forest_decoded_mark_address hM hG rfl a b hR hi b (A.right_mem_pathUnion a b)] at h
    have ha := hdepth (F.vertexCall a)
    have hb := hdepth (F.vertexCall b)
    omega
  let q : WitnessDimensions F.rootCount d :=
    ⟨(⟨(A.pathUnion a b).card,by rw [A.path_card_split a b hR]; omega⟩,
      ⟨(A.pathSuffix a b F.rootCount).card,by omega⟩),A.path_card_split a b hR⟩
  have hseed : (A.seed.backEdges A.roots).card ≤ 3 := by
    rw [F.forest_growth_seed_card hM hG]
    exact hr
  let E : {E : Graph (A.pathUnion a b).card // E ∈ wide_seedPatternChoices (A.pathUnion a b).card F.rootCount} :=
    ⟨A.pathRootEdges a b,A.pathRootEdges_mem_wide_seedPatternChoices a b hR hseed⟩
  let W : wide_BoundedEmbeddedWitness G F.rootCount d :=
    ⟨q,E,A.pathWitnessCode a b hR,A.pathAssignment a b hi,A.pathAssignment_mem_decoded hR hi he⟩
  have hleft : (wide_embeddedWitnessPaths W).1.reverse = (F.call (F.vertexCall a)).address := by
    change (((suffixProjection (A.path_card_split a b hR)
      (A.pathIndex a b a (A.left_mem_pathUnion a b))).elim []
      ((A.pathForest a b).address key)).reverse).reverse = _
    rw [List.reverse_reverse]
    exact F.forest_decoded_mark_address hM hG rfl a b hR hi a (A.left_mem_pathUnion a b)
  have hright : (wide_embeddedWitnessPaths W).2.reverse = (F.call (F.vertexCall b)).address := by
    change (((suffixProjection (A.path_card_split a b hR)
      (A.pathIndex a b b (A.right_mem_pathUnion a b))).elim []
      ((A.pathForest a b).address key)).reverse).reverse = _
    rw [List.reverse_reverse]
    exact F.forest_decoded_mark_address hM hG rfl a b hR hi b (A.right_mem_pathUnion a b)
  have hbound : forest_WitnessEmbeddingBound focus.card W := by
    have hh := hn G hGood focus.card hr F.vertexCount F.rootCount hlow hupp A hR
      (F.forest_growth_seed_card hM hG) a b he
    change ((graphEmbeddingSet (decodeWitnessPattern (A.pathWitnessCode a b hR)).2 G).card : ℝ) ≤
      forestMass n F.rootCount focus.card*(2*prefixD n)^(A.pathSuffix a b F.rootCount).card/prefixD n^90
    change ((graphEmbeddingSet (insert {A.pathIndex a b a (A.left_mem_pathUnion a b),
      A.pathIndex a b b (A.right_mem_pathUnion a b)}
      (indexedPatternEdges (A.pathRootEdges a b) (A.pathBirthIndex a b hR)
        (A.pathAttachments a b hR))) G).card : ℝ) ≤ _
    rw [← A.pathPattern_edges a b hR]
    exact hh
  have hroots : wide_embeddedWitnessRoots W = focus := by
    change (A.pathRootEdges a b).image (Finset.image (A.pathAssignment a b hi)) = c.focus
    exact (A.pathRootEdges_image a b hi).trans (F.forest_growth_seed_image hM hG)
  exact ⟨W,hbound,hroots,⟨F.call (F.vertexCall a),List.get_mem z.1.2 _,hleft.symm⟩,
    ⟨F.call (F.vertexCall b),List.get_mem z.1.2 _,hright.symm⟩⟩

theorem forest_canonical_collision_sum (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), GoodPrefixGraph n c₀ C₀ G →
    ∀ (focus : Graph n) (parent : Option (Finset (Fin n)))
    (_hM : ForestSeed focus) (_hG : focus ⊆ G) (_hr : focus.card ≤ 3)
    (_hl : focus.card ≤ (focus.biUnion id).card) (_hu : (focus.biUnion id).card ≤ 4)
    (_hc : (QueryCall.mk [] focus parent).Separated (triangleHypergraph G))
    (N : ℕ) [NeZero N] (b : ℕ → ℝ) (_hb : ∀ t, 0 ≤ b t)
    (_hq : GridRowQuality (triangleHypergraph G) N b)
    (C : ℝ) (_hC : 1 ≤ C) (_hlower : ∀ t ≤ N, 1 ≤ C*b t)
    (d k : ℕ) (_hkd : k ≤ d) (_hkN : k ≤ N),
    tracedCollisionProbability (triangleHypergraph G) N d k focus parent ≤
      ∑ W : wide_BoundedEmbeddedWitness G (focus.biUnion id).card d,
        if forest_WitnessEmbeddingBound focus.card W ∧ wide_embeddedWitnessRoots W = focus then
          C^3 * ((3*prefixWeight (fun t => (2/(N : ℝ))*b t) k)^W.1.val.2.val /
            (W.1.val.2.val.factorial : ℝ)) else 0 := by
  classical
  filter_upwards [forest_rooted_counted_traced_repeat_cover c₀ C₀ hc₀] with n hn
  intro G hGood focus parent hM hG hr hlow hupp hc N _ b hb hq C hC hlower d k hkd hkN
  let H := triangleHypergraph G
  let P := ExposureTree.freshLog (gridPriorities N)
    (tracedGridQuery H N d k ⟨[],focus,parent⟩)
  let S : Finset (wide_BoundedEmbeddedWitness G (focus.biUnion id).card d) :=
    Finset.univ.filter (fun W => forest_WitnessEmbeddingBound focus.card W ∧ wide_embeddedWitnessRoots W = focus)
  let ev := fun (W : wide_BoundedEmbeddedWitness G (focus.biUnion id).card d)
      (z : (Bool × List (QueryCall (Finset (Fin n)) (Finset (Fin n)))) × List (Finset (Fin n))) =>
    z.1.2.any (fun a => decide (a.address = (wide_embeddedWitnessPaths W).1.reverse)) &&
      z.1.2.any (fun a => decide (a.address = (wide_embeddedWitnessPaths W).2.reverse))
  have hcov : ∀ z ∈ P.support, ExposureTree.repeats ∅ z.2 = true →
      ∃ W ∈ S, ev W z = true := by
    intro z hz hzrep
    obtain ⟨W,hW,hroots,⟨a,ha,hae⟩,⟨b,hb',hbe⟩⟩ :=
      hn G hGood focus parent hM hG hr hlow hupp hc N d k (gridPriorities N) z hz hzrep
    refine ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hW,hroots⟩,?_⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨List.any_eq_true.mpr ⟨a,ha,decide_eq_true hae⟩,
      List.any_eq_true.mpr ⟨b,hb',decide_eq_true hbe⟩⟩
  have hh := pmf_boolean_finite_cover P S (fun z => ExposureTree.repeats ∅ z.2) ev hcov
  change tracedCollisionProbability H N d k focus parent ≤ _ at hh
  apply hh.trans
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum
  intro W _
  change (((ExposureTree.freshLog (gridPriorities N)
    (tracedGridQuery H N d k ⟨[],focus,parent⟩)).map (fun z =>
      z.1.2.any (fun a => decide (a.address = (wide_embeddedWitnessPaths W).1.reverse)) &&
      z.1.2.any (fun a => decide (a.address = (wide_embeddedWitnessPaths W).2.reverse)))) true).toReal ≤ _
  rw [log_pair_probability]
  apply (actualPairVisitProbability_weight_any H N b hb hq C hC hlower
    d k hkd hkN focus parent (wide_embeddedWitnessPaths W).1 (wide_embeddedWitnessPaths W).2).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  apply wide_embeddedWitness_factorial_weight W
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (by positivity) (hb t)

end OAI.SharpTerminalLeave
