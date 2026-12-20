import OAI.Combinatorics.TriangleRemoval.Main

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

/-- The root choices cost one free vertex per component and one degree per
forest edge. In particular a wedge costs n times the square of the degree. -/
noncomputable def forestMass (n R r : ℕ) : ℝ :=
  (n : ℝ)^(R-r) * (2*((n : ℝ)*prefixDensity n))^r

lemma forestMass_nonneg {n : ℕ} (hp : 0 ≤ prefixDensity n) (R r : ℕ) :
    0 ≤ forestMass n R r := by unfold forestMass; positivity

lemma forestMass_lower {n : ℕ} (hp : 0 ≤ prefixDensity n) {R r : ℕ} (hr : r ≤ R) :
    (n : ℝ)^R * prefixDensity n^r ≤ forestMass n R r := by
  unfold forestMass
  rw [← Nat.sub_add_cancel hr, pow_add, mul_assoc, ← mul_pow, Nat.add_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

namespace BirthGraph
variable {N n : ℕ} (B : BirthGraph N)

theorem forest_initialAssignmentSet_bound_unordered {G : Graph n} {c C : ℝ}
    (hGood : GoodPrefixGraph n c C G) (hsmall : (n : ℝ)^(-c) ≤ 1)
    (hp : 0 ≤ prefixDensity n) (R r k : ℕ) (hrk : R ≤ k) (hk : k ≤ N)
    (hroot : (B.rootClosers (R)).card = r)
    (hborn : ∀ v : Fin N, R ≤ v.val → (B.older v).card = 2) :
    ((B.initialAssignmentSet G k hk).card : ℝ) ≤
      forestMass n R r * (2 * prefixD n)^(k-R) := by
  classical
  have hD0 : 0 ≤ 2 * prefixD n := by unfold prefixD; positivity
  have hΔ0 : 0 ≤ 2 * (n : ℝ) * prefixDensity n := by positivity
  have hgrow := prefixEmbeddings_after_roots B.graph (lookupGraph G) (R) k hrk hk
    (2 * prefixD n) hD0 (goodPrefix_codegree_bound hGood hsmall)
    (fun i hi hN => B.two_preceding_neighbors (R) hborn i hi hN)
  have hroots := B.prefixEmbeddings_unordered_roots (lookupGraph G) (R) (hrk.trans hk)
    (2 * ((n : ℝ) * prefixDensity n)) (by nlinarith)
    (goodPrefix_degree_bound hGood hsmall hp)
  simp only [Fintype.card_fin,hroot] at hroots
  exact (Nat.cast_le.mpr (B.initialAssignmentSet_card G k hk)).trans
    (hgrow.trans (mul_le_mul_of_nonneg_right hroots (pow_nonneg hD0 _)))

theorem forest_long_witness_count_unordered {G : Graph n} {c C : ℝ}
    (hGood : GoodPrefixGraph n c C G) (hsmall : (n : ℝ)^(-c) ≤ 1)
    (R r k : ℕ) (hrk : R ≤ k) (hk : k ≤ N)
    (hroot : (B.rootClosers (R)).card = r)
    (hborn : ∀ v : Fin N, R ≤ v.val → (B.older v).card = 2)
    {a b : Fin N} (hab : a ≠ b) (hne : ¬ B.graph.Adj a b)
    (hmark : k ≤ a.val ∨ k ≤ b.val)
    (hc : B.Covered (Finset.univ.filter (fun x => k ≤ x.val)) a b)
    (hcap : 3 * (N-k) + 1 ≤ prefixTemplateCap)
    (hp : 0 ≤ prefixDensity n) (hp1 : prefixDensity n ≤ 1) (hD : 1 ≤ prefixD n)
    (hscale : (n : ℝ)^(N-k) * prefixDensity n ^ (2*(N-k)+1) ≤ 1) :
    ((graphEmbeddingSet (insert ({a,b} : Finset (Fin N)) (B.backEdges Finset.univ)) G).card : ℝ) ≤
      prefixTemplateFactor n C * (forestMass n R r * (2 * prefixD n)^(k-R)) := by
  classical
  let Z : Finset (Fin N) := Finset.univ.filter (fun x => k ≤ x.val)
  have hZ : Z.card = N-k := by
    have heq : Z = Finset.univ \ (Finset.univ.filter (fun x : Fin N => x.val < k)) := by
      ext x
      simp only [Z,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,not_lt]
    rw [heq,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),Finset.card_univ,
      Fintype.card_fin,Fin.card_filter_val_lt,Nat.min_eq_right hk]
  have hm : a ∈ Z ∨ b ∈ Z := by simpa only [Z,Finset.mem_filter,Finset.mem_univ,true_and] using hmark
  have hb : ∀ v ∈ Z, (B.older v).card = 2 := by
    intro v hv
    exact hborn v (hrk.trans (Finset.mem_filter.mp hv).2)
  have hIP : B.suffixBoundary Z a b ⊆ initialVertices N k := by
    intro x hx
    have hnZ := (B.mem_suffixBoundary Z a b x).mp hx |>.2
    simp only [Z,Finset.mem_filter,Finset.mem_univ,true_and,not_le] at hnZ
    exact (mem_initialVertices N k x).mpr hnZ
  have hcover : initialVertices N k ∪ B.suffixVertices Z a b = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x.val < k
    · exact Finset.mem_union_left _ ((mem_initialVertices N k x).mpr hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  have hEF : B.suffixEdges Z a b ⊆
      insert ({a,b} : Finset (Fin N)) (B.backEdges Finset.univ) := by
    apply Finset.insert_subset_insert
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ Z)
  have hf := graphEmbeddingSet_count_glue (B.suffixVertices Z a b) (B.suffixBoundary Z a b)
    (initialVertices N k) (B.suffixEdges Z a b) _ G B.suffixEdges_subset_vertices
    (B.suffixEdges_simple hab) (B.suffixBoundary_independent hm) hIP hcover hEF
    (B.initialAssignmentSet G k hk) (fun φ hφ => B.initialLabel_mem G hφ k hk)
    (prefixTemplateFactor n C) (by
      intro ξ _
      exact B.suffixTemplate_count hGood hab hm hb hne hc (hZ ▸ hcap) hp hp1 hD
        (hZ ▸ hscale) _)
  have hκ : 0 ≤ prefixTemplateFactor n C := by
    unfold prefixTemplateFactor
    positivity
  exact hf.trans (mul_le_mul_of_nonneg_left
    (B.forest_initialAssignmentSet_bound_unordered hGood hsmall hp R r k hrk hk hroot hborn) hκ)


end BirthGraph
lemma forest_witness_scale_identity (n R r s : ℕ) :
    (n : ℝ)^(R+s) * prefixDensity n^(r+2*s+1) =
      ((n : ℝ)^R*prefixDensity n^r) * prefixD n^s * prefixDensity n := by
  unfold prefixD
  rw [pow_add,pow_add,pow_add,mul_pow,pow_mul]
  ring

namespace TriangleGrowth
variable {n N R r : ℕ} {G : Graph n} (A : TriangleGrowth (lookupGraph G) N (R))

lemma forest_pathPattern_edge_card (a b : Fin N) (hR : R ≤ N)
    (hseed : (A.seed.backEdges A.roots).card = r) :
    ((A.pathPattern a b).backEdges Finset.univ).card = r+2*(A.pathSuffix a b (R)).card := by
  rw [(A.pathPattern a b).backEdges_card_split (R)
    (roots_le_card _ hR (fun x hx => (A.mem_pathUnion a b x).mpr (Or.inl hx)))
    (A.pathPattern_nonroot a b)]
  rw [A.pathPattern_rootEdges a b hR,A.pathRootEdges_card,hseed,A.path_card_split a b hR]
  omega

theorem forest_actual_short_witness_count {c C : ℝ} (hGood : GoodPrefixGraph n c C G)
    (a b : Fin N) (hR : R ≤ N) (hseed : (A.seed.backEdges A.roots).card = r)
    (he : A.birthGraph.ExtraEdge (lookupGraph G) A.label a b)
    (hcap : (A.pathUnion a b).card ≤ prefixTemplateCap)
    (hp : 0 ≤ prefixDensity n) (hp1 : prefixDensity n ≤ 1) (hD : 1 ≤ prefixD n) :
    ((graphEmbeddingSet (insert ({A.pathIndex a b a (A.left_mem_pathUnion a b),
      A.pathIndex a b b (A.right_mem_pathUnion a b)} : Finset _)
      ((A.pathPattern a b).backEdges Finset.univ)) G).card : ℝ) ≤
      prefixTemplateFactor n C * (((n : ℝ)^R*prefixDensity n^r) *
        prefixD n^(A.pathSuffix a b (R)).card * prefixDensity n) := by
  have hex := A.pathPattern_extra he
  have h := (A.pathPattern a b).short_witness_count hGood hex.1 hex.2 hcap hp hp1 hD
  rw [A.forest_pathPattern_edge_card a b hR hseed] at h
  conv at h => rhs; rw [A.path_card_split a b hR,forest_witness_scale_identity]
  exact h

theorem forest_actual_long_witness_count {c C : ℝ} (hGood : GoodPrefixGraph n c C G)
    (hsmall : (n : ℝ)^(-c) ≤ 1) (a b : Fin N) (hR : R ≤ N)
    (hseed : (A.seed.backEdges A.roots).card = r)
    (he : A.birthGraph.ExtraEdge (lookupGraph G) A.label a b)
    (k : ℕ) (hrk : R ≤ k) (hk : k < (A.pathUnion a b).card)
    (hcap : 3*((A.pathUnion a b).card-k)+1 ≤ prefixTemplateCap)
    (hp : 0 ≤ prefixDensity n) (hp1 : prefixDensity n ≤ 1) (hD : 1 ≤ prefixD n)
    (hscale : (n : ℝ)^((A.pathUnion a b).card-k) *
      prefixDensity n^(2*((A.pathUnion a b).card-k)+1) ≤ 1) :
    ((graphEmbeddingSet (insert ({A.pathIndex a b a (A.left_mem_pathUnion a b),
      A.pathIndex a b b (A.right_mem_pathUnion a b)} : Finset _)
      ((A.pathPattern a b).backEdges Finset.univ)) G).card : ℝ) ≤
      prefixTemplateFactor n C * (forestMass n R r * (2*prefixD n)^(k-R)) := by
  have hex := A.pathPattern_extra he
  apply (A.pathPattern a b).forest_long_witness_count_unordered hGood hsmall R r k hrk hk.le
  · rw [A.pathPattern_rootClosers a b hR,hseed]
  · exact A.pathPattern_nonroot a b
  · exact hex.1
  · exact hex.2
  · exact A.path_mark_reaches_suffix a b k hrk hk
  · exact A.pathPattern_covered a b k hrk hk
  · exact hcap
  · exact hp
  · exact hp1
  · exact hD
  · exact hscale

end TriangleGrowth

theorem forest_actual_witness_count_eventually (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), GoodPrefixGraph n c C G →
    ∀ r : ℕ, r ≤ 2 → ∀ N R : ℕ, r ≤ R → R ≤ 4 → ∀ (A : TriangleGrowth (lookupGraph G) N (R)),
      R ≤ N → (A.seed.backEdges A.roots).card = r →
    ∀ a b : Fin N, A.birthGraph.ExtraEdge (lookupGraph G) A.label a b →
    ((graphEmbeddingSet (insert ({A.pathIndex a b a (A.left_mem_pathUnion a b),
      A.pathIndex a b b (A.right_mem_pathUnion a b)} : Finset _)
      ((A.pathPattern a b).backEdges Finset.univ)) G).card : ℝ) ≤
      forestMass n R r * (2*prefixD n)^(A.pathSuffix a b (R)).card / prefixD n^50 := by
  filter_upwards [prefix_short_suppression C,prefix_long_suppression C,
    prefix_suffix_scaling,prefix_scales_eventually_pos,eventually_ge_atTop (1 : ℕ)]
    with n hshort hlong hscale hpos hn
  intro G hGood r hr N R hrR hR4 A hR hseed a b he
  let s := (A.pathSuffix a b (R)).card
  have hcard : (A.pathUnion a b).card = R+s := A.path_card_split a b hR
  have hm0 : 0 ≤ prefixM n := by
    unfold prefixM
    exact div_nonneg (mul_nonneg (sq_nonneg _) hpos.1.le) (by norm_num)
  have hp0 := hpos.1.le
  have hmass := forestMass_nonneg hp0 R r
  have hD0 : 0 < prefixD n := lt_of_lt_of_le zero_lt_one hpos.2
  have hden : 0 < prefixD n^50 := pow_pos hD0 _
  have hκ0 : 0 ≤ prefixTemplateFactor n C := by unfold prefixTemplateFactor; positivity
  have hsmall : (n : ℝ)^(-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hc.le)
  by_cases hs : s < 100
  · have hcap : (A.pathUnion a b).card ≤ prefixTemplateCap := by
      rw [hcard]
      unfold prefixTemplateCap
      omega
    have h := A.forest_actual_short_witness_count hGood a b hR hseed he hcap hpos.1.le
      (prefixDensity_le_one n) hpos.2
    change _ ≤ prefixTemplateFactor n C * (((n : ℝ)^R*prefixDensity n^r) * prefixD n^s * prefixDensity n) at h
    have hbase : ((n : ℝ)^R*prefixDensity n^r) * prefixD n^s ≤ forestMass n R r * (2*prefixD n)^s :=
      mul_le_mul (forestMass_lower hp0 hrR)
        (pow_le_pow_left₀ hD0.le (by linarith) s) (by positivity) (by positivity)
    calc
      _ ≤ prefixTemplateFactor n C * (((n : ℝ)^R*prefixDensity n^r) * prefixD n^s * prefixDensity n) := h
      _ = (prefixTemplateFactor n C * prefixDensity n) * (((n : ℝ)^R*prefixDensity n^r) * prefixD n^s) := by ring
      _ ≤ (prefixD n^50)⁻¹ * (forestMass n R r * (2*prefixD n)^s) :=
        mul_le_mul hshort hbase (by positivity) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have hs100 : 100 ≤ s := Nat.le_of_not_gt hs
    let k := R+(s-100)
    have hkr : R ≤ k := by dsimp [k]; omega
    have hk : k < (A.pathUnion a b).card := by rw [hcard]; dsimp [k]; omega
    have hdiff : (A.pathUnion a b).card-k = 100 := by rw [hcard]; dsimp [k]; omega
    have hscale' : (n : ℝ)^((A.pathUnion a b).card-k) *
        prefixDensity n^(2*((A.pathUnion a b).card-k)+1) ≤ 1 := by
      simpa only [hdiff] using hscale
    have h := A.forest_actual_long_witness_count hGood hsmall a b hR hseed he k hkr hk
      (by rw [hdiff]; norm_num [prefixTemplateCap]) hpos.1.le (prefixDensity_le_one n) hpos.2 hscale'
    have hks : k-R = s-100 := by dsimp [k]; omega
    rw [hks] at h
    calc
      _ ≤ prefixTemplateFactor n C * (forestMass n R r * (2*prefixD n)^(s-100)) := h
      _ ≤ ((2*prefixD n)^100 / prefixD n^50) * (forestMass n R r * (2*prefixD n)^(s-100)) :=
        mul_le_mul_of_nonneg_right hlong (by positivity)
      _ = _ := by
        have hp : (2*prefixD n)^100 * (2*prefixD n)^(s-100) = (2*prefixD n)^s := by
          rw [← pow_add,Nat.add_sub_of_le hs100]
        rw [div_mul_eq_mul_div]
        congr 1
        calc
          _ = forestMass n R r * ((2*prefixD n)^100 * (2*prefixD n)^(s-100)) := by ring
          _ = _ := by rw [hp]


def forest_WitnessEmbeddingBound {n R d : ℕ} {G : Graph n}
    (r : ℕ) (W : BoundedEmbeddedWitness G R d) : Prop :=
  ((graphEmbeddingSet (decodeWitnessPattern W.2.2.1).2 G).card : ℝ) ≤
    forestMass n R r * (2*prefixD n)^W.1.val.2.val / prefixD n^50

end OAI.SharpTerminalLeave
