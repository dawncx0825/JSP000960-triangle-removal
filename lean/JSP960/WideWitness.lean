import OAI.Combinatorics.TriangleRemoval.Main

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

def wide_seedPatternChoices (K R : ℕ) : Finset (Graph K) :=
  (rootEdgeUniverse K R).powerset.filter (fun E => E.card ≤ 3)

lemma wide_seedPatternChoices_card {K R : ℕ} (hR : R ≤ K) (h4 : R ≤ 4) :
    (wide_seedPatternChoices K R).card ≤ 64 := by
  have hc : (initialVertices K R).card = R := by
    simp only [initialVertices,Fin.card_filter_val_lt,Nat.min_eq_right hR]
  calc
    _ ≤ ((rootEdgeUniverse K R).powerset).card := Finset.card_filter_le _ _
    _ = 2^(R.choose 2) := by rw [Finset.card_powerset,rootEdgeUniverse,Finset.card_powersetCard,hc]
    _ ≤ 2^((4 : ℕ).choose 2) := Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose 2 h4)
    _ = 64 := by decide

namespace TriangleGrowth
variable {n N R : ℕ} {G : Graph n} (A : TriangleGrowth (lookupGraph G) N R)

lemma pathRootEdges_mem_wide_seedPatternChoices (a b : Fin N) (hR : R ≤ N)
    (hE : (A.seed.backEdges A.roots).card ≤ 3) :
    A.pathRootEdges a b ∈ wide_seedPatternChoices (A.pathUnion a b).card R := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,(A.pathRootEdges_count a b).trans hE⟩
  intro edge hedge
  obtain ⟨seedEdge,hseedEdge,rfl⟩ := Finset.mem_image.mp hedge
  obtain ⟨later,hlater,earlier,hearlier,rfl⟩ := A.seed.backEdges_mem_pair hseedEdge
  have hlaterRoot := (A.mem_roots later).mp hlater
  have hearlierRoot := A.seed_root later earlier hearlier hlaterRoot
  have hroot : ∀ vertex : Fin N, vertex.val < R → vertex ∈ A.pathUnion a b :=
    fun vertex hvertex => (A.mem_pathUnion a b vertex).mpr (Or.inl hvertex)
  have hsubset : ({earlier,later} : Finset (Fin N)) ⊆ A.pathUnion a b := by
    intro vertex hvertex
    simp only [Finset.mem_insert,Finset.mem_singleton] at hvertex
    rcases hvertex with rfl | rfl
    · exact hroot _ hearlierRoot
    · exact hroot _ hlaterRoot
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,(reindexSet_card hsubset).trans
    (Finset.card_pair (ne_of_lt (A.seed.older_lt later earlier hearlier)))⟩
  intro vertex hvertex
  apply (mem_initialVertices _ _ _).mpr
  have hembedded := (mem_reindexSet _ _ _).mp hvertex
  have hembeddedRoot : ((A.pathUnion a b).orderEmbOfFin rfl vertex).val < R := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hembedded
    rcases hembedded with hearlierEq | hlaterEq
    · simpa only [hearlierEq] using hearlierRoot
    · simpa only [hlaterEq] using hlaterRoot
  let rootIndex : Fin (A.pathUnion a b).card :=
    ⟨((A.pathUnion a b).orderEmbOfFin rfl vertex).val,
      hembeddedRoot.trans_le (roots_le_card _ hR hroot)⟩
  have hequal : rootIndex = vertex := by
    apply ((A.pathUnion a b).orderEmbOfFin rfl).injective
    exact Fin.ext (orderEmb_initial _ hR hroot rootIndex hembeddedRoot)
  rw [← hequal]
  exact hembeddedRoot

end TriangleGrowth

abbrev wide_BoundedEmbeddedWitness {n : ℕ} (G : Graph n) (R d : ℕ) :=
  Σ q : WitnessDimensions R d,
    Σ E : {E : Graph q.val.1 // E ∈ wide_seedPatternChoices q.val.1 R},
      Σ w : IndexedWitnessCode E.val (dimensionBirth q) (suffixProjection q.property),
        {ψ : Fin q.val.1 ↪ Fin n // ψ ∈ graphEmbeddingSet (decodeWitnessPattern w).2 G}

noncomputable instance {n : ℕ} (G : Graph n) (R d : ℕ) :
    Fintype (wide_BoundedEmbeddedWitness G R d) := by
  classical
  unfold wide_BoundedEmbeddedWitness
  infer_instance

def wide_embeddedWitnessPaths {n R d : ℕ} {G : Graph n} (W : wide_BoundedEmbeddedWitness G R d) :
    List (Finset (Fin n) × Finset (Fin n)) × List (Finset (Fin n) × Finset (Fin n)) :=
  let q := W.1
  let w := W.2.2.1
  let ψ := W.2.2.2.val
  let key := indexedTriangleKey (dimensionBirth q) w.2.2.val ψ
  ((suffixProjection q.property w.1.1).elim [] (w.2.1.val.address key) |>.reverse,
   (suffixProjection q.property w.1.2).elim [] (w.2.1.val.address key) |>.reverse)

noncomputable def wide_embeddedWitnessRoots {n R d : ℕ} {G : Graph n}
    (W : wide_BoundedEmbeddedWitness G R d) : Graph n :=
  W.2.1.val.image (fun e => e.image W.2.2.2.val)

lemma wide_indexed_attachment_older {K s R : ℕ} {E : Graph K}
    {birth : Fin s → Fin K} (hb : ∀ i, (birth i).val = R+i.val)
    (hE : E ∈ wide_seedPatternChoices K R) (F : PathForest s)
    (f : Fin s → Finset (Fin K)) (hf : f ∈ indexedAttachmentFamily E birth F) :
    ∀ i, ∀ x ∈ f i, x.val < (birth i).val := by
  have hvalid := (mem_indexedAttachmentFamily E birth F f).mp hf
  intro i
  induction i using (measure (fun i : Fin s => i.val)).wf.induction with
  | h i ih =>
    intro x hx
    have hi := hvalid.2 i
    cases hp : F.parent i with
    | none =>
      rw [hp] at hi
      have he : f i ∈ rootEdgeUniverse K R := (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hi
      have hxr := (mem_initialVertices K R x).mp ((Finset.mem_powersetCard.mp he).1 hx)
      rw [hb]
      omega
    | some p =>
      rw [hp] at hi
      obtain ⟨u,hu,he⟩ := hi
      rw [he] at hx
      have hpi := F.property i p hp
      have hu' := ih p hpi u hu
      have hbirth : (birth p).val < (birth i).val := by
        rw [hb p,hb i]
        omega
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hbirth
      · have he := Finset.mem_singleton.mp hx
        subst x
        exact lt_trans hu' hbirth

lemma wide_indexed_triangle_key_injective {n K s R : ℕ} {E : Graph K}
    {birth : Fin s → Fin K} (hb : ∀ i, (birth i).val = R+i.val)
    (hE : E ∈ wide_seedPatternChoices K R) (F : PathForest s)
    (f : Fin s → Finset (Fin K)) (hf : f ∈ indexedAttachmentFamily E birth F)
    (ψ : Fin K ↪ Fin n) : Function.Injective (indexedTriangleKey birth f ψ) := by
  intro i j he
  have hi : ψ (birth i) ∈ (indexedTriangleKey birth f ψ j).2 := by
    rw [← he]
    exact Finset.mem_insert_self _ _
  have hj : ψ (birth j) ∈ (indexedTriangleKey birth f ψ i).2 := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have hle (a b : Fin s) (h : ψ (birth a) ∈ (indexedTriangleKey birth f ψ b).2) :
      a.val ≤ b.val := by
    change ψ (birth a) ∈ insert (ψ (birth b)) ((f b).image ψ) at h
    rcases Finset.mem_insert.mp h with h | h
    · have hh := congrArg Fin.val (ψ.injective h)
      rw [hb a,hb b] at hh
      omega
    · obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp h
      have hxe' := ψ.injective hxe
      subst x
      have hh := wide_indexed_attachment_older hb hE F f hf b (birth a) hx
      rw [hb a,hb b] at hh
      omega
  exact Fin.ext (Nat.le_antisymm (hle i j hi) (hle j i hj))


lemma wide_embeddedWitness_path_size {n R d : ℕ} {G : Graph n}
    (W : wide_BoundedEmbeddedWitness G R d) :
    let p := (wide_embeddedWitnessPaths W).1
    let q := (wide_embeddedWitnessPaths W).2
    (splitQueryPaths p q).1.length + (splitQueryPaths p q).2.1.length +
      (splitQueryPaths p q).2.2.length = W.1.val.2.val := by
  let q := W.1
  let w := W.2.2.1
  let ψ := W.2.2.2.val
  let key := indexedTriangleKey (dimensionBirth q) w.2.2.val ψ
  have hk : Function.Injective key := wide_indexed_triangle_key_injective (fun _ => rfl)
    W.2.1.property w.2.1.val w.2.2.val w.2.2.property ψ
  exact w.2.1.val.two_mark_exact_size hk _ _ w.2.1.property

lemma wide_embeddedWitness_factorial_weight {n R d : ℕ} {G : Graph n}
    (W : wide_BoundedEmbeddedWitness G R d) {x : ℝ} (hx : 0 ≤ x) :
    pairFactorialWeight x (wide_embeddedWitnessPaths W).1 (wide_embeddedWitnessPaths W).2 ≤
      (3*x)^W.1.val.2.val / (W.1.val.2.val.factorial : ℝ) := by
  unfold pairFactorialWeight
  have hh := total_three_segment_weight_le hx
    (splitQueryPaths (wide_embeddedWitnessPaths W).1 (wide_embeddedWitnessPaths W).2).1.length
    (splitQueryPaths (wide_embeddedWitnessPaths W).1 (wide_embeddedWitnessPaths W).2).2.1.length
    (splitQueryPaths (wide_embeddedWitnessPaths W).1 (wide_embeddedWitnessPaths W).2).2.2.length
  dsimp only
  rw [wide_embeddedWitness_path_size W] at hh ⊢
  exact hh

theorem wide_prefix_short_suppression (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    prefixTemplateFactor n C * prefixDensity n ≤ (prefixD n ^ 90)⁻¹ := by
  filter_upwards [prefixTemplateFactor_mixed_gain C 90 (by norm_num),
    prefix_scales_eventually_pos] with n hm hp
  have hD : 0 < prefixD n ^ 90 := pow_pos (by linarith [hp.2]) _
  rw [← one_div,(le_div_iff₀ hD)]
  simpa only [mul_assoc] using hm

theorem wide_prefix_long_suppression (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    prefixTemplateFactor n C ≤ (2 * prefixD n)^100 / prefixD n^90 := by
  filter_upwards [prefixTemplateFactor_le_D_power C 10 (by norm_num),
    prefix_scales_eventually_pos] with n hκ hp
  have hD : 0 < prefixD n := by linarith [hp.2]
  apply (le_div_iff₀ (pow_pos hD 90)).mpr
  calc
    _ ≤ prefixD n^10 * prefixD n^90 := mul_le_mul_of_nonneg_right hκ (by positivity)
    _ = prefixD n^100 := by rw [← pow_add]
    _ ≤ (2 * prefixD n)^100 :=
      pow_le_pow_left₀ hD.le (by linarith) _

end OAI.SharpTerminalLeave
