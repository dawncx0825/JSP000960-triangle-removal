import OAI.Combinatorics.TriangleRemoval.Main

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

/-- A listing in which each vertex has at most one earlier neighbour. -/
def ForestOrder {V : Type*} [DecidableEq V] {N : ℕ} (R : ℕ) (label : Fin N → V)
    (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧
  ∀ v x y, (v : Fin N).val < R → x < v → y < v →
    {label x,label v} ∈ E → {label y,label v} ∈ E → label x = label y

def seedVertices {n : ℕ} (E : Graph n) : Finset (Fin n) := E.biUnion id

def ForestSeed {n : ℕ} (E : Graph n) : Prop :=
  ∃ e : Fin (seedVertices E).card ≃ ↥(seedVertices E),
    ForestOrder (seedVertices E).card (fun i => (e i).val) E

noncomputable def seedListing {n : ℕ} (E : Graph n) :
    Fin (seedVertices E).card ≃ ↥(seedVertices E) :=
  if h : ForestSeed E then h.choose else (seedVertices E).equivFin.symm

lemma star_forest_seed {n : ℕ} {E : Graph n} (h : ∀ e ∈ E, e.card = 2)
    (z : Fin n) (hz : z ∈ seedVertices E) (ha : ∀ e ∈ E, z ∈ e) : ForestSeed E := by
  let V := seedVertices E
  let w : V := ⟨z,hz⟩
  let i₀ : Fin V.card := ⟨0,Finset.card_pos.mpr ⟨z,hz⟩⟩
  let e := (Equiv.swap i₀ (V.equivFin w)).trans V.equivFin.symm
  have h₀ : e i₀ = w := by simp [e]
  refine ⟨e,h,?_⟩
  intro v x y _ hx _ h₁ h₂
  have hne : (e v).val ≠ z := by
    intro he
    have hv : v = i₀ := e.injective ((Subtype.ext he : e v = w).trans h₀.symm)
    exact (Nat.not_lt_zero x.val) (show x.val < i₀.val from hv ▸ hx)
  have unit (u : Fin V.card) (hu : {(e u).val,(e v).val} ∈ E) : (e u).val = z :=
    ((Finset.mem_insert.mp (ha _ hu)).resolve_right
      (fun hh => hne (Finset.mem_singleton.mp hh).symm)).symm
  exact (unit x h₁).trans (unit y h₂).symm

namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)

noncomputable def forest_rootLabel (i : Fin F.rootCount) : Fin n := (seedListing c.focus i).val

lemma forest_rootLabel_injective : Function.Injective F.forest_rootLabel := by
  intro i j he
  exact (seedListing c.focus).injective (Subtype.ext he)

lemma forest_rootLabel_covers (x : Fin n) (hx : x ∈ F.rootSet) :
    ∃ i : Fin F.rootCount, F.forest_rootLabel i = x := by
  refine ⟨(seedListing c.focus).symm ⟨x,hx⟩,?_⟩
  exact congrArg Subtype.val ((seedListing c.focus).apply_symm_apply ⟨x,hx⟩)

noncomputable def forest_vertexLabel (v : Fin F.vertexCount) : Fin n :=
  if hv : v.val < F.rootCount then F.forest_rootLabel ⟨v.val,hv⟩
  else F.newVertex (F.callIndex v (Nat.le_of_not_gt hv)) (F.callIndex_nonroot v _)

lemma forest_vertexLabel_root (v : Fin F.vertexCount) (hv : v.val < F.rootCount) :
    F.forest_vertexLabel v = F.forest_rootLabel ⟨v.val,hv⟩ := dite_eq_left hv

lemma forest_vertexLabel_birth (i : Fin F.size) (hi : i ≠ F.root) :
    F.forest_vertexLabel (F.birthIndex i hi) = F.newVertex i hi := by
  rw [forest_vertexLabel,dite_eq_right (Nat.not_lt.mpr (F.birthIndex_nonroot i hi))]
  simp only [callIndex_birthIndex]

lemma forest_vertexLabel_injective_roots : Set.InjOn F.forest_vertexLabel {v | v.val < F.rootCount} := by
  intro v hv w hw he
  rw [F.forest_vertexLabel_root v hv,F.forest_vertexLabel_root w hw] at he
  exact Fin.ext (congrArg (fun i : Fin F.rootCount => i.val) (F.forest_rootLabel_injective he))

lemma forest_vertexLabel_covers (e : Finset (Fin n)) (he : e ∈ c.focus) (x : Fin n) (hx : x ∈ e) :
    ∃ v : Fin F.vertexCount, v.val < F.rootCount ∧ F.forest_vertexLabel v = x := by
  have hxr : x ∈ F.rootSet := Finset.mem_biUnion.mpr ⟨e,he,hx⟩
  obtain ⟨i,hi⟩ := F.forest_rootLabel_covers x hxr
  have hib : i.val < F.vertexCount := by
    have hh := i.isLt
    unfold vertexCount
    omega
  refine ⟨⟨i.val,hib⟩,i.isLt,?_⟩
  rw [F.forest_vertexLabel_root _ i.isLt]
  exact hi


lemma rootOrder (hM : ForestSeed c.focus) : ForestOrder F.rootCount F.forest_vertexLabel c.focus := by
  have he : ForestOrder (seedVertices c.focus).card
      (fun i => (seedListing c.focus i).val) c.focus := by
    unfold seedListing
    rw [dite_eq_left hM]
    exact hM.choose_spec
  refine ⟨he.1,?_⟩
  intro v x y hv hx hy h₁ h₂
  have hx' : x.val < F.rootCount := lt_trans hx hv
  have hy' : y.val < F.rootCount := lt_trans hy hv
  rw [F.forest_vertexLabel_root _ hx',F.forest_vertexLabel_root _ hv] at h₁
  rw [F.forest_vertexLabel_root _ hy',F.forest_vertexLabel_root _ hv] at h₂
  rw [F.forest_vertexLabel_root _ hx',F.forest_vertexLabel_root _ hy']
  exact he.2 ⟨v.val,hv⟩ ⟨x.val,hx'⟩ ⟨y.val,hy'⟩ hv hx hy h₁ h₂

lemma forest_vertexLabel_nonroot (v : Fin F.vertexCount) (hv : F.rootCount ≤ v.val) :
    F.forest_vertexLabel v = F.newVertex (F.callIndex v hv) (F.callIndex_nonroot v hv) := by
  rw [forest_vertexLabel,dite_eq_right (Nat.not_lt.mpr hv)]

lemma forest_newTriangle (v : Fin F.vertexCount) (hv : F.rootCount ≤ v.val) :
    insert (F.forest_vertexLabel v) (F.attachment v) =
      (F.incoming (F.callIndex v hv) (F.callIndex_nonroot v hv)).2 := by
  rw [F.forest_vertexLabel_nonroot v hv,F.attachment_nonroot v hv]
  exact (F.newVertex_spec _ _).2.symm

lemma forest_attachments_distinct (v w : Fin F.vertexCount) (hv : F.rootCount ≤ v.val)
    (hw : F.rootCount ≤ w.val) (hp : F.birthParent v = F.birthParent w)
    (ha : F.attachment v = F.attachment w) (hl : F.forest_vertexLabel v = F.forest_vertexLabel w) : v = w := by
  have hpa := F.birthParent_eq v w hv hw hp
  have he : F.incoming (F.callIndex v hv) (F.callIndex_nonroot v hv) =
      F.incoming (F.callIndex w hw) (F.callIndex_nonroot w hw) := by
    apply Prod.ext
    · simpa only [F.attachment_nonroot v hv,F.attachment_nonroot w hw] using ha
    · rw [← F.forest_newTriangle v hv,← F.forest_newTriangle w hw,ha,hl]
  have hi := F.incoming_unique _ _ (F.callIndex_nonroot v hv) (F.callIndex_nonroot w hw) hpa he
  have hvw : F.birthIndex (F.callIndex v hv) (F.callIndex_nonroot v hv) =
      F.birthIndex (F.callIndex w hw) (F.callIndex_nonroot w hw) := by
    congr 1
  simpa only [F.birthIndex_callIndex] using hvw

end RecordedCallForest

noncomputable def forest_matchingSeed {V : Type*} [DecidableEq V] {N R : ℕ}
    (label : Fin N → V) (E : Finset (Finset V)) (hE : ForestOrder R label E)
    (hi : Set.InjOn label {v | v.val < R}) : BirthGraph N where
  older v := Finset.univ.filter (fun u => v.val < R ∧ u < v ∧ {label u,label v} ∈ E)
  older_lt := by
    intro v u hu
    exact (Finset.mem_filter.mp hu).2.2.1
  older_card := by
    intro v
    apply (Finset.card_le_one.mpr ?_).trans (show 1 ≤ 2 by omega)
    intro x hx y hy
    obtain ⟨_,hv,hxv,hxe⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,_,hyv,hye⟩ := Finset.mem_filter.mp hy
    apply hi (show x.val < R by exact lt_trans hxv hv)
      (show y.val < R by exact lt_trans hyv hv)
    exact hE.2 v x y hv hxv hyv hxe hye

section MatchingSeed
variable {V : Type*} [DecidableEq V] {N R : ℕ}
variable (label : Fin N → V) (E : Finset (Finset V)) (hE : ForestOrder R label E)
variable (hi : Set.InjOn label {v | v.val < R})

@[simp] lemma forest_matchingSeed_mem_older (v u : Fin N) :
    u ∈ (forest_matchingSeed label E hE hi).older v ↔
      v.val < R ∧ u < v ∧ {label u,label v} ∈ E := by
  simp only [forest_matchingSeed,Finset.mem_filter,Finset.mem_univ,true_and]

lemma forest_matchingSeed_small (v : Fin N) : ((forest_matchingSeed label E hE hi).older v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hv,hxv,hxe⟩ := (forest_matchingSeed_mem_older _ _ _ _ _ _).mp hx
  obtain ⟨_,hyv,hye⟩ := (forest_matchingSeed_mem_older _ _ _ _ _ _).mp hy
  exact hi (show x.val < R by exact lt_trans hxv hv)
      (show y.val < R by exact lt_trans hyv hv) (hE.2 v x y hv hxv hyv hxe hye)

lemma forest_matchingSeed_root (v u : Fin N) (hu : u ∈ (forest_matchingSeed label E hE hi).older v) :
    u.val < R := by
  obtain ⟨hv,huv,_⟩ := (forest_matchingSeed_mem_older _ _ _ _ _ _).mp hu
  exact lt_trans huv hv

lemma forest_matchingSeed_labels (G : SimpleGraph V)
    (hl : ∀ e ∈ E, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y)
    (v u : Fin N) (hu : u ∈ (forest_matchingSeed label E hE hi).older v) :
    G.Adj (label u) (label v) := by
  obtain ⟨hv,huv,he⟩ := (forest_matchingSeed_mem_older _ _ _ _ _ _).mp hu
  have hne : label u ≠ label v := fun h => (ne_of_lt huv) (hi (show u.val < R from lt_trans huv hv) hv h)
  exact hl _ he _ (by simp) _ (by simp) hne

lemma forest_matchingSeed_covers
    (hc : ∀ e ∈ E, ∀ x ∈ e, ∃ v : Fin N, v.val < R ∧ label v = x)
    (e : Finset V) (he : e ∈ E) :
    ∃ x y : Fin N, x.val < R ∧ y.val < R ∧
      (forest_matchingSeed label E hE hi).graph.Adj x y ∧ e = {label x,label y} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (hE.1 e he)
  obtain ⟨x,hx,hxa⟩ := hc _ he a (by simp)
  obtain ⟨y,hy,hyb⟩ := hc _ he b (by simp)
  have hxy : x ≠ y := fun heq => hab ((hxa.symm.trans (congrArg label heq)).trans hyb)
  refine ⟨x,y,hx,hy,?_,by rw [hxa,hyb]⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact Or.inl ((forest_matchingSeed_mem_older _ _ _ _ _ _).mpr ⟨hy,hlt,by simpa [hxa,hyb] using he⟩)
  · exact Or.inr ((forest_matchingSeed_mem_older _ _ _ _ _ _).mpr ⟨hx,hgt,by
      simpa [hxa,hyb,Finset.pair_comm] using he⟩)

end MatchingSeed
namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)

lemma forest_root_edges_adj (hM : ForestSeed c.focus) (hG : c.focus ⊆ G) :
    ∀ e ∈ c.focus, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (lookupGraph G).Adj x y := by
  intro e he x hx y hy hne
  refine ⟨hne,?_⟩
  have hp : ({x,y} : Finset (Fin n)) = e := Finset.eq_of_subset_of_card_le
    (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hx hy)
    (by rw [hM.choose_spec.1 e he,Finset.card_pair hne])
  rw [hp]
  exact hG he

noncomputable def forest_toTriangleGrowth (hM : ForestSeed c.focus) (hG : c.focus ⊆ G) :
    TriangleGrowth (lookupGraph G) F.vertexCount F.rootCount where
  label := F.forest_vertexLabel
  seed := forest_matchingSeed F.forest_vertexLabel c.focus (F.rootOrder hM) F.forest_vertexLabel_injective_roots
  seed_small := fun v _ => forest_matchingSeed_small _ _ _ _ v
  seed_root := fun v u hu _ => forest_matchingSeed_root _ _ _ _ v u hu
  seed_labels := fun v _ u hu => forest_matchingSeed_labels _ _ _ _ (lookupGraph G)
    (forest_root_edges_adj hM hG) v u hu
  roots_injective := F.forest_vertexLabel_injective_roots
  attach := F.attachment
  parent := F.birthParent
  parent_lt := by
    intro v p hv hp
    obtain ⟨hh,rfl⟩ := F.birthParent_some v p hv hp
    have ht := F.birthIndex_lt _ _ hh (F.callIndex_nonroot v hv)
      (F.parent_lt (F.callIndex v hv) (F.callIndex_nonroot v hv))
    simpa only [F.birthIndex_callIndex] using ht
  parent_nonroot := by
    intro v p hv hp
    obtain ⟨hh,rfl⟩ := F.birthParent_some v p hv hp
    exact F.birthIndex_nonroot _ hh
  attach_card := by
    intro v hv
    rw [F.attachment_nonroot v hv]
    exact F.incoming_card _ _
  new_label := by
    intro v hv
    rw [F.attachment_nonroot v hv,F.forest_vertexLabel_nonroot v hv]
    exact (F.newVertex_spec _ _).1
  triangle := by
    intro v hv
    rw [F.forest_newTriangle v hv]
    exact lookupGraph_triangle (F.incoming_graph _ _).2.1
  root_attach := by
    intro v hv hp
    have hm := (F.incoming_graph (F.callIndex v hv) (F.callIndex_nonroot v hv)).1
    rw [F.birthParent_none v hv hp,F.root_eq] at hm
    rw [F.attachment_nonroot v hv]
    exact forest_matchingSeed_covers _ _ _ _ (F.forest_vertexLabel_covers) _ hm
  child_attach := by
    intro v p hv hp
    obtain ⟨hh,rfl⟩ := F.birthParent_some v p hv hp
    rw [F.attachment_nonroot v hv,F.forest_vertexLabel_birth,F.attachment_birth]
    exact ⟨(F.incoming_of_nonroot_parent _ _ hh).1,
      (F.incoming_of_nonroot_parent _ _ hh).2.1⟩
  omission := by
    intro v p hv hp
    obtain ⟨hh,rfl⟩ := F.birthParent_some v p hv hp
    rw [F.forest_newTriangle v hv,F.forest_vertexLabel_birth,F.attachment_birth,
      ← (F.newVertex_spec _ hh).2]
    exact (F.incoming_of_nonroot_parent _ _ hh).2.2
  distinct_children := F.forest_attachments_distinct

theorem forest_toTriangleGrowth_spawnRules (hM : ForestSeed c.focus) (hG : c.focus ⊆ G) :
    (F.forest_toTriangleGrowth hM hG).birthGraph.SpawnRules (lookupGraph G) F.forest_vertexLabel :=
  (F.forest_toTriangleGrowth hM hG).spawnRules

end RecordedCallForest
section MatchingSeedEdgeCount
variable {V : Type*} [DecidableEq V] {N R : ℕ}
variable (label : Fin N → V) (E : Finset (Finset V)) (hE : ForestOrder R label E)
variable (hi : Set.InjOn label {v | v.val < R})

lemma forest_matchingSeed_edge_roots (Z : Finset (Fin N)) {e : Finset (Fin N)}
    (he : e ∈ (forest_matchingSeed label E hE hi).backEdges Z) :
    ∀ x ∈ e, x.val < R := by
  obtain ⟨v,_,u,hu,rfl⟩ := BirthGraph.backEdges_mem_pair _ he
  obtain ⟨hv,huv,_⟩ := (forest_matchingSeed_mem_older label E hE hi v u).mp hu
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact lt_trans huv hv
  · simpa only [Finset.mem_singleton] using (Finset.mem_singleton.mp hx ▸ hv)

lemma forest_matchingSeed_edge_image (Z : Finset (Fin N)) {e : Finset (Fin N)}
    (he : e ∈ (forest_matchingSeed label E hE hi).backEdges Z) : e.image label ∈ E := by
  obtain ⟨v,_,u,hu,rfl⟩ := BirthGraph.backEdges_mem_pair _ he
  simpa only [Finset.image_insert,Finset.image_singleton] using
    ((forest_matchingSeed_mem_older label E hE hi v u).mp hu).2.2

theorem forest_matchingSeed_edge_count (Z : Finset (Fin N)) :
    ((forest_matchingSeed label E hE hi).backEdges Z).card ≤ E.card := by
  classical
  let S := (forest_matchingSeed label E hE hi).backEdges Z
  have hinj : Set.InjOn (Finset.image label) S := by
    intro e he f hf hEq
    have heR := forest_matchingSeed_edge_roots label E hE hi Z he
    have hfR := forest_matchingSeed_edge_roots label E hE hi Z hf
    apply Finset.Subset.antisymm
    · intro x hx
      have hxI : label x ∈ f.image label := hEq ▸ Finset.mem_image_of_mem label hx
      obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hxI
      exact hi (hfR y hy) (heR x hx) hxy ▸ hy
    · intro y hy
      have hyI : label y ∈ e.image label := hEq.symm ▸ Finset.mem_image_of_mem label hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hyI
      exact hi (heR x hx) (hfR y hy) hxy ▸ hx
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  exact forest_matchingSeed_edge_image label E hE hi Z hf

end MatchingSeedEdgeCount


theorem forest_matchingSeed_full_edge_count {V : Type*} [DecidableEq V] {N R : ℕ}
    (label : Fin N → V) (E : Finset (Finset V)) (hE : ForestOrder R label E)
    (hi : Set.InjOn label {v | v.val < R})
    (hc : ∀ e ∈ E, ∀ x ∈ e, ∃ v : Fin N, v.val < R ∧ label v = x) :
    ((forest_matchingSeed label E hE hi).backEdges (Finset.univ.filter (fun v => v.val < R))).card = E.card := by
  classical
  apply Nat.le_antisymm (forest_matchingSeed_edge_count label E hE hi _)
  let S := (forest_matchingSeed label E hE hi).backEdges (Finset.univ.filter (fun v => v.val < R))
  have hsub : E ⊆ S.image (Finset.image label) := by
    intro e he
    obtain ⟨x,y,hx,hy,hxy,rfl⟩ := forest_matchingSeed_covers label E hE hi hc e he
    have hp : ({x,y} : Finset (Fin N)) ∈ S := by
      rcases hxy with hxy | hyx
      · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,
          Finset.mem_image.mpr ⟨x,hxy,rfl⟩⟩
      · have hh : ({y,x} : Finset (Fin N)) ∈ S := Finset.mem_biUnion.mpr
          ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,Finset.mem_image.mpr ⟨y,hyx,rfl⟩⟩
        simpa only [Finset.pair_comm] using hh
    exact Finset.mem_image.mpr ⟨{x,y},hp,by simp only [Finset.image_insert,Finset.image_singleton]⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)

lemma forest_growth_seed_card (hM : ForestSeed c.focus) (hG : c.focus ⊆ G) :
    ((F.forest_toTriangleGrowth hM hG).seed.backEdges (F.forest_toTriangleGrowth hM hG).roots).card = c.focus.card :=
  forest_matchingSeed_full_edge_count F.forest_vertexLabel c.focus (F.rootOrder hM) F.forest_vertexLabel_injective_roots F.forest_vertexLabel_covers


end RecordedCallForest
lemma forest_matchingSeed_full_image {V : Type*} [DecidableEq V] {N R : ℕ}
    (label : Fin N → V) (E : Finset (Finset V)) (hE : ForestOrder R label E)
    (hi : Set.InjOn label {v | v.val < R})
    (hc : ∀ e ∈ E, ∀ x ∈ e, ∃ v : Fin N, v.val < R ∧ label v = x) :
    ((forest_matchingSeed label E hE hi).backEdges (Finset.univ.filter (fun v => v.val < R))).image
      (Finset.image label) = E := by
  classical
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact forest_matchingSeed_edge_image label E hE hi _ hf
  · intro e he
    obtain ⟨x,y,hx,hy,hxy,rfl⟩ := forest_matchingSeed_covers label E hE hi hc e he
    have hp : ({x,y} : Finset (Fin N)) ∈
        (forest_matchingSeed label E hE hi).backEdges (Finset.univ.filter (fun v => v.val < R)) := by
      rcases hxy with hxy | hyx
      · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,
          Finset.mem_image.mpr ⟨x,hxy,rfl⟩⟩
      · have hh : ({y,x} : Finset (Fin N)) ∈
            (forest_matchingSeed label E hE hi).backEdges (Finset.univ.filter (fun v => v.val < R)) :=
          Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
            Finset.mem_image.mpr ⟨y,hyx,rfl⟩⟩
        simpa only [Finset.pair_comm] using hh
    exact Finset.mem_image.mpr ⟨{x,y},hp,by simp only [Finset.image_insert,Finset.image_singleton]⟩

namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)

lemma forest_growth_seed_image (hM : ForestSeed c.focus) (hG : c.focus ⊆ G) :
    ((F.forest_toTriangleGrowth hM hG).seed.backEdges (F.forest_toTriangleGrowth hM hG).roots).image
      (Finset.image (F.forest_toTriangleGrowth hM hG).label) = c.focus :=
  forest_matchingSeed_full_image F.forest_vertexLabel c.focus (F.rootOrder hM) F.forest_vertexLabel_injective_roots F.forest_vertexLabel_covers

end RecordedCallForest
namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)
variable (hM : ForestSeed c.focus) (hG : c.focus ⊆ G)

lemma forest_candidate_nonroot_exposed (i : Fin F.size) (hi : i ≠ F.root)
    (p : Finset (Fin n) × Finset (Fin n))
    (hp : p ∈ gridCandidates (triangleHypergraph G) (F.call i).focus (F.call i).parent) :
    (F.forest_toTriangleGrowth hM hG).birthGraph.ExposedAt (lookupGraph G) F.forest_vertexLabel
      (F.birthIndex i hi) p.2 := by
  let A := F.forest_toTriangleGrowth hM hG
  have hc := (graphCandidate_iff G _ _ _).mp hp
  have hf := hc.1
  rw [F.incoming_focus i hi] at hf
  obtain ⟨hediff,hepow⟩ := Finset.mem_erase.mp hf
  obtain ⟨hes,hec⟩ := Finset.mem_powersetCard.mp hepow
  have hes' : p.1 ⊆ insert (F.newVertex i hi) (F.incoming i hi).1 := by
    rw [← (F.newVertex_spec i hi).2]
    exact hes
  have hnew := fresh_mem_selected hec (F.incoming_card i hi) hes' hediff
  obtain ⟨z,hze,hzn⟩ := pair_has_other hec (F.newVertex i hi)
  have hza : z ∈ (F.incoming i hi).1 := (Finset.mem_insert.mp (hes' hze)).resolve_left hzn
  have hv := F.birthIndex_nonroot i hi
  have him : (A.older (F.birthIndex i hi)).image F.forest_vertexLabel = (F.incoming i hi).1 := by
    have hh := ((A.older_invariants (F.birthIndex i hi)).2 hv).2.1
    change (A.older (F.birthIndex i hi)).image F.forest_vertexLabel = F.attachment (F.birthIndex i hi) at hh
    exact hh.trans (F.attachment_birth i hi)
  have hfT := (Finset.mem_powersetCard.mp hc.2.2.1).1
  obtain ⟨u,hum,huz⟩ := Finset.mem_image.mp (him.symm ▸ hza)
  refine ⟨lookupGraph_triangle hc.2.1,⟨u,hum,?_,?_⟩,?_⟩
  · exact huz.symm ▸ hfT hze
  · rw [F.forest_vertexLabel_birth]
    exact hfT hnew
  · intro _ heq
    have hpar := hc.2.2.2
    rw [F.incoming_parent i hi] at hpar
    apply hpar
    apply congrArg some
    have hh := A.parentType_eq (F.birthIndex i hi) hv
    change A.birthGraph.parentType F.forest_vertexLabel (F.birthIndex i hi) =
      insert (F.forest_vertexLabel (F.birthIndex i hi)) (F.attachment (F.birthIndex i hi)) at hh
    rw [F.forest_vertexLabel_birth,F.attachment_birth,← (F.newVertex_spec i hi).2] at hh
    exact heq.trans hh

lemma forest_candidate_root_exposed (p : Finset (Fin n) × Finset (Fin n))
    (hp : p ∈ gridCandidates (triangleHypergraph G) c.focus c.parent) :
    ∃ v : Fin F.vertexCount, v.val < F.rootCount ∧
      (F.forest_toTriangleGrowth hM hG).birthGraph.ExposedAt (lookupGraph G) F.forest_vertexLabel v p.2 := by
  let A := F.forest_toTriangleGrowth hM hG
  have hc := (graphCandidate_iff G _ _ _).mp hp
  obtain ⟨x,y,hx,hy,hxy,he⟩ := forest_matchingSeed_covers F.forest_vertexLabel c.focus (F.rootOrder hM)
    F.forest_vertexLabel_injective_roots (F.forest_vertexLabel_covers) p.1 hc.1
  have hB : A.birthGraph.graph.Adj x y := (A.root_graph hx hy).mpr hxy
  have hfT := (Finset.mem_powersetCard.mp hc.2.2.1).1
  have hxT : F.forest_vertexLabel x ∈ p.2 := hfT (he ▸ by simp)
  have hyT : F.forest_vertexLabel y ∈ p.2 := hfT (he ▸ by simp)
  have hsmall (v : Fin F.vertexCount) (hv : v.val < F.rootCount) : (A.older v).card ≤ 1 := by
    rw [A.older_eq_seed hv]
    exact A.seed_small v hv
  rcases lt_or_gt_of_ne hB.ne with hlt | hgt
  · refine ⟨y,hy,lookupGraph_triangle hc.2.1,⟨x,(A.birthGraph.graph_adj_of_lt hlt).mp hB,hxT,hyT⟩,?_⟩
    intro hc2 _
    have hh := hsmall y hy
    change (A.older y).card = 2 at hc2
    omega
  · refine ⟨x,hx,lookupGraph_triangle hc.2.1,⟨y,(A.birthGraph.graph_adj_of_lt hgt).mp hB.symm,hyT,hxT⟩,?_⟩
    intro hc2 _
    have hh := hsmall x hx
    change (A.older x).card = 2 at hc2
    omega

end RecordedCallForest
namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)
variable (hM : ForestSeed c.focus) (hG : c.focus ⊆ G)

lemma forest_key_exposed (i : Fin F.size) (T : Finset (Fin n))
    (hT : T ∈ (F.call i).keys (triangleHypergraph G)) :
    ∃ v : Fin F.vertexCount,
      ((i = F.root ∧ v.val < F.rootCount) ∨ (∃ hi : i ≠ F.root, v = F.birthIndex i hi)) ∧
      (F.forest_toTriangleGrowth hM hG).birthGraph.ExposedAt (lookupGraph G) F.forest_vertexLabel v T := by
  obtain ⟨e,he⟩ := (F.call i).key_has_candidate (triangleHypergraph G) T hT
  by_cases hi : i = F.root
  · subst i
    rw [F.root_eq] at he
    obtain ⟨v,hv,hve⟩ := F.forest_candidate_root_exposed hM hG (e,T) he
    exact ⟨v,Or.inl ⟨rfl,hv⟩,hve⟩
  · exact ⟨F.birthIndex i hi,Or.inr ⟨hi,rfl⟩,F.forest_candidate_nonroot_exposed hM hG i hi (e,T) he⟩


end RecordedCallForest
namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)
variable (hM : ForestSeed c.focus) (hG : c.focus ⊆ G)

theorem forest_call_path_collision_witness (i j : Fin F.size) (hne : i ≠ j) (T : Finset (Fin n))
    (hi : T ∈ (F.call i).keys (triangleHypergraph G))
    (hj : T ∈ (F.call j).keys (triangleHypergraph G)) :
    ∃ a b : Fin F.vertexCount,
      (F.forest_toTriangleGrowth hM hG).birthGraph.ExtraEdge (lookupGraph G) F.forest_vertexLabel a b ∧
      Set.InjOn F.forest_vertexLabel ((F.forest_toTriangleGrowth hM hG).pathUnion a b) := by
  let A := F.forest_toTriangleGrowth hM hG
  obtain ⟨v,hv,hve⟩ := F.forest_key_exposed hM hG i T hi
  obtain ⟨w,hw,hwe⟩ := F.forest_key_exposed hM hG j T hj
  have hvw : v ≠ w := by
    rcases hv with ⟨hiv,hvr⟩ | ⟨hiv,rfl⟩ <;> rcases hw with ⟨hjw,hwr⟩ | ⟨hjw,rfl⟩
    · exact False.elim (hne (hiv.trans hjw.symm))
    · intro he
      have hh := F.birthIndex_nonroot j hjw
      rw [← he] at hh
      omega
    · intro he
      have hh := F.birthIndex_nonroot i hiv
      rw [he] at hh
      omega
    · exact fun he => hne (F.birthIndex_injective i j hiv hjw he)
  exact A.injective_path_collision hvw hve hwe

end RecordedCallForest

theorem forest_traced_graph_path_collision_witness {n : ℕ} (G : Graph n) (N d k : ℕ)
    (c : QueryCall (Finset (Fin n)) (Finset (Fin n)))
    (hM : ForestSeed c.focus) (hG : c.focus ⊆ G)
    (hc : c.Separated (triangleHypergraph G))
    (ν : Finset (Fin n) → PMF (Fin N))
    (z : (Bool × List (QueryCall (Finset (Fin n)) (Finset (Fin n)))) × List (Finset (Fin n)))
    (hz : z ∈ (ExposureTree.freshLog ν
      (tracedGridQuery (triangleHypergraph G) N d k c)).support)
    (hr : ExposureTree.repeats ∅ z.2 = true) :
    let F := extractCallForest (triangleHypergraph G) N d k c ν z hz
    ∃ a b : Fin F.vertexCount,
      (F.forest_toTriangleGrowth hM hG).birthGraph.ExtraEdge (lookupGraph G) F.forest_vertexLabel a b ∧
      Set.InjOn F.forest_vertexLabel ((F.forest_toTriangleGrowth hM hG).pathUnion a b) := by
  let F := extractCallForest (triangleHypergraph G) N d k c ν z hz
  obtain ⟨a,ha,b,hb,hab,T,haT,hbT⟩ := graph_query_repeat_addresses G N d k c hc ν hz hr
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  have hij : i ≠ j := fun he => hab (he ▸ rfl)
  exact F.forest_call_path_collision_witness hM hG i j hij T haT hbT

namespace RecordedCallForest
variable {n : ℕ} {G : Graph n} {c : QueryCall (Finset (Fin n)) (Finset (Fin n))}
variable (F : RecordedCallForest (triangleHypergraph G) c)

lemma forest_vertexCall_address (v : Fin F.vertexCount) (hv : F.rootCount ≤ v.val) :
    (F.call (F.vertexCall v)).address =
      (F.attachment v,insert (F.forest_vertexLabel v) (F.attachment v)) ::
        (F.call ((F.birthParent v).elim F.root F.vertexCall)).address := by
  rw [F.vertexCall_nonroot v hv,F.birthParent_vertexCall v hv,
    F.forest_newTriangle v hv,F.attachment_nonroot v hv]
  exact congrArg QueryCall.address (F.incoming_spec _ _).2

lemma forest_vertexCall_address_empty_root (hc : c.address = [])
    (v : Fin F.vertexCount) (hv : F.rootCount ≤ v.val) :
    (F.call (F.vertexCall v)).address =
      (F.attachment v,insert (F.forest_vertexLabel v) (F.attachment v)) ::
        (F.birthParent v).elim [] (fun p => (F.call (F.vertexCall p)).address) := by
  rw [F.forest_vertexCall_address v hv]
  cases F.birthParent v <;> simp only [Option.elim_none,Option.elim_some,F.root_eq,hc]

lemma forest_decoded_path_address (hM : ForestSeed c.focus) (hG : c.focus ⊆ G)
    (hc : c.address = []) (a b : Fin F.vertexCount)
    (hR : F.rootCount ≤ F.vertexCount)
    (hi : Set.InjOn F.forest_vertexLabel ((F.forest_toTriangleGrowth hM hG).pathUnion a b))
    (i : Fin ((F.forest_toTriangleGrowth hM hG).pathSuffix a b F.rootCount).card) :
    let A := F.forest_toTriangleGrowth hM hG
    (A.pathForest a b).address
      (indexedTriangleKey (A.pathBirthIndex a b hR) (A.pathAttachments a b hR)
        (A.pathAssignment a b hi)) i =
      (F.call (F.vertexCall ((A.pathSuffix a b F.rootCount).orderEmbOfFin rfl i))).address := by
  dsimp only
  let A := F.forest_toTriangleGrowth hM hG
  apply PathForest.address_unique
  intro j
  rw [A.indexedTriangleKey_actual a b hR hi j]
  have hv : F.rootCount ≤ ((A.pathSuffix a b F.rootCount).orderEmbOfFin rfl j).val :=
    ((A.mem_pathSuffix a b _ F.rootCount).mp
      ((A.pathSuffix a b F.rootCount).orderEmbOfFin_mem rfl j)).2
  rw [F.forest_vertexCall_address_empty_root hc _ hv]
  congr 1
  cases hp : (A.pathForest a b).parent j with
  | none =>
    have he := (A.pathForest_parent_none a b j).mp hp
    change F.birthParent _ = none at he
    rw [he]
    rfl
  | some k =>
    have he := (A.pathForest_parent_some a b j k).mp hp
    change F.birthParent _ = some _ at he
    rw [he]
    rfl

lemma forest_decoded_mark_address (hM : ForestSeed c.focus) (hG : c.focus ⊆ G)
    (hc : c.address = []) (a b : Fin F.vertexCount)
    (hR : F.rootCount ≤ F.vertexCount)
    (hi : Set.InjOn F.forest_vertexLabel ((F.forest_toTriangleGrowth hM hG).pathUnion a b))
    (x : Fin F.vertexCount) (hx : x ∈ (F.forest_toTriangleGrowth hM hG).pathUnion a b) :
    let A := F.forest_toTriangleGrowth hM hG
    (suffixProjection (A.path_card_split a b hR) (A.pathIndex a b x hx)).elim []
      ((A.pathForest a b).address
        (indexedTriangleKey (A.pathBirthIndex a b hR) (A.pathAttachments a b hR)
          (A.pathAssignment a b hi))) = (F.call (F.vertexCall x)).address := by
  dsimp only
  let A := F.forest_toTriangleGrowth hM hG
  rw [A.path_mark_projection a b hR x hx,PathForest.restrictMark]
  split_ifs with hn
  · simp only [Option.elim_some]
    rw [F.forest_decoded_path_address hM hG hc a b hR hi]
    rw [PathForest.embed_index]
  · have hv : x.val < F.rootCount := by
      by_contra h
      exact hn ((A.mem_pathSuffix a b x F.rootCount).mpr ⟨hx,by omega⟩)
    rw [F.vertexCall_root x hv,F.root_eq,hc]
    rfl

end RecordedCallForest

end OAI.SharpTerminalLeave
