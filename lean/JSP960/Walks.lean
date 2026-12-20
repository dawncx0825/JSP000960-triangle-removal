import JSP960.BadWords
import JSP960.SixUpper
import JSP960.ForkMoment

/-! All length-six closed walks, including those with repeated vertices. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}

def walks (G : Graph n) := Finset.univ.filter (Walk G)

lemma walk_sub {G H : Graph n} (hh : H ⊆ G) {x : Word n} (hx : Walk H x) : Walk G x :=
  fun i => hh (hx i)

lemma unexceptional {G : Graph n} {x : Word n} (hx : Walk G x) (hn : x ∉ exceptions G) :
    ∀ i, ¬ badAt G i x := by
  intro i hb
  exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hx,hb⟩⟩)

lemma simple_word {G : Graph n} (hG : G ⊆ completeGraph n) {x : Word n} (hx : Walk G x)
    (hn : ∀ i, ¬ badAt G i x) : Function.Injective x := by
  have h₁ (i : Fin 6) : x i ≠ x (i+1) := by
    intro h
    have hc := mem_completeGraph.mp (hG (hx i))
    simp [h] at hc
  have h₂ (i : Fin 6) : x i ≠ x (i+2) := fun h => hn i (Or.inl h)
  have h₃ (i : Fin 6) : x i ≠ x (i+3) := by
    intro h
    apply hn i
    right
    rw [h,Finset.pair_comm]
    have he : i+3 = (i+2)+1 := by rw [add_assoc]; rfl
    rw [he]
    exact hx (i+2)
  have offsets : ∀ i j : Fin 6, i ≠ j → j = i+1 ∨ j = i+2 ∨ j = i+3 ∨
      i = j+1 ∨ i = j+2 := by decide
  intro i j h
  by_contra ne
  rcases offsets i j ne with rfl|rfl|rfl|rfl|rfl
  · exact h₁ _ h
  · exact h₂ _ h
  · exact h₃ _ h
  · exact h₁ _ h.symm
  · exact h₂ _ h.symm

lemma valid_word {G : Graph n} {x : Fin 6 ↪ Fin n} (hx : Walk G x) :
    queries x ⊆ G := by
  have he : ∀ e ∈ hex, ∃ i : Fin 6, e = {i,i+1} := by decide
  intro e h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨i,rfl⟩ := he a ha
  simpa using hx i

set_option maxRecDepth 4000 in
lemma chord : ∀ e ∈ hex, ∀ f ∈ hex, e ≠ f → (e ∪ f).card ≤ 3 →
    ∃ i : Fin 6, i ∈ e ∪ f ∧ i+2 ∈ e ∪ f := by decide

lemma clean_word {G : Graph n} {x : Fin 6 ↪ Fin n} (hx : Walk G x)
    (hn : ∀ i, ¬ badAt G i x) : Clean G x := by
  refine ⟨valid_word hx,?_⟩
  intro T _
  unfold triangleHypergraph
  split
  · rename_i ht
    have hh := mem_triangles.mp ht
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨heT,heQ⟩ := Finset.mem_inter.mp he
    obtain ⟨hfT,hfQ⟩ := Finset.mem_inter.mp hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp heQ
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hfQ
    by_contra ne
    have hs : (a ∪ b).image x ⊆ T := by
      rw [Finset.image_union]
      exact Finset.union_subset (Finset.mem_powersetCard.mp heT).1
        (Finset.mem_powersetCard.mp hfT).1
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ x.injective,hh.1] at hc
    obtain ⟨i,hi,hj⟩ := chord a ha b hb (fun h => ne (congrArg _ h)) hc
    apply hn i
    right
    apply hh.2
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.insert_subset_iff.mpr ⟨hs (Finset.mem_image_of_mem _ hi),
      Finset.singleton_subset_iff.mpr (hs (Finset.mem_image_of_mem _ hj))⟩,
      Finset.card_pair (x.injective.ne (by fin_cases i <;> decide))⟩
  · simp

lemma split_walks {G H : Graph n} (hG : G ⊆ completeGraph n) (hh : H ⊆ G) :
    (walks H).card ≤ (exceptions G).card +
      ((copies G).filter fun x => queries x ⊆ H).card := by
  let S := (copies G).filter fun x => queries x ⊆ H
  have hs : walks H ⊆ exceptions G ∪ S.image (fun x : Fin 6 ↪ Fin n => (x : Word n)) := by
    intro w hw
    by_cases he : w ∈ exceptions G
    · exact Finset.mem_union_left _ he
    have h := (Finset.mem_filter.mp hw).2
    have hg := walk_sub hh h
    have hn := unexceptional hg he
    let x : Fin 6 ↪ Fin n := ⟨w,simple_word hG hg hn⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,clean_word (x := x) hg hn⟩,
        valid_word (x := x) h⟩,rfl⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

def traceSix (H : Graph n) : ℝ := (walks H).card

lemma mean_walks (G : Graph n) (hG : G ⊆ completeGraph n) :
    pmfMean (finish G) traceSix ≤ (exceptions G).card +
      ∑ x ∈ copies G, focusSurvival G (queries x) := by
  have hf (x : Fin 6 ↪ Fin n) :
      focusSurvival G (queries x) = pmfMean (finish G)
        (fun H => if queries x ⊆ H then 1 else 0) := by
    rw [focusSurvival,trueProbability_map]
    simp only [decide_eq_true_eq,pmfMean]
  simp_rw [hf,← mean_finset]
  rw [← pmfMean_const (finish G) ((exceptions G).card : ℝ),← pmfMean_add]
  apply pmfMean_mono
  intro H hH
  rw [Finset.sum_boole]
  unfold traceSix
  exact_mod_cast split_walks hG (finish_support_subset hH)

end
end JSP960.Six
