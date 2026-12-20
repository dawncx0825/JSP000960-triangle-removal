import JSP960.VisitOrder
open OAI.SharpTerminalLeave OAI.SharpTerminalLeave.ExposureTree
open scoped Classical
namespace JSP960

/-- It suffices to test one or two summands for a repeated request. -/
lemma sum_at_most_one {A : Type} [DecidableEq A] (S : Finset A) (f : A → ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, (∑ x ∈ ({a,b} : Finset A), f x) ≤ 1) :
    (∑ x ∈ S, f x) ≤ 1 := by
  by_cases hp : ∃ x ∈ S, 0 < f x
  · obtain ⟨x,hx,hh⟩ := hp
    rw [Finset.sum_eq_single_of_mem x hx]
    · simpa using h x hx x hx
    · intro b hb hne
      have ht := h b hb x hx
      rw [Finset.sum_pair hne] at ht
      omega
  · push Not at hp
    rw [Finset.sum_eq_zero (fun a ha => Nat.eq_zero_of_le_zero (hp a ha))]
    norm_num

section
variable {I K : Type} [Fintype K] [DecidableEq K] [DecidableEq I] {N : ℕ}
    (H : K → Finset I) (ω : K → Fin N) (d k : ℕ)

noncomputable def subquery (p : (I × K) × Fin N) : ExposureTree K (Fin N) Bool :=
  if p.2.val < k then gridQueryDepth H N d p.2.val ((H p.1.2).erase p.1.1) (some p.1.2)
  else .done false

noncomputable def demand (t : K) (S : Finset (I × K)) (a : I × K) : ℕ :=
  (if a.2 = t then 1 else 0) +
  if due ω (fun x => (ω x.2).val) (fun x => subquery H d k (x,ω x.2)) S a then
    visits ω t (subquery H d k (a,ω a.2)) else 0

lemma demand_anti (t : K) {S T : Finset (I × K)} (hst : S ⊆ T) (a : I × K) :
    demand H ω d k t T a ≤ demand H ω d k t S a := by
  unfold demand
  apply Nat.add_le_add_left
  split
  · rename_i hh
    split
    · exact le_rfl
    · rename_i hn
      exact (hn (fun b hb => hh b (hst hb))).elim
  · exact Nat.zero_le _

lemma visits_grid (t : K) (E : Finset I) (p : Option K)
    (hi : Set.InjOn (fun a : I × K => (ω a.2).val) (gridCandidates H E p)) :
    visits ω t (gridQueryDepth H N (d+1) k E p) =
      ∑ a ∈ gridCandidates H E p, demand H ω d k t (gridCandidates H E p) a := by
  rw [gridQueryDepth,visits_bind,visits_expose,Finset.sum_map_toList,evaluate_exposeLabeled]
  have h := visits_sorted ω (fun a : I × K => (a,ω a.2))
    (fun x => x.2.val) (subquery H d k) t (gridCandidates H E p) hi
  unfold demand
  rw [Finset.sum_add_distrib]
  exact congrArg (fun u => _ + u) h

lemma candidates_mono {E F : Finset I} (p : Option K) (he : E ⊆ F) :
    gridCandidates H E p ⊆ gridCandidates H F p := by
  intro a ha
  obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨he (Finset.mem_product.mp ha).1,Finset.mem_univ _⟩,h⟩

lemma safe_of_cover {A : Type} (E : Finset I) (p : Option K) (B : A → Finset I)
    (hsub : ∀ i, B i ⊆ E)
    (hc : ∀ e ∈ E, ∀ f ∈ E, ∃ i, e ∈ B i ∧ f ∈ B i)
    (hω : Function.Injective ω)
    (hsep : (QueryCall.mk [] E p).Separated H)
    (h : ∀ i, Safe ω (gridQueryDepth H N (d+1) k (B i) p) ∅) :
    Safe ω (gridQueryDepth H N (d+1) k E p) ∅ := by
  have hi : Set.InjOn (fun a : I × K => (ω a.2).val) (gridCandidates H E p) := by
    intro a ha b hb he
    exact gridCandidates_key_injective H ⟨[],E,p⟩ hsep ha hb (hω (Fin.ext he))
  intro t
  rw [visits_grid H ω d k t E p hi]
  simp only [Finset.notMem_empty,ite_false,add_zero]
  apply sum_at_most_one
  intro a ha b hb
  have ma := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  have mb := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
  obtain ⟨i,hai,hbi⟩ := hc a.1 ma b.1 mb
  have hs := candidates_mono H p (hsub i)
  have hsub' : ({a,b} : Finset (I × K)) ⊆ gridCandidates H (B i) p := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hai,Finset.mem_univ _⟩,
        (Finset.mem_filter.mp ha).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbi,Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hb).2⟩⟩
  have hh := h i t
  rw [visits_grid H ω d k t _ p (hi.mono hs)] at hh
  simp only [Finset.notMem_empty,ite_false,add_zero] at hh
  exact (Finset.sum_le_sum (fun x _ => demand_anti H ω d k t hs x)).trans
    ((Finset.sum_le_sum_of_subset hsub').trans hh)

lemma safe_of_pairs (E : Finset I) (p : Option K) (hω : Function.Injective ω)
    (hsep : (QueryCall.mk [] E p).Separated H)
    (h : ∀ e ∈ E, ∀ f ∈ E, Safe ω (gridQueryDepth H N (d+1) k {e,f} p) ∅) :
    Safe ω (gridQueryDepth H N (d+1) k E p) ∅ := by
  apply safe_of_cover H ω d k E p (fun i : E × E => {i.1.val,i.2.val}) _ _ hω hsep
    (fun i => h _ i.1.property _ i.2.property)
  · intro i
    exact Finset.insert_subset_iff.mpr ⟨i.1.property,Finset.singleton_subset_iff.mpr i.2.property⟩
  · intro e he f hf
    exact ⟨(⟨e,he⟩,⟨f,hf⟩),by simp⟩

end
end JSP960
