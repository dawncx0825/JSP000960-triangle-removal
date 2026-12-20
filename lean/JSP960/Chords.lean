import JSP960.TraceUpper
import JSP960.PrefixStructure

/-! Delete length-two and antipodal chords, obtaining induced labelled six-cycles. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}

def opposite (G : Graph n) (i : Fin 6) : Finset (Word n) :=
  Finset.univ.filter fun x => Walk G x ∧ {x i,x (i+3)} ∈ G ∧ x (i+1) ≠ x (i+3)

lemma opposite_bound {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hg : Caps G D Δ) :
    ((opposite G 0).card : ℝ) ≤ (n : ℝ)*Δ^3*(1+D)^2 := by
  have hw (x : Word n) (hx : x ∈ opposite G 0) := (Finset.mem_filter.mp hx).2
  rw [show (n:ℝ)*Δ^3*(1+D)^2 = (n:ℝ)*(Δ*(Δ*((1+D)*(Δ*(1+D))))) by ring]
  apply peel _ 0 Finset.univ (fun _ _ => Finset.mem_univ _) (by simp) (by positivity)
  intro a _ A hA ha
  have h₃ (x) (hx : x ∈ A) : x 3 ∈ neighbors G a := by
    rw [← ha x hx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hw x (hA hx)).2.1⟩
  apply peel A 3 _ h₃ (hg.1 a) (by positivity)
  intro d _ B hB hd
  have h₁ (x) (hx : x ∈ B) : x 1 ∈ neighbors G a := by
    rw [← ha x (hB hx)]
    exact near (hw x (hA (hB hx))).1 0
  apply peel B 1 _ h₁ (hg.1 a) (by positivity)
  intro b _ C hC hb
  rcases C.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]; positivity
  have hbd : b ≠ d := by
    rw [← hb y hy,← hd y (hC hy)]
    exact (hw y (hA (hB (hC hy)))).2.2
  have h₂ (x) (hx : x ∈ C) : x 2 ∈ commonNeighbors G b d := by
    rw [← hb x hx,← hd x (hC hx),mem_commonNeighbors]
    have h := (hw x (hA (hB (hC hx)))).1
    refine ⟨h 1,?_⟩
    rw [Finset.pair_comm]
    exact h 2
  have ht : ((commonNeighbors G b d).card : ℝ) ≤ 1+D :=
    (hg.2 b d hbd).trans (by linarith)
  apply peel C 2 _ h₂ ht (by positivity)
  intro c _ U hu hc
  apply two_more hD hΔ hg U (fun x hx => (hw x (hA (hB (hC (hu hx))))).1)
    a d (fun x hx => ha x (hB (hC (hu hx)))) (fun x hx => hd x (hC (hu hx)))
  intro x hx z hz h₄ h₅
  funext i
  fin_cases i
  · exact (ha x (hB (hC (hu hx)))).trans (ha z (hB (hC (hu hz)))).symm
  · exact (hb x (hu hx)).trans (hb z (hu hz)).symm
  · exact (hc x hx).trans (hc z hz).symm
  · exact (hd x (hC (hu hx))).trans (hd z (hC (hu hz))).symm
  · exact h₄
  · exact h₅

def chords (G : Graph n) := Finset.univ.biUnion (opposite G)

lemma chords_bound {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hg : Caps G D Δ) :
    ((chords G).card : ℝ) ≤ 6*((n : ℝ)*Δ^3*(1+D)^2) := by
  have hi (i : Fin 6) : (opposite G i).card ≤ (opposite G 0).card := by
    apply Finset.card_le_card_of_injOn (fun x j => x (i+j))
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_,?_⟩
      · simpa only [add_assoc] using h.1 (i+j)
      · simpa only [add_zero,zero_add] using h.2
    · intro x _ y _ he
      funext j
      simpa using congrFun he (j-i)
  have hh := Finset.card_biUnion_le_card_mul Finset.univ (opposite G) (opposite G 0).card
    (fun i _ => hi i)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  apply (Nat.cast_le.mpr hh).trans
  push_cast
  exact mul_le_mul_of_nonneg_left (opposite_bound hD hΔ hg) (by norm_num)

def labelled (G : Graph n) := (walks G).filter Function.Injective
def induced (G : Graph n) := (labelled G).filter fun x =>
  ∀ i : Fin 6, {x i,x (i+2)} ∉ G ∧ {x i,x (i+3)} ∉ G

lemma split_induced (G : Graph n) (hg : G ⊆ completeGraph n) :
    (walks G).card ≤ (induced G).card + ((exceptions G).card + (chords G).card) := by
  have h : walks G ⊆ induced G ∪ (exceptions G ∪ chords G) := by
    intro x hx
    by_cases he : x ∈ exceptions G
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ he)
    by_cases hc : x ∈ chords G
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hc)
    have hw := (Finset.mem_filter.mp hx).2
    have hn := unexceptional hw he
    have hi := simple_word hg hw hn
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hx,hi⟩,fun i => ⟨fun h => hn i (Or.inr h),fun h => hc ?_⟩⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hw,h,hi.ne (by fin_cases i <;> decide)⟩⟩
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))

end
end JSP960.Six
