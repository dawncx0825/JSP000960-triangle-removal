import JSP960.SixFibres

/-! Non-simple walks and six-cycles having a chord of length two. -/
open OAI.SharpTerminalLeave
open scoped Classical
namespace JSP960.Six
variable {n : ℕ}

abbrev Word (n : ℕ) := Fin 6 → Fin n

def Walk (G : Graph n) (x : Word n) : Prop :=
  ∀ i : Fin 6, {x i,x (i+1)} ∈ G

def badAt (G : Graph n) (i : Fin 6) (x : Word n) : Prop :=
  x i = x (i+2) ∨ {x i,x (i+2)} ∈ G

noncomputable def badWords (G : Graph n) (i : Fin 6) : Finset (Word n) :=
  Finset.univ.filter fun x => Walk G x ∧ badAt G i x

lemma near {G : Graph n} {x : Word n} (h : Walk G x) (i : Fin 6) :
    x (i+1) ∈ neighbors G (x i) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i⟩

lemma bound_by_coord (S : Finset (Word n)) (i : Fin 6) (U : Finset (Fin n))
    (h : ∀ x ∈ S, x i ∈ U) (hi : ∀ x ∈ S, ∀ y ∈ S, x i = y i → x = y) :
    (S.card : ℝ) ≤ U.card :=
  Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun x => x i) h hi)

/-- Expose a coordinate and use a uniform completion bound for each value. -/
lemma peel (S : Finset (Word n)) (i : Fin 6) (U : Finset (Fin n))
    (h : ∀ x ∈ S, x i ∈ U) {a b : ℝ} (ha : (U.card : ℝ) ≤ a) (hb : 0 ≤ b)
    (ht : ∀ z ∈ U, ∀ T : Finset (Word n), T ⊆ S → (∀ x ∈ T, x i = z) →
      (T.card : ℝ) ≤ b) : (S.card : ℝ) ≤ a*b := by
  apply le_trans _ (mul_le_mul_of_nonneg_right ha hb)
  apply card_by_map S U (fun x => x i) h
  intro z hz
  exact ht z hz _ (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2)

lemma two_more {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D) (_hΔ : 0 ≤ Δ)
    (hg : Caps G D Δ) (S : Finset (Word n)) (hw : ∀ x ∈ S, Walk G x)
    (a d : Fin n) (ha : ∀ x ∈ S, x 0 = a) (hd : ∀ x ∈ S, x 3 = d)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x 4 = y 4 → x 5 = y 5 → x = y) :
    (S.card : ℝ) ≤ Δ*(1+D) := by
  let E := S.filter fun x => x 4 = a
  let F := S.filter fun x => x 4 ≠ a
  have hE : (E.card : ℝ) ≤ Δ := by
    apply le_trans _ (hg.1 a)
    apply bound_by_coord E 5 (neighbors G a)
    · intro x hx
      obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
      rw [← h]
      exact near (hw x hx) 4
    · intro x hx y hy h
      obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,h₂⟩ := Finset.mem_filter.mp hy
      exact hi x hx y hy (h₁.trans h₂.symm) h
  have hF : (F.card : ℝ) ≤ Δ*D := by
    apply peel F 4 (neighbors G d) _ (hg.1 d) hD
    · intro z _ T hs ht
      rcases T.eq_empty_or_nonempty with he | ⟨w,hw'⟩
      · simpa [he] using hD
      have hne : z ≠ a := (ht w hw') ▸ (Finset.mem_filter.mp (hs hw')).2
      apply le_trans _ (hg.2 z a hne)
      apply bound_by_coord T 5 (commonNeighbors G z a)
      · intro x hx
        have hxS := (Finset.mem_filter.mp (hs hx)).1
        rw [← ht x hx,← ha x hxS,mem_commonNeighbors]
        refine ⟨hw x hxS 4,?_⟩
        rw [Finset.pair_comm]
        exact hw x hxS 5
      · intro x hx y hy h
        exact hi x (Finset.mem_filter.mp (hs hx)).1 y (Finset.mem_filter.mp (hs hy)).1
          ((ht x hx).trans (ht y hy).symm) h
    · intro x hx
      have h := (Finset.mem_filter.mp hx).1
      rw [← hd x h]
      exact near (hw x h) 3
  have hc : (E.card : ℝ) + F.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x 4 = a)
  linarith only [hc,hE,hF]

lemma bad_zero_bound {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hg : Caps G D Δ) (hG : G ⊆ completeGraph n) :
    ((badWords G 0).card : ℝ) ≤ (n : ℝ)*Δ^3*(1+D)^2 := by
  have hw (x : Word n) (hx : x ∈ badWords G 0) := (Finset.mem_filter.mp hx).2
  rw [show (n : ℝ)*Δ^3*(1+D)^2 = (n : ℝ)*(Δ*((1+D)*(Δ*(Δ*(1+D))))) by ring]
  apply peel _ 0 Finset.univ (fun _ _ => Finset.mem_univ _) (by simp) (by positivity)
  intro a _ A hA ha
  have hm (x) (hx : x ∈ A) : x 1 ∈ neighbors G a := by
    rw [← ha x hx]
    exact near (hw x (hA hx)).1 0
  apply peel A 1 _ hm (hg.1 a) (by positivity)
  intro b _ B hB hb
  rcases B.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]; positivity
  have hab : a ≠ b := by
    have h : {y 0,y 1} ∈ G := (hw y (hA (hB hy))).1 0
    rw [ha y (hB hy),hb y hy] at h
    have hh := mem_completeGraph.mp (hG h)
    rintro rfl
    simp at hh
  let W := insert a (commonNeighbors G a b)
  have hw' : (W.card : ℝ) ≤ 1+D := by
    apply (Nat.cast_le.mpr (Finset.card_insert_le a (commonNeighbors G a b))).trans
    push_cast
    have h : ((commonNeighbors G a b).card : ℝ) ≤ D := hg.2 a b hab
    linarith
  have hm' (x) (hx : x ∈ B) : x 2 ∈ W := by
    have h := hw x (hA (hB hx))
    rw [show W = insert a (commonNeighbors G a b) from rfl,← ha x (hB hx),← hb x hx]
    rcases h.2 with h' | h'
    · exact Finset.mem_insert.mpr (Or.inl (Eq.symm h'))
    · exact Finset.mem_insert_of_mem ((mem_commonNeighbors _ _ _ _).mpr ⟨h',h.1 1⟩)
  apply peel B 2 W hm' hw' (by positivity)
  intro c _ C hC hc
  have hm'' (x) (hx : x ∈ C) : x 3 ∈ neighbors G c := by
    rw [← hc x hx]
    exact near (hw x (hA (hB (hC hx)))).1 2
  apply peel C 3 _ hm'' (hg.1 c) (by positivity)
  intro d _ T ht hd
  apply two_more hD hΔ hg T (fun x hx => (hw x (hA (hB (hC (ht hx))))).1)
    a d (fun x hx => ha x (hB (hC (ht hx)))) hd
  intro x hx z hz h₄ h₅
  funext i
  fin_cases i
  · exact (ha x (hB (hC (ht hx)))).trans (ha z (hB (hC (ht hz)))).symm
  · exact (hb x (hC (ht hx))).trans (hb z (hC (ht hz))).symm
  · exact (hc x (ht hx)).trans (hc z (ht hz)).symm
  · exact (hd x hx).trans (hd z hz).symm
  · exact h₄
  · exact h₅

noncomputable def exceptions (G : Graph n) := Finset.univ.biUnion (badWords G)

lemma exceptions_bound {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hg : Caps G D Δ) (hG : G ⊆ completeGraph n) :
    ((exceptions G).card : ℝ) ≤ 6*((n : ℝ)*Δ^3*(1+D)^2) := by
  have hi (i : Fin 6) : (badWords G i).card ≤ (badWords G 0).card := by
    apply Finset.card_le_card_of_injOn (fun x j => x (i+j))
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_,?_⟩
      · simpa only [add_assoc] using h.1 (i+j)
      · simpa only [badAt,add_zero,zero_add] using h.2
    · intro x _ y _ he
      funext j
      simpa using congrFun he (j-i)
  have hh := Finset.card_biUnion_le_card_mul Finset.univ (badWords G) (badWords G 0).card
    (fun i _ => hi i)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  apply (Nat.cast_le.mpr hh).trans
  push_cast
  exact mul_le_mul_of_nonneg_left (bad_zero_bound hD hΔ hg hG) (by norm_num)

end JSP960.Six
