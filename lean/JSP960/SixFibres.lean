import JSP960.SixShapes

/-! Extension counts for the two types of subquery used on a six-cycle. -/
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
variable {n : ℕ}

lemma card_by_map {X Y : Type} [DecidableEq Y] (S : Finset X) (U : Finset Y)
    (f : X → Y) (hf : ∀ x ∈ S, f x ∈ U) {M : ℝ}
    (h : ∀ y ∈ U, ((S.filter fun x => f x = y).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ U.card*M := by
  have hi := Finset.card_eq_sum_card_fiberwise (s := S) (t := U) (f := f) hf
  rw [hi,Nat.cast_sum]
  apply (Finset.sum_le_sum h).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]

lemma edge_image {G : Graph n} {x : Fin 6 ↪ Fin n} (h : queries x ⊆ G)
    {a b : Fin 6} (he : {a,b} ∈ hex) : {x a,x b} ∈ G := by
  apply h
  exact Finset.mem_image.mpr ⟨_,he,by simp⟩

def roots (i : Slot) (x : Fin 6 ↪ Fin n) (j : Fin 4) := x (slot i j)

def starts (i : Slot) (G : Graph n) (y : Fin 4 → Fin n) :=
  if i.1 then commonNeighbors G (y 1) (y 2) else neighbors G (y 3)

def stops (i : Slot) (G : Graph n) (y : Fin 4 → Fin n) (z : Fin n) :=
  commonNeighbors G (if i.1 then y 3 else z) (y 0)

lemma start_mem (i : Slot) {G : Graph n} {x : Fin 6 ↪ Fin n} (h : queries x ⊆ G) :
    x (first i) ∈ starts i G (roots i x) := by
  have he := (ends i).2.2.2.2
  unfold starts
  split <;> rename_i hm
  · rw [ite_eq_left hm] at he
    exact (mem_commonNeighbors _ _ _ _).mpr ⟨edge_image h he.1,edge_image h he.2.1⟩
  · rw [ite_eq_right hm] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge_image h he.1⟩

lemma stop_mem (i : Slot) {G : Graph n} {x : Fin 6 ↪ Fin n} (h : queries x ⊆ G) :
    x (last i) ∈ stops i G (roots i x) (x (first i)) := by
  have he := (ends i).2.2.2.2
  apply (mem_commonNeighbors _ _ _ _).mpr
  refine ⟨?_,edge_image h (ends i).2.1⟩
  split <;> rename_i hm
  · rw [ite_eq_left hm] at he
    exact edge_image h he.2.2
  · rw [ite_eq_right hm] at he
    exact edge_image h he.2

lemma stop_distinct (i : Slot) (x : Fin 6 ↪ Fin n) :
    (if i.1 then roots i x 3 else x (first i)) ≠ roots i x 0 := by
  split
  · exact x.injective.ne ((slot i).injective.ne (by decide : (3 : Fin 4) ≠ 0))
  · exact x.injective.ne (ends i).2.2.2.1

lemma complete_slots (i : Slot) {x y : Fin 6 ↪ Fin n}
    (hr : roots i x = roots i y) (hf : x (first i) = y (first i)) (hl : x (last i) = y (last i)) :
    x = y := by
  ext v : 1
  rcases slots_complete i v with rfl | rfl | ⟨j,rfl⟩
  · exact hf
  · exact hl
  · exact congrFun hr j

def Caps (G : Graph n) (D Δ : ℝ) : Prop :=
  (∀ v, (currentDegree G v : ℝ) ≤ Δ) ∧
  (∀ v w, v ≠ w → (currentCodegree G v w : ℝ) ≤ D)

lemma last_bound (i : Slot) {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D) (hg : Caps G D Δ)
    (S : Finset (Fin 6 ↪ Fin n)) (hs : ∀ x ∈ S, queries x ⊆ G)
    (y : Fin 4 → Fin n) (z : Fin n) (hr : ∀ x ∈ S, roots i x = y)
    (hf : ∀ x ∈ S, x (first i) = z) :
    (S.card : ℝ) ≤ D := by
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simpa [he] using hD
  have hd := hg.2 _ _ (stop_distinct i x)
  rw [hr x hx,hf x hx] at hd
  apply le_trans _ hd
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun a => a (last i))
  · intro a ha
    have h := stop_mem i (hs a ha)
    rw [hr a ha,hf a ha] at h
    exact h
  · intro a ha b hb h
    exact complete_slots i ((hr a ha).trans (hr b hb).symm) ((hf a ha).trans (hf b hb).symm) h

lemma extension_bound (i : Slot) {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D)
    (hΔ : 0 ≤ Δ) (hg : Caps G D Δ) (S : Finset (Fin 6 ↪ Fin n))
    (hs : ∀ x ∈ S, queries x ⊆ G) (y : Fin 4 → Fin n) (hr : ∀ x ∈ S, roots i x = y) :
    (S.card : ℝ) ≤ (if i.1 then D else Δ)*D := by
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    split <;> positivity
  have h₁ : ((starts i G y).card : ℝ) ≤ (if i.1 then D else Δ) := by
    rw [← hr x hx]
    unfold starts
    split
    · exact hg.2 _ _ (x.injective.ne ((slot i).injective.ne (by decide : (1 : Fin 4) ≠ 2)))
    · exact hg.1 _
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hD)
  apply card_by_map S _ (fun a => a (first i))
  · intro a ha
    rw [← hr a ha]
    exact start_mem i (hs a ha)
  intro z _
  exact last_bound i hD hg _ (fun a ha => hs a (Finset.mem_filter.mp ha).1) y z
    (fun a ha => hr a (Finset.mem_filter.mp ha).1) (fun _ ha => (Finset.mem_filter.mp ha).2)

lemma piece_vertices (i : Slot) (x : Fin 6 ↪ Fin n) :
    seedVertices (piece i x) = Finset.univ.image ((slot i).trans x) := by
  rw [piece_id,placed_vertices,shape_vertices]

lemma piece_vcard (i : Slot) (x : Fin 6 ↪ Fin n) :
    (seedVertices (piece i x)).card = 4 := by
  rw [piece_vertices,Finset.card_image_of_injective _ ((slot i).trans x).injective]
  simp

/-- A fixed edge set can be placed in at most 4^4 ways.
After placement two vertices remain to be filled in. -/
lemma piece_fibre (i : Slot) {G : Graph n} {D Δ : ℝ} (hD : 0 ≤ D)
    (hΔ : 0 ≤ Δ) (hg : Caps G D Δ) (S : Finset (Fin 6 ↪ Fin n))
    (hs : ∀ x ∈ S, queries x ⊆ G) (F : Graph n) :
    ((S.filter fun x => piece i x = F).card : ℝ) ≤
      256*((if i.1 then D else Δ)*D) := by
  let T := S.filter fun x => piece i x = F
  let U := Fintype.piFinset (fun _ : Fin 4 => seedVertices F)
  change (T.card : ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    split <;> positivity
  have hF : (seedVertices F).card = 4 := by
    rw [← (Finset.mem_filter.mp hx).2,piece_vcard]
  have hu : (U.card : ℝ) = 256 := by
    simp only [U,Fintype.card_piFinset,hF,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    norm_num
  rw [← hu]
  apply card_by_map T U (roots i)
  · intro a ha
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [← (Finset.mem_filter.mp ha).2,piece_vertices]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro y _
    apply extension_bound i hD hΔ hg _ _ y
    · exact fun _ ha => (Finset.mem_filter.mp ha).2
    · exact fun a ha => hs a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1

end JSP960.Six
