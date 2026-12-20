import JSP960.SixCover
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}

lemma ne_at (x : Fin 6 ↪ Fin n) (i : Fin 3) :
    x (![0,2,4] i) ≠ x (![2,4,0] i) := by
  apply x.injective.ne
  fin_cases i <;> decide

def evens (x : Fin 6 ↪ Fin n) : Fin 3 → Fin n := fun i => x (![0,2,4] i)
def odds (x : Fin 6 ↪ Fin n) : Fin 3 → Fin n := fun i => x (![1,3,5] i)

lemma odd_mem {G : Graph n} {x : Fin 6 ↪ Fin n} (hx : queries x ⊆ G) (i : Fin 3) :
    odds x i ∈ commonNeighbors G (x (![0,2,4] i)) (x (![2,4,0] i)) := by
  rw [mem_commonNeighbors]
  exact ⟨edge_image hx (by fin_cases i <;> decide),edge_image hx (by fin_cases i <;> decide)⟩

lemma agree_parity {x y : Fin 6 ↪ Fin n} (h₁ : evens x = evens y)
    (h₂ : odds x = odds y) : x = y := by
  ext j : 1
  fin_cases j
  · exact congrFun h₁ 0
  · exact congrFun h₂ 0
  · exact congrFun h₁ 1
  · exact congrFun h₂ 1
  · exact congrFun h₁ 2
  · exact congrFun h₂ 2

lemma even_fibre {G : Graph n} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ v w, v ≠ w → (currentCodegree G v w : ℝ) ≤ D)
    (S : Finset (Fin 6 ↪ Fin n)) (he : ∀ x ∈ S, queries x ⊆ G)
    (y : Fin 3 → Fin n) (hy : ∀ x ∈ S, evens x = y) :
    (S.card : ℝ) ≤ D^3 := by
  rcases S.eq_empty_or_nonempty with hs | ⟨x,hx⟩
  · rw [hs,Finset.card_empty,Nat.cast_zero]; positivity
  let U := fun i : Fin 3 => commonNeighbors G (x (![0,2,4] i)) (x (![2,4,0] i))
  have hs : S.card ≤ (Fintype.piFinset U).card := by
    apply Finset.card_le_card_of_injOn odds
    · intro z hz
      apply Fintype.mem_piFinset.mpr
      intro i
      have h := odd_mem (he z hz) i
      have hh := (hy z hz).trans (hy x hx).symm
      have hl : z (![0,2,4] i) = x (![0,2,4] i) := congrFun hh i
      have hr : z (![2,4,0] i) = x (![2,4,0] i) := by
        fin_cases i
        · exact congrFun hh 1
        · exact congrFun hh 2
        · exact congrFun hh 0
      rw [hl,hr] at h
      exact h
    · intro z hz w hw h
      exact agree_parity ((hy z hz).trans (hy w hw).symm) h
  apply (Nat.cast_le.mpr hs).trans
  rw [Fintype.card_piFinset,Nat.cast_prod]
  have ht : D^3 = ∏ _i : Fin 3, D := by simp
  rw [ht]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hg _ _ (ne_at x i))

lemma query_count {G : Graph n} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ v w, v ≠ w → (currentCodegree G v w : ℝ) ≤ D)
    (S : Finset (Fin 6 ↪ Fin n)) (he : ∀ x ∈ S, queries x ⊆ G) :
    (S.card : ℝ) ≤ (n : ℝ)^3 * D^3 := by
  have h := card_by_map S Finset.univ evens (fun _ _ => Finset.mem_univ _)
    (fun y _ => even_fibre hD hg _ (fun x hx => he x (Finset.mem_filter.mp hx).1)
      y (fun _ hx => (Finset.mem_filter.mp hx).2))
  simpa [Fintype.card_fun] using h

lemma query_scale {c C ε : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (h : (n : ℝ)^(-c) ≤ ε) (hε : 0 ≤ ε) (S : Finset (Fin 6 ↪ Fin n))
    (he : ∀ x ∈ S, queries x ⊆ G) :
    (S.card : ℝ) ≤ scale n * (1+ε)^3 := by
  have hd : 0 ≤ prefixD n := by unfold prefixD; positivity
  have aux (v w : Fin n) (hvw : v ≠ w) :
      (currentCodegree G v w : ℝ) ≤ (1+ε)*prefixD n := by
    linarith [(abs_le.mp (hg.2.2.2.1 v w hvw)).2,mul_le_mul_of_nonneg_right h hd]
  apply (query_count (by positivity) aux S he).trans_eq
  unfold scale
  ring

end
end JSP960.Six
