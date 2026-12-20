import JSP960.ForkCost
import JSP960.GridPairs

/-! A uniform error bound for families of queries covered by small forests. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

variable {X : Type}

/-- The product of a fibre bound and the cost of freely choosing the forest. -/
def BlockBound (G : Graph n) (S : Finset X) (B : X → Graph n) (L : ℝ) : Prop :=
  ∃ r R : ℕ, ∃ M : ℝ, 0 ≤ M ∧ r ≤ 3 ∧ r ≤ R ∧ R ≤ 4 ∧
    M * forestMass n R r ≤ L ∧
    (∀ F : Graph n, ((S.filter fun x => B x = F).card : ℝ) ≤ M) ∧
    ∀ x ∈ S, ForestSeed (B x) ∧ B x ⊆ G ∧ (B x).card = r ∧
      ((B x).biUnion id).card = R ∧
      (QueryCall.mk [] (B x) none).Separated (triangleHypergraph G)

def gridFactor (D : ℝ) (j : ℕ) : ℝ :=
  ((1+2*D)^3/D^90)*Real.exp (72*D*prefixWeight
    (fun t => (2/((j+1 : ℕ) : ℝ))*cavityWeight D ((t : ℝ)/(j+1 : ℕ))) (j+1))

lemma gridFactor_limit {D : ℝ} (hD : 0 < D) :
    Tendsto (gridFactor D) atTop (𝓝 ((1+2*D)^75/D^90)) := by
  unfold gridFactor
  simpa only [one_mul] using wide_grid_collision_majorant_tendsto 1 hD

lemma fibre_charge {W : Type} [Fintype W] {S : Finset X} {B : X → Graph n} {M : ℝ}
    (h : ∀ F : Graph n, ((S.filter fun x => B x = F).card : ℝ) ≤ M)
    (F : W → Graph n) (w : W → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ x ∈ S, ∑ i, if F i = B x then w i else 0) ≤ M * ∑ i, w i := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [eq_comm (a := F i)]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h _) (hw i)

theorem grid_block_bound (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
      ∀ᶠ j : ℕ in atTop, ∀ {X : Type} (S : Finset X) (B : X → Graph n) (L : ℝ),
        BlockBound G S B L →
        ∑ x ∈ S, gridCollision (triangleHypergraph G) (B x) none j ≤
          2048*L*gridFactor (prefixD n) j := by
  filter_upwards [forest_canonical_collision_sum c C hc,goodPrefix_full_grid_rows hc,
    prefix_scales_eventually_pos] with n hcov hgrid hp
  intro G hg
  obtain ⟨N₀,hN₀⟩ := hgrid C G hg
  filter_upwards [eventually_ge_atTop N₀] with j hj
  intro X S B L hB
  obtain ⟨r,R,M,hM,hr,hrR,hR,hL,hfib,hf⟩ := hB
  let D := prefixD n
  let b : ℕ → ℝ := fun t => cavityWeight D ((t : ℝ)/(j+1 : ℕ))
  let Q := 1+2*D
  let z := prefixWeight (fun t => (2/((j+1 : ℕ) : ℝ))*b t) (j+1)
  have hd : 0 < D := zero_lt_one.trans_le hp.2
  have hQ : 1 ≤ Q := by unfold Q; linarith
  have hQ' : 0 ≤ Q := zero_le_one.trans hQ
  have hb (t) : 0 ≤ b t := (cavityWeight_pos hd.le (by positivity)).le
  have hz : 0 ≤ z := Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hb t)
  let w (W : wide_BoundedEmbeddedWitness G R (j+1)) :=
    if forest_WitnessEmbeddingBound r W then
      Q^3*((3*z)^W.1.val.2.val/(W.1.val.2.val.factorial : ℝ)) else 0
  have hw (W) : 0 ≤ w W := by unfold w; split_ifs <;> positivity
  have ht := forest_witness_total_weight_bound (d := j+1) (r := r) G hR
    (forestMass_nonneg hp.1.le R r) hQ' hz
  calc
    _ ≤ ∑ x ∈ S, ∑ W : wide_BoundedEmbeddedWitness G R (j+1),
        if wide_embeddedWitnessRoots W = B x then w W else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hseed,hsub,hr',hR',hsep⟩ := hf x hx
      have h := hcov G hg (B x) none hseed hsub (by omega) (by omega) (by omega)
        hsep (j+1) b hb (hN₀ (j+1) (by omega)) Q hQ (grid_cavityWeight_lower hd.le (j+1))
        (j+1) (j+1) le_rfl le_rfl
      rw [hR',hr'] at h
      rw [gridCollision_eq_trace]
      apply h.trans_eq
      apply Finset.sum_congr rfl
      intro W _
      by_cases hW : forest_WitnessEmbeddingBound r W <;>
        by_cases hroot : wide_embeddedWitnessRoots W = B x <;> simp [w,z,hW,hroot]
    _ ≤ M * ∑ W, w W := fibre_charge hfib wide_embeddedWitnessRoots w hw
    _ ≤ M * ((2048*forestMass n R r*Q^3/D^90)*Real.exp (72*D*z)) :=
      mul_le_mul_of_nonneg_left ht hM
    _ = 2048*(M * forestMass n R r)*gridFactor (prefixD n) j := by
      unfold gridFactor
      dsimp only [Q,z,b,D]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num))
      (by unfold gridFactor prefixD; positivity)

/-- Any two queried roots must occur together in some block. Each block
may have its own shape, rank and extension multiplicity. -/
structure ForestCover {A : Type} [Fintype A] (G : Graph n) (S : Finset X)
    (Q : X → Graph n) (B : A → X → Graph n) (L : ℝ) : Prop where
  valid : ∀ x ∈ S, Q x ⊆ G
  separated : ∀ x ∈ S, (QueryCall.mk [] (Q x) none).Separated (triangleHypergraph G)
  sub : ∀ x ∈ S, ∀ i, B i x ⊆ Q x
  pairs : ∀ x ∈ S, ∀ e ∈ Q x, ∀ f ∈ Q x, ∃ i, e ∈ B i x ∧ f ∈ B i x
  cost : ∀ i, BlockBound G S (B i) L

def cavityProduct (G F : Graph n) : ℝ :=
  ∏ e ∈ F, cavityLimit (triangleHypergraph G) e none 1

theorem family_cavity_error (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
    ∀ {X A : Type} [Fintype A] (S : Finset X) (Q : X → Graph n) (B : A → X → Graph n)
      (L : ℝ), ForestCover G S Q B L →
    ∑ x ∈ S, |focusSurvival G (Q x) - cavityProduct G (Q x)| ≤
      Fintype.card A * (2048*L*((1+2*prefixD n)^75/prefixD n^90)) := by
  filter_upwards [grid_block_bound c C hc,prefix_scales_eventually_pos] with n hh hp
  intro G hg X A inst S Q B L h
  let H := triangleHypergraph G
  let T := (Fintype.card (Finset (Fin n)) : ℝ)^2
  let tie := fun j : ℕ => T/((j+1 : ℕ) : ℝ)
  let err := fun (x : X) (j : ℕ) =>
    |focusSurvival G (Q x) - gridAnswerProbability H (j+1) (j+1) (j+1) (Q x) none|
  have he (x : X) (_ : x ∈ S) :
      Tendsto (err x) atTop (𝓝 |focusSurvival G (Q x) - cavityProduct G (Q x)|) :=
    ((tendsto_const_nhds (x := focusSurvival G (Q x))).sub
      (gridAnswer_tendsto_terminal H (Q x) none)).abs
  have ht : Tendsto tie atTop (𝓝 0) := by
    simpa only [tie,Nat.cast_add,Nat.cast_one,mul_zero,div_eq_mul_inv,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => (1 : ℝ)/(k+1)) atTop (𝓝 0)).const_mul T
  have hd : 0 < prefixD n := zero_lt_one.trans_le hp.2
  have hu := (ht.const_mul ((S.card : ℝ)*3)).add
    (((gridFactor_limit hd).const_mul (2048*L)).const_mul (Fintype.card A : ℝ))
  rw [mul_zero,zero_add] at hu
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum S he) hu
  filter_upwards [hh G hg] with j hj
  calc
    _ ≤ ∑ x ∈ S, (3*tie j + ∑ i, gridCollision H (B i x) none j) := by
      apply Finset.sum_le_sum
      intro x hx
      have hb := grid_cover_bound H (Q x) none (fun i => B i x)
        (h.sub x hx) (h.pairs x hx) (h.separated x hx) j
      have h₁ : err x j ≤ 2*tie j + gridCollision H (Q x) none j := by
        unfold tie
        rw [← mul_div_assoc]
        exact graph_grid_exposure_error G (Q x) (h.valid x hx) (j+1)
      change gridCollision H (Q x) none j ≤ tie j + _ at hb
      linarith only [h₁,hb]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_comm]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hj S (B i) L (h.cost i)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
      rw [← mul_assoc]
      exact add_le_add le_rfl hsum

end
end JSP960
