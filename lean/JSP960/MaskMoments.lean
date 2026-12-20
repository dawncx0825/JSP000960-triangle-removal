import OAI.Combinatorics.TriangleRemoval.Main

/-! Edge sets selected after the prefix, before running the continuation. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section

def share {n : ℕ} (G B H : Graph n) : ℝ := ((H ∩ B).card : ℝ) / G.card

lemma share_range {n : ℕ} (G B : Graph n) : share G B G ∈ Set.Icc (0 : ℝ) 1 := by
  unfold share
  refine ⟨by positivity, ?_⟩
  by_cases h : G.card = 0
  · simp [h]
  apply (div_le_iff₀ (by positivity : 0 < (G.card : ℝ))).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

lemma share_first {n : ℕ} (G B : Graph n) (hne : G.Nonempty) (q : ℝ) :
    pmfMean (finish G) (share G B) - q * share G B G =
    pmfMean (PMF.uniformOfFinset G hne)
      (fun e => if e ∈ B then focusSurvival G {e} - q else 0) := by
  let P := PMF.uniformOfFinset G hne
  have hpt (e : Finset (Fin n)) :
      (if e ∈ B then focusSurvival G {e} - q else 0) =
        pmfMean (finish G) (fun H => if e ∈ H ∩ B then 1 else 0) -
        q * (if e ∈ B then 1 else 0) := by
    rw [focusSurvival_singleton_mean]
    by_cases he : e ∈ B <;> simp [he]
  have hbase : pmfMean P (fun e => if e ∈ B then 1 else 0) = share G B G := by
    apply Eq.trans _ (uniform_edge_survival (H := G ∩ B) hne Finset.inter_subset_left)
    apply pmfMean_congr
    intro e he
    simp [((PMF.mem_support_uniformOfFinset_iff hne e).mp he)]
  simp_rw [hpt]
  rw [pmfMean_sub, pmfMean_const_mul, hbase, pmfMean_swap]
  congr 1
  apply pmfMean_congr
  intro H hH
  exact (uniform_edge_survival hne
    (Finset.inter_subset_left.trans (finish_support_subset hH))).symm

lemma share_second {n : ℕ} (G B : Graph n) (hne : G.Nonempty) (q : ℝ) :
    pmfMean (finish G) (fun H => (share G B H)^2) - q^2 * (share G B G)^2 =
    pmfMean (PMF.uniformOfFinset G hne) (fun e =>
      pmfMean (PMF.uniformOfFinset G hne)
        (fun f => if e ∈ B ∧ f ∈ B then focusSurvival G {e,f} - q^2 else 0)) := by
  let P := PMF.uniformOfFinset G hne
  let test := fun (e f : Finset (Fin n)) (H : Graph n) =>
    if e ∈ H ∩ B ∧ f ∈ H ∩ B then (1 : ℝ) else 0
  have hpt (e f : Finset (Fin n)) :
      (if e ∈ B ∧ f ∈ B then focusSurvival G {e,f} - q^2 else 0) =
        pmfMean (finish G) (test e f) - q^2 * (if e ∈ B ∧ f ∈ B then 1 else 0) := by
    rw [focusSurvival_pair_mean]
    by_cases he : e ∈ B <;> by_cases hf : f ∈ B <;> simp [test,he,hf]
  have hb (H : Graph n) (hh : H ⊆ G) :
      pmfMean P (fun e => pmfMean P (fun f => test e f H)) = (share G B H)^2 := by
    rw [share,div_pow]
    exact uniform_two_edge_survival hne (Finset.inter_subset_left.trans hh)
  have hbase : pmfMean P (fun e => pmfMean P (fun f =>
      if e ∈ B ∧ f ∈ B then 1 else 0)) = (share G B G)^2 := by
    apply Eq.trans _ (hb G (Finset.Subset.refl _))
    apply pmfMean_congr
    intro e he
    apply pmfMean_congr
    intro f hf
    simp [test,(PMF.mem_support_uniformOfFinset_iff hne e).mp he,
      (PMF.mem_support_uniformOfFinset_iff hne f).mp hf]
  simp_rw [hpt,pmfMean_sub,pmfMean_const_mul]
  rw [hbase]
  congr 1
  symm
  calc
    _ = pmfMean P (fun e => pmfMean (finish G) (fun H =>
          pmfMean P (fun f => test e f H))) := by
      apply pmfMean_congr
      intro e _
      exact pmfMean_swap P (finish G) (test e)
    _ = pmfMean (finish G) (fun H => pmfMean P (fun e =>
          pmfMean P (fun f => test e f H))) := pmfMean_swap _ _ _
    _ = _ := pmfMean_congr _ (fun H hH => hb H (finish_support_subset hH))

theorem masked_moments (c C : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G B : Graph n), GoodPrefixGraph n c C G →
    ∀ _ : G.Nonempty,
      let q := cavityReference (prefixD n) 1
      let A := (1+2*prefixD n)^48 / prefixD n^50
      |pmfMean (finish G) (share G B) - q * share G B G| ≤ 8192*A+ε*q ∧
      |pmfMean (finish G) (fun H => (share G B H)^2) - q^2 * (share G B G)^2| ≤
        65536*A+8/(n : ℝ)+(2*ε+ε^2)*q^2 := by
  filter_upwards [goodPrefix_cavity_stability hc hε,
    averaged_singleton_collisionCost c C hc,averaged_disjoint_collisionCost c C hc,
    goodPrefix_rootOverlap hc,goodPrefix_full_continuous_rows hc] with n hrel hsingle hpair hover hpos
  intro G B hG hne
  let P := PMF.uniformOfFinset G hne
  let q := cavityReference (prefixD n) 1
  let K := fun F => collisionCost (triangleHypergraph G) F none
  have hr := (hrel C G hG 1 ⟨by norm_num,le_rfl⟩).1
  have hq : 0 < q := cavityReference_pos hpos.1 (by norm_num)
  have hq1 : q ≤ 1 := cavityReference_le_one hpos.1 (by norm_num)
  dsimp only
  constructor
  · rw [share_first G B hne]
    apply (abs_pmfMean_le _ _).trans
    apply le_trans (b := pmfMean P (fun e => K {e} + ε*q))
    · apply pmfMean_mono
      intro e he
      split_ifs
      · exact singleton_survival_error G (prefixD n) ε hpos.1 hr e
          ((PMF.mem_support_uniformOfFinset_iff hne e).mp he)
      · rw [abs_zero]
        exact add_nonneg (collisionCost_mem_unit _ _ _).1 (mul_nonneg hε.le hq.le)
    · rw [pmfMean_add,pmfMean_const]
      simpa only [mul_div_assoc,P,K,q] using add_le_add (hsingle G hG hne) (le_refl (ε*q))
  · rw [share_second G B hne]
    let err := fun e f : Finset (Fin n) =>
      (if Disjoint e f then K {e,f} else 0) +
      (if ¬Disjoint e f then 1 else 0) + (2*ε+ε^2)*q^2
    apply (abs_pmfMean_le _ _).trans
    apply le_trans (b := pmfMean P (fun e => pmfMean P (err e)))
    · apply pmfMean_mono
      intro e he
      apply (abs_pmfMean_le _ _).trans
      apply pmfMean_mono
      intro f hf
      have heG := (PMF.mem_support_uniformOfFinset_iff hne e).mp he
      have hfG := (PMF.mem_support_uniformOfFinset_iff hne f).mp hf
      by_cases hd : Disjoint e f
      · simp only [err,hd,not_true_eq_false,ite_true,ite_false,add_zero]
        split_ifs
        · exact pair_survival_error G (prefixD n) ε hpos.1 hε.le hr e f heG hfG
            (disjoint_valid_edge_ne (mem_completeGraph.mp (hG.1 heG)) hd)
        · rw [abs_zero]
          exact add_nonneg (collisionCost_mem_unit _ _ _).1 (by positivity)
      · simp only [err,hd,not_false_eq_true,ite_true,ite_false,zero_add]
        apply le_add_of_le_of_nonneg _ (by positivity)
        split_ifs
        · have hu := focusSurvival_mem_unit G {e,f}
          change |focusSurvival G {e,f} - q^2| ≤ 1
          apply abs_le.mpr
          constructor <;> nlinarith [hu.1,hu.2,sq_nonneg q]
        · norm_num
    · simp only [err,pmfMean_add,pmfMean_const]
      simpa only [P,K,q,rootOverlap,mul_div_assoc] using
        add_le_add (add_le_add (hpair G hG hne) (hover C G hG hne))
          (le_refl ((2*ε+ε^2)*q^2))

end
end JSP960
