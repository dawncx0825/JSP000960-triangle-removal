import OAI.Combinatorics.TriangleRemoval.Main

/-! Simultaneous bounds on the final graph, including sets selected after the process.
The only randomness used here is the upstream good-prefix estimate. -/
open OAI.SharpTerminalLeave Filter
open scoped Topology Classical

namespace JSP960
noncomputable section

/-- Transfer a hereditary assertion on every good prefix to the terminal law. -/
theorem hereditary_failure_bound (P : ∀ n, Graph n → Prop)
    (hmono : ∀ n, ∀ G H : Graph n, H ⊆ G → P n G → P n H)
    (hgood : ∀ c C : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, ∀ G : Graph n,
      GoodPrefixGraph n c C G → P n G) :
    ∀ᶠ n : ℕ in atTop, probability n (fun H => ¬ P n H) ≤
      Real.exp (- (Real.log n)^(4/3 : ℝ)) := by
  obtain ⟨c,hc,C,hpre⟩ := uniform_prefix_obligation
  filter_upwards [hpre,hgood c C hc] with n hb hg
  apply le_trans _ hb
  unfold probability
  change pmfMean (terminalLaw n) _ ≤ _
  rw [terminalLaw_prefix_disintegration,pmfMean_bind]
  unfold prefixFailure
  apply pmfMean_mono
  intro G _
  rw [← pmfMean_const (finish G) (if GoodPrefixGraph n c C G then 0 else 1)]
  apply pmfMean_mono
  intro H hH
  by_cases h : GoodPrefixGraph n c C G
  · have hh := hmono n G H (finish_support_subset hH) (hg G h)
    simp [h,hh]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

def LocalCaps (n : ℕ) (G : Graph n) : Prop :=
  G ⊆ completeGraph n ∧
  (∀ u, (currentDegree G u : ℝ) ≤ 2 * n * prefixDensity n) ∧
  (∀ u v, u ≠ v → (currentCodegree G u v : ℝ) ≤ 2 * prefixD n)

theorem localCaps_mono {n : ℕ} {G H : Graph n} (h : H ⊆ G)
    (hG : LocalCaps n G) : LocalCaps n H := by
  refine ⟨h.trans hG.1, fun u => le_trans ?_ (hG.2.1 u),
    fun u v huv => le_trans ?_ (hG.2.2 u v huv)⟩
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    exact fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hv).2⟩
  · exact Nat.cast_le.mpr (Finset.card_le_card (commonNeighbors_mono h u v))

theorem localCaps_failure :
    ∀ᶠ n : ℕ in atTop, probability n (fun H => ¬ LocalCaps n H) ≤
      Real.exp (- (Real.log n)^(4/3 : ℝ)) := by
  apply hereditary_failure_bound LocalCaps (fun _ _ _ h => localCaps_mono h)
  intro c C hc
  have hδ : Tendsto (fun n : ℕ => (n : ℝ)^(-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hδ.eventually_le_const zero_lt_one,prefix_scales_eventually_pos]
    with n hδ hp
  intro G hg
  refine ⟨hg.1, fun u => ?_, fun u v huv => ?_⟩
  · have hu := (abs_le.mp (hg.2.2.1 u)).2
    have h := mul_le_mul_of_nonneg_right hδ
      (mul_nonneg (Nat.cast_nonneg n) hp.1.le)
    linarith
  · have huv' := (abs_le.mp (hg.2.2.2.1 u v huv)).2
    have h := mul_le_mul_of_nonneg_right hδ (show 0 ≤ prefixD n by
      unfold prefixD
      positivity)
    linarith

theorem localCaps_superpolynomial (K : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)^K * probability n (fun H => ¬ LocalCaps n H))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (prefix_failure_envelope_superpolynomial K)
  · filter_upwards with n
    apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    apply pmfMean_nonneg (terminalLaw n)
    intro G _
    split_ifs <;> norm_num
  · exact localCaps_failure.mono fun n h =>
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end
end JSP960
