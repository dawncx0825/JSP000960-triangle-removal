import JSP960.MaskMoments

/-! Uniform conditional mean-square bounds for predictable edge selections.
The numerical envelope is adapted from OpenAI's goodPrefix_relative_l2_bound. -/

open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section

private lemma share_variance {α : Type*} [Fintype α] (P : PMF α)
    (x : α → ℝ) {a q A R ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hA : 0 ≤ A) (hε : 0 < ε)
    (h1 : |pmfMean P x - q*a| ≤ 8192*A + ε*q)
    (h2 : |pmfMean P (fun z => (x z)^2) - q^2*a^2| ≤ 65536*A+R+(2*ε+ε^2)*q^2) :
    pmfMean P (fun z => (x z / q - a)^2) ≤ (81920*A+R)/q^2+(4*ε+ε^2) := by
  have heq : pmfMean P (fun z => (x z / q - a)^2) =
      (pmfMean P (fun z => (x z)^2) - q^2*a^2)/q^2 +
      (2*a*(q*a-pmfMean P x))/q := by
    rw [pmfMean_sq_sub]
    simp_rw [div_pow,div_eq_mul_inv,pmfMean_mul_const]
    field_simp
    ring
  have hfirst : a*(q*a-pmfMean P x) ≤ 8192*A+ε*q := by
    apply (mul_le_mul_of_nonneg_left (show q*a-pmfMean P x ≤ 8192*A+ε*q by
      linarith [(abs_le.mp h1).1]) ha.1).trans
    exact mul_le_of_le_one_left (by positivity) ha.2
  have haux : 2*(8192*A+ε*q)/q ≤ (16384*A)/q^2+2*ε := by
    calc
      _ = 16384*A/q+2*ε := by field_simp; ring
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hq)
        (by nlinarith : q^2 ≤ q)) le_rfl
  rw [heq]
  calc
    _ ≤ (65536*A+R+(2*ε+ε^2)*q^2)/q^2 + (16384*A/q^2+2*ε) := by
      apply add_le_add (div_le_div_of_nonneg_right (abs_le.mp h2).2 (sq_nonneg q))
      exact (div_le_div_of_nonneg_right (by linarith only [hfirst]) hq.le).trans haux
    _ = _ := by field_simp; ring

theorem mask_l2_bound (c C : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G B : Graph n), GoodPrefixGraph n c C G →
      pmfMean (finish G) (fun H =>
        (share G B H / cavityReference (prefixD n) 1 - share G B G)^2) ≤
      (81920*(3 : ℝ)^49)/prefixD n+8/(n : ℝ)+16*(prefixD n/(n : ℝ))+
        (4*ε+ε^2) := by
  filter_upwards [masked_moments c C hc hε,
    prefixD_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    prefix_scales_eventually_pos,eventually_ge_atTop (1 : ℕ)] with n hm hD hsc hn
  intro G B hG
  have hD0 : 0 < prefixD n := lt_of_lt_of_le zero_lt_one hD
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm0 : 0 < (G.card : ℝ) := by
    rw [hG.2.1]
    unfold prefixM
    have := hsc.1
    positivity
  have hne : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hm0)
  obtain ⟨h1,h2⟩ := hm G B hG hne
  let q := cavityReference (prefixD n) 1
  let A := (1+2*prefixD n)^48/prefixD n^50
  have hq : 0 < q := cavityReference_pos hD0 (by norm_num)
  have hq1 : q ≤ 1 := cavityReference_le_one hD0 (by norm_num)
  have hq2 : q^2 = 1/(1+2*prefixD n) := by
    dsimp only [q]
    rw [cavityReference_sq hD0.le (by norm_num)]
    simp only [cavityWeight,mul_one]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAbound : A ≤ (3 : ℝ)^48/prefixD n^2 := collision_power_48_bound hD
  apply (share_variance (finish G) (share G B) hq hq1
    (share_range G B) hA hε h1 h2).trans
  rw [hq2]
  have hDA : (81920*A)*(1+2*prefixD n) ≤ (81920*(3 : ℝ)^49)/prefixD n := by
    calc
      _ ≤ (81920*((3 : ℝ)^48/prefixD n^2))*(3*prefixD n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAbound (by norm_num))
          (by linarith) (by positivity) (by positivity)
      _ = _ := by rw [show 49 = 48+1 by norm_num,pow_add,pow_one]; field_simp
  have hraw : (81920*A+8/(n : ℝ))/(1/(1+2*prefixD n)) =
      (81920*A)*(1+2*prefixD n)+8/(n : ℝ)+16*(prefixD n/(n : ℝ)) := by
    field_simp
    ring
  rw [hraw]
  linarith

theorem mask_l2 (c C : ℝ) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G B : Graph n), GoodPrefixGraph n c C G →
      pmfMean (finish G) (fun H =>
        (share G B H / cavityReference (prefixD n) 1 - share G B G)^2) < δ := by
  let ε := min (δ/10) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε ≤ δ/10 := min_le_left _ _
  have hsmall : 4*ε+ε^2 ≤ δ/2 := by nlinarith [sq_nonneg ε]
  filter_upwards [mask_l2_bound c C hc hε,
    continuation_collision_remainder_tendsto.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ/2))]
      with n hbound hrem
  intro G B hG
  exact (hbound G B hG).trans_lt (by linarith)

end
end JSP960
