import JSP960.Cuts

/-! Cut density in the terminal graph, including prefix-measurable choices. -/
open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section

lemma event_mono {α : Type} [Fintype α] (P : PMF α) {A B : α → Prop}
    (h : ∀ a, A a → B a) : event P A ≤ event P B := by
  apply pmfMean_mono
  intro a _
  by_cases ha : A a
  · simp [ha,h a ha]
  · simp only [ite_eq_right ha]
    split <;> norm_num

private lemma rescale_error {s k x a t η : ℝ} (hk : 0 < k) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : |s-k| < η) (hη : η ≤ 1) (hx : |x-a| ≤ η) (ht : |a-t| < η) :
    |s*x-k*t| ≤ (2*k+2)*η := by
  have hh := (abs_nonneg _).trans hx
  have hb : |s| ≤ k+1 := by
    have h := abs_sub_le s k 0
    simp only [sub_zero,abs_of_pos hk] at h
    linarith
  calc
    _ = |s*(x-a) + (s-k)*a + k*(a-t)| := by congr 1; ring
    _ ≤ |s*(x-a)| + |(s-k)*a| + |k*(a-t)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (k+1)*η + η*1 + k*η := by
      simp only [abs_mul,abs_of_pos hk,abs_of_nonneg ha.1]
      exact add_le_add (add_le_add
        (mul_le_mul hb hx (abs_nonneg _) (by positivity))
        (mul_le_mul hs.le ha.2 ha.1 hh)) (mul_le_mul_of_nonneg_left ht.le hk.le)
    _ = _ := by ring

def cutDeviation {n : ℕ} (S T : Finset (Fin n)) (H : Graph n) : ℝ :=
  |((H ∩ cut S T).card : ℝ) / normalization n - sharpConstant * cutFraction S T|

theorem adaptive_cut (S T : ∀ n, Graph n → Finset (Fin n))
    (hd : ∀ n G, Disjoint (S n G) (T n G)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => event (joint n) (fun z =>
      ε < cutDeviation (S n z.1) (T n z.1) z.2)) atTop (𝓝 0) := by
  apply conditional_transfer (fun n G H => ε < cutDeviation (S n G) (T n G) H)
  intro c C hc δ hδ
  have hk := sharpConstant_pos
  let η := min (ε/(2*sharpConstant+2)) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hε' : (2*sharpConstant+2)*η ≤ ε :=
    (le_div_iff₀' (by positivity : 0 < 2*sharpConstant+2)).mp (min_le_left _ _)
  filter_upwards [mask_tail c C hc η δ hη hδ,prefix_mixing c C hc η hη,
    Metric.tendsto_nhds.mp prefix_terminal_scale_tendsto η hη,
    prefix_scales_eventually_pos,eventually_gt_atTop (0 : ℕ)] with n hb hm hs hp hn
  intro G hG
  let B := cut (S n G) (T n G)
  apply le_trans _ (hb G B hG)
  apply event_mono
  intro H hH
  by_contra! hx
  rw [Real.dist_eq] at hs
  have h := rescale_error hk (share_range G B) hs (min_le_right _ _) hx
    (hm G hG _ _ (hd n G))
  have hp' := hp.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < prefixM n := by unfold prefixM; positivity
  have hd' : 0 < prefixD n := by unfold prefixD; positivity
  have hq := cavityReference_pos hd' (show (0 : ℝ) ≤ 1 by norm_num)
  have hid : prefixM n * cavityReference (prefixD n) 1 / normalization n *
      (share G B H / cavityReference (prefixD n) 1) =
        ((H ∩ B).card : ℝ) / normalization n := by
    unfold share
    rw [hG.2.1]
    have := normalization_pos hn
    field_simp
  rw [hid] at h
  exact (not_lt_of_ge (h.trans hε')) hH

/-- For any two sequences of disjoint vertex sets, even of varying densities,
the discrepancy in the terminal graph divided by n^(3/2) vanishes in probability. -/
theorem terminal_cut (S T : ∀ n, Finset (Fin n))
    (hd : ∀ n, Disjoint (S n) (T n)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (fun H =>
      ε < cutDeviation (S n) (T n) H)) atTop (𝓝 0) := by
  refine (adaptive_cut (fun n _ => S n) (fun n _ => T n)
    (fun n _ => hd n) ε hε).congr' ?_
  filter_upwards with n
  change event (joint n) _ = event (terminalLaw n) _
  rw [← terminal_marginal]
  unfold event
  rw [pmfMean_map]

end
end JSP960
