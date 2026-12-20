import JSP960.MaskConcentration

/-! A concentration theorem on the original probability space. -/
open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section

/-- Joint law of the prefix and terminal graph. -/
def joint (n : ℕ) : PMF (Graph n × Graph n) :=
  (prefixLaw n).bind fun G => (finish G).map (Prod.mk G)

theorem terminal_marginal (n : ℕ) :
    (joint n).map Prod.snd = terminalLaw n := by
  rw [terminalLaw_prefix_disintegration,joint,PMF.map_bind]
  simp only [PMF.map_comp]
  change (prefixLaw n).bind (fun a => PMF.map id (finish a)) = _
  simp only [PMF.map_id]

def event {α : Type} [Fintype α] (P : PMF α) (A : α → Prop) : ℝ :=
  pmfMean P (fun a => if A a then 1 else 0)

lemma event_nonneg {α : Type} [Fintype α] (P : PMF α) (A : α → Prop) :
    0 ≤ event P A := by
  apply pmfMean_nonneg
  intro a _
  split <;> norm_num

lemma event_le_one {α : Type} [Fintype α] (P : PMF α) (A : α → Prop) :
    event P A ≤ 1 := by
  apply le_trans _ (pmfMean_const P 1).le
  apply pmfMean_mono
  intro a _
  split <;> norm_num

theorem conditional_transfer (A : ∀ n, Graph n → Graph n → Prop)
    (hA : ∀ c C : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
        event (finish G) (A n G) ≤ δ) :
    Tendsto (fun n => event (joint n) (fun z => A n z.1 z.2)) atTop (𝓝 0) := by
  obtain ⟨c,hc,C,hpre⟩ := uniform_prefix_obligation
  have htail : Tendsto (fun n : ℕ => Real.exp (- (Real.log n)^(4/3 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul] using prefix_failure_envelope_superpolynomial 0
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (event_nonneg _ _))
  · intro x hx
    filter_upwards [hpre,hA c C hc (x/2) (by positivity),
      htail.eventually_lt_const (show 0 < x/2 by positivity)] with n hp hg ht
    have hbound : event (joint n) (fun z => A n z.1 z.2) ≤ x/2 + prefixFailure n c C := by
      unfold joint event
      rw [pmfMean_bind]
      simp_rw [pmfMean_map]
      calc
        _ ≤ pmfMean (prefixLaw n) (fun G => x/2 +
              (if GoodPrefixGraph n c C G then 0 else 1)) := by
          apply pmfMean_mono
          intro G _
          by_cases h : GoodPrefixGraph n c C G
          · rw [ite_eq_left h,add_zero]
            exact hg G h
          · rw [ite_eq_right h]
            exact (event_le_one (finish G) (A n G)).trans
              (le_add_of_nonneg_left (by positivity))
        _ = _ := by rw [pmfMean_add,pmfMean_const]; rfl
    linarith

lemma mask_tail (c C : ℝ) (hc : 0 < c) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G B : Graph n, GoodPrefixGraph n c C G →
      event (finish G) (fun H => ε <
        |share G B H / cavityReference (prefixD n) 1 - share G B G|) ≤ δ := by
  filter_upwards [mask_l2 c C hc (δ*ε^2) (by positivity)] with n hh
  intro G B hG
  let f := fun H => share G B H / cavityReference (prefixD n) 1 - share G B G
  have h := pmfMean_markov_sq (finish G) f ε hε
  have he : event (finish G) (fun H => ε < |f H|) =
      pmfMean (finish G) (fun H => if ε < |f H| then 1 else 0) := by
    unfold event
    apply pmfMean_congr
    intro x _
    split_ifs <;> rfl
  apply he.le.trans
  exact h.trans ((div_le_iff₀ (sq_pos_of_pos hε)).mpr (hh G B hG).le)

/-- B can depend on all edges surviving at the prefix. The bound is uniform in
the rule B. No access to future choices is granted to B. -/
theorem predictable_thinning (B : ∀ n, Graph n → Graph n) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => event (joint n) (fun z =>
      ε < |share z.1 (B n z.1) z.2 / cavityReference (prefixD n) 1 -
        share z.1 (B n z.1) z.1|)) atTop (𝓝 0) := by
  apply conditional_transfer (fun n G H =>
    ε < |share G (B n G) H / cavityReference (prefixD n) 1 - share G (B n G) G|)
  intro c C hc δ hδ
  filter_upwards [mask_tail c C hc ε δ hε hδ] with n hh
  exact fun G hG => hh G (B n G) hG

end
end JSP960
