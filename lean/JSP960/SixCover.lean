import JSP960.SixFibres
import JSP960.Family
open Filter OAI.SharpTerminalLeave
open scoped Classical Topology
namespace JSP960.Six
noncomputable section
variable {n : ℕ}

def scale (n : ℕ) : ℝ := (n : ℝ)^3 * prefixD n^3

def Clean (G : Graph n) (x : Fin 6 ↪ Fin n) : Prop :=
  queries x ⊆ G ∧ (QueryCall.mk [] (queries x) none).Separated (triangleHypergraph G)

def copies (G : Graph n) := Finset.univ.filter (Clean G)

lemma good_caps {G : Graph n} {c C : ℝ} (hg : GoodPrefixGraph n c C G)
    (h : (n : ℝ)^(-c) ≤ 1) (hp : 0 < prefixDensity n) :
    Caps G (2*prefixD n) (2*((n : ℝ)*prefixDensity n)) := by
  constructor
  · intro v
    linarith [(abs_le.mp (hg.2.2.1 v)).2,
      mul_le_mul_of_nonneg_right h (show 0 ≤ n * prefixDensity n by positivity)]
  · intro v w hvw
    linarith [(abs_le.mp (hg.2.2.2.1 v w hvw)).2,
      mul_le_mul_of_nonneg_right h (show 0 ≤ prefixD n by unfold prefixD; positivity)]

lemma cost (m : Bool) (n : ℕ) :
    256*((if m then 2*prefixD n else 2*((n : ℝ)*prefixDensity n))*(2*prefixD n))
      * forestMass n 4 (size m) ≤ 8192*scale n := by
  cases m <;> norm_num [size,scale,forestMass,prefixD]
  · exact le_of_eq (by ring)
  · ring_nf
    gcongr
    norm_num

lemma clean_cover {G : Graph n} (hp : 0 < prefixDensity n)
    (h : Caps G (2*prefixD n) (2*((n : ℝ)*prefixDensity n)))
    (S : Finset (Fin 6 ↪ Fin n)) (hs : ∀ x ∈ S, Clean G x) :
    ForestCover G S queries piece (8192*scale n) := by
  refine ⟨fun x hx => (hs x hx).1,fun x hx => (hs x hx).2,
    fun x _ => piece_sub x,fun x _ => piece_cover x,?_⟩
  intro i
  have hD : 0 ≤ 2*prefixD n := by unfold prefixD; positivity
  have hΔ : 0 ≤ 2*((n : ℝ)*prefixDensity n) := by positivity
  refine ⟨size i.1,4,_,?_,?_,?_,by norm_num,cost i.1 n,
    piece_fibre i hD hΔ h S (fun x hx => (hs x hx).1),?_⟩
  · split <;> positivity
  · unfold size; split <;> norm_num
  · unfold size; split <;> norm_num
  intro x hx
  have hi := piece_sub x i
  refine ⟨?_,hi.trans (hs x hx).1,?_,piece_vcard i x,?_⟩
  · rw [piece_id]
    exact placed_forest _ _
  · rw [piece_id,place_card,shape_size]
  · intro T ht
    exact (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) hi)).trans
      ((hs x hx).2 T ht)

theorem clean_error (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
    ∀ S : Finset (Fin 6 ↪ Fin n), (∀ x ∈ S, Clean G x) →
      ∑ x ∈ S, |focusSurvival G (queries x) - cavityProduct G (queries x)| ≤
      12 * (2048 * (8192 * scale n) * ((1+2*prefixD n)^75/prefixD n^90)) := by
  filter_upwards [family_cavity_error c C hc,prefix_scales_eventually_pos,
    eventually_ge_atTop (1 : ℕ)] with n he hp hn
  intro G hg S hs
  have hh : (n : ℝ)^(-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hc.le)
  have h := he G hg S queries piece _ (clean_cover hp.1 (good_caps hg hh hp.1) S hs)
  simpa only [show Fintype.card Slot = 12 by norm_num [Slot], Nat.cast_ofNat] using h

end
end JSP960.Six
