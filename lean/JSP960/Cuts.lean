import JSP960.Mixing
import JSP960.Predictable

/-! Cuts measured in units of the total edge count. -/
open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960
noncomputable section
variable {n : ℕ}

def cut (S T : Finset (Fin n)) : Graph n :=
  (S ×ˢ T).image fun z => {z.1,z.2}

lemma cut_count (G : Graph n) {S T : Finset (Fin n)} (hd : Disjoint S T) :
    ((G ∩ cut S T).card : ℝ) = ∑ v ∈ T, ∑ u ∈ S, adj G u v := by
  let f : Fin n × Fin n → Finset (Fin n) := fun z => {z.1,z.2}
  let W := (S ×ˢ T).filter fun z => f z ∈ G
  have hi : Set.InjOn f W := by
    rintro ⟨u,v⟩ hz ⟨x,y⟩ hw he
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
    change ({u,v} : Finset (Fin n)) = {x,y} at he
    have h₁ : u ∈ ({x,y} : Finset (Fin n)) := he ▸ (by simp)
    have h₂ : v ∈ ({x,y} : Finset (Fin n)) := he ▸ (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (fun eq => Finset.disjoint_left.mp hd hu (eq.symm ▸ hy)))
      (h₂.resolve_left (fun eq => Finset.disjoint_left.mp hd hx (eq ▸ hv)))
  have hset : G ∩ cut S T = W.image f := by
    ext e
    simp only [cut,Finset.mem_inter,Finset.mem_image,W,Finset.mem_filter]
    change (e ∈ G ∧ ∃ z ∈ S ×ˢ T, f z = e) ↔ _
    constructor
    · rintro ⟨he,z,hz,rfl⟩
      exact ⟨z,⟨hz,he⟩,rfl⟩
    · rintro ⟨z,⟨hz,he⟩,rfl⟩
      exact ⟨he,z,hz,rfl⟩
  rw [hset,Finset.card_image_iff.mpr hi,Finset.sum_comm]
  change (((S ×ˢ T).filter (fun z => f z ∈ G)).card : ℝ) = _
  rw [← Finset.sum_boole,Finset.sum_product]
  rfl

lemma cut_error_sq {c C : ℝ} {G : Graph n} (hg : GoodPrefixGraph n c C G)
    (hp : 0 < prefixDensity n) {S T : Finset (Fin n)} (hd : Disjoint S T) :
    (((G ∩ cut S T).card : ℝ) - T.card * (S.card * prefixDensity n))^2 ≤
      (n : ℝ)^3 * (3 * (n : ℝ)^(-c) * prefixD n + 1) := by
  let f := fun w => ∑ u ∈ S, center G u w
  have hc := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have ht : (T.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hsum : ∑ v ∈ T, f v = ((G ∩ cut S T).card : ℝ) -
      T.card * (S.card * prefixDensity n) := by
    rw [cut_count G hd]
    simp [f,center,Finset.sum_sub_distrib]
  rw [← hsum]
  apply hc.trans
  have he : ∑ v ∈ T, (f v)^2 ≤ ∑ v, (f v)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => sq_nonneg _)
  apply (mul_le_mul ht (he.trans (column_energy hg hp S))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)).trans
  exact le_of_eq (by ring)

def cutFraction (S T : Finset (Fin n)) : ℝ :=
  2 * T.card * S.card / (n : ℝ)^2

lemma prefix_mixing (c C : ℝ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, GoodPrefixGraph n c C G →
      ∀ S T : Finset (Fin n), Disjoint S T →
      |share G (cut S T) G - cutFraction S T| < ε := by
  have hδ : Tendsto (fun n : ℕ => (n : ℝ)^(-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (((hδ.const_mul 3).add prefixD_inv_tendsto).const_mul 4)
  filter_upwards [ht.eventually_lt_const (show (4 : ℝ)*(3*0+0) < ε^2 by
    simpa using sq_pos_of_pos hε),prefix_scales_eventually_pos,eventually_gt_atTop (0 : ℕ)]
    with n he hp hn
  intro G hg S T hd
  have hpn := hp.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < prefixM n := by unfold prefixM; positivity
  have hD : 0 < prefixD n := by unfold prefixD; positivity
  have id₁ : share G (cut S T) G - cutFraction S T =
      (((G ∩ cut S T).card : ℝ) - T.card * (S.card * prefixDensity n)) / prefixM n := by
    unfold share cutFraction
    rw [hg.2.1]
    unfold prefixM
    field_simp
  have id₂ : (n : ℝ)^3 * (3 * (n : ℝ)^(-c) * prefixD n + 1) =
      4 * (3 * (n : ℝ)^(-c) + 1 / prefixD n) * (prefixM n)^2 := by
    unfold prefixM prefixD
    field_simp
    ring
  have hsq : (share G (cut S T) G - cutFraction S T)^2 < ε^2 := by
    rw [id₁,div_pow]
    apply (div_lt_iff₀ (sq_pos_of_pos hm)).mpr
    apply (cut_error_sq hg hpn hd).trans_lt
    rw [id₂]
    exact mul_lt_mul_of_pos_right he (sq_pos_of_pos hm)
  exact abs_lt_of_sq_lt_sq hsq hε.le

end
end JSP960
