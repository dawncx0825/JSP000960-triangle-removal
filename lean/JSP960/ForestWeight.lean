import JSP960.ForestCount

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

lemma wide_indexed_attachment_choices_le_two {K s : ℕ} (E : Finset (Finset (Fin K))) (birth : Fin s → Fin K)
    (hE : E.card ≤ 3) (F : PathForest s) (f : Fin s → Finset (Fin K))
    (hf : f ∈ indexedAttachmentFamily E birth F) (i : Fin s) :
    (prefixChoiceValues (indexedAttachmentFamily E birth F) f i).card ≤ 3 := by
  classical
  have hf' : ValidIndexedAttachments E birth F f := (mem_indexedAttachmentFamily _ _ _ _).mp hf
  cases hp : F.parent i with
  | none =>
    apply (Finset.card_le_card (t := E) ?_).trans hE
    intro e he
    obtain ⟨g,hg,_,rfl⟩ := (mem_prefixChoiceValues _ _ _ _).mp he
    have hvalid : ValidIndexedAttachments E birth F g := (mem_indexedAttachmentFamily _ _ _ _).mp hg
    simpa only [hp] using hvalid.2 i
  | some p =>
    let C : Finset (Finset (Fin K)) :=
      (f p).image (fun u => {birth p,u})
    have hsub : prefixChoiceValues (indexedAttachmentFamily E birth F) f i ⊆ C := by
      intro e he
      obtain ⟨g,hgS,hprev,rfl⟩ := (mem_prefixChoiceValues _ _ _ _).mp he
      have hvalid : ValidIndexedAttachments E birth F g := (mem_indexedAttachmentFamily _ _ _ _).mp hgS
      have hgp : g p = f p := hprev p (F.property i p hp)
      have hgi := hvalid.2 i
      rw [hp] at hgi
      obtain ⟨u,hu,heq⟩ := hgi
      exact Finset.mem_image.mpr ⟨u,by simpa only [hgp] using hu,heq.symm⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ((hf'.1 p).trans (by norm_num)))

theorem wide_fixed_forest_indexed_attachment_count {K s : ℕ} (E : Finset (Finset (Fin K))) (birth : Fin s → Fin K)
    (hE : E.card ≤ 3) (F : PathForest s) : (indexedAttachmentFamily E birth F).card ≤ 3^s :=
  finite_branching_family_bound _ 3 (wide_indexed_attachment_choices_le_two E birth hE F)
open Classical in

theorem wide_marked_indexed_attachment_pattern_count {K s : ℕ}
    (E : Finset (Finset (Fin K))) (birth : Fin s → Fin K) (hE : E.card ≤ 3) (a b : Option (Fin s)) :
    Fintype.card (Σ F : {F : PathForest s // ∀ v, F.OnPath a v ∨ F.OnPath b v},
      {f // f ∈ indexedAttachmentFamily E birth F.val}) ≤ 9^s := by
  classical
  rw [Fintype.card_sigma]
  calc
    ∑ F : {F : PathForest s // ∀ v, F.OnPath a v ∨ F.OnPath b v},
        Fintype.card {f // f ∈ indexedAttachmentFamily E birth F.val}
      ≤ ∑ _F : {F : PathForest s // ∀ v, F.OnPath a v ∨ F.OnPath b v}, 3^s := by
        apply Finset.sum_le_sum
        intro F _
        simpa only [Fintype.card_coe] using wide_fixed_forest_indexed_attachment_count E birth hE F.val
    _ = Fintype.card {F : PathForest s // ∀ v, F.OnPath a v ∨ F.OnPath b v} * 3^s := by
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    _ ≤ 3^s * 3^s := Nat.mul_le_mul_right _ (PathForest.two_path_forest_count a b)
    _ = 9^s := by rw [← Nat.mul_pow]

open Classical in

theorem all_wide_marked_indexed_attachment_pattern_count {K s : ℕ} {M : Type*} [Fintype M]
    (E : Finset (Finset (Fin K))) (birth : Fin s → Fin K) (hE : E.card ≤ 3) (mark : M → Option (Fin s)) :
    Fintype.card (Σ ab : M × M,
      Σ F : {F : PathForest s // ∀ v, F.OnPath (mark ab.1) v ∨ F.OnPath (mark ab.2) v},
        {f // f ∈ indexedAttachmentFamily E birth F.val}) ≤ (Fintype.card M)^2 * 9^s := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ab : M × M, 9^s := by
      apply Finset.sum_le_sum
      intro ab _
      exact wide_marked_indexed_attachment_pattern_count E birth hE _ _
    _ = (Fintype.card M)^2 * 9^s := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,smul_eq_mul,pow_two]

lemma wide_indexedWitnessCode_card_bound {K s : ℕ} (E : Graph K) (birth : Fin s → Fin K)
    (hE : E.card ≤ 3) (mark : Fin K → Option (Fin s)) :
    Fintype.card (IndexedWitnessCode E birth mark) ≤ K^2*9^s := by
  simpa only [Fintype.card_fin] using all_wide_marked_indexed_attachment_pattern_count E birth hE mark

lemma wide_pattern_marks_exponential {R s : ℕ} (hR : R ≤ 4) :
    (((R+s)^2 * 9^s : ℕ) : ℝ) ≤ 32*(12 : ℝ)^s := by
  have hr : (R : ℝ) ≤ 4 := by exact_mod_cast hR
  have hp : ((R : ℝ)+(s : ℝ))^2 ≤ ((s : ℝ)+4)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith : (R : ℝ)+(s : ℝ) ≤ (s : ℝ)+4) 2
  push_cast
  calc
    _ ≤ (((s : ℝ)+4)^2)*(9 : ℝ)^s :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ (32*(5/4 : ℝ)^s)*(9 : ℝ)^s :=
      mul_le_mul_of_nonneg_right (endpoint_marks_exponential s) (by positivity)
    _ ≤ 32*(12 : ℝ)^s := by
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)


lemma forest_boundedEmbeddedWitness_weight_sum {n R d : ℕ} (G : Graph n) (r : ℕ)
    (hR : R ≤ 4) (hm : 0 ≤ forestMass n R r) (v : WitnessDimensions R d → ℝ)
    (hv : ∀ q, 0 ≤ v q) :
    (∑ W : wide_BoundedEmbeddedWitness G R d, if forest_WitnessEmbeddingBound r W then v W.1 else 0) ≤
      ∑ q : WitnessDimensions R d,
        64*(q.val.1.val^2*9^q.val.2.val : ℕ) *
          (forestMass n R r*(2*prefixD n)^q.val.2.val/prefixD n^90)*v q := by
  classical
  have hD : 0 ≤ prefixD n := by unfold prefixD; positivity
  let B (q : WitnessDimensions R d) :=
    forestMass n R r*(2*prefixD n)^q.val.2.val/prefixD n^90
  have hB (q : WitnessDimensions R d) : 0 ≤ B q := by dsimp only [B]; positivity
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro q _
  rw [Fintype.sum_sigma]
  have hqR : R ≤ q.val.1.val := by have h := q.property; omega
  calc
    _ ≤ ∑ E : {E : Graph q.val.1 // E ∈ wide_seedPatternChoices q.val.1 R},
        (q.val.1.val^2*9^q.val.2.val : ℕ)*B q*v q := by
      apply Finset.sum_le_sum
      intro E _
      let Code := IndexedWitnessCode E.val (dimensionBirth q) (suffixProjection q.property)
      have hc := wide_indexedWitnessCode_card_bound E.val (dimensionBirth q)
        (Finset.mem_filter.mp E.property).2 (suffixProjection q.property)
      rw [Fintype.sum_sigma]
      calc
        _ ≤ ∑ _w : Code, B q*v q := by
          apply Finset.sum_le_sum
          intro w _
          change (∑ _ψ : {ψ : Fin q.val.1 ↪ Fin n //
            ψ ∈ graphEmbeddingSet (decodeWitnessPattern w).2 G},
            if ((graphEmbeddingSet (decodeWitnessPattern w).2 G).card : ℝ) ≤ B q
              then v q else 0) ≤ B q*v q
          by_cases hh : ((graphEmbeddingSet (decodeWitnessPattern w).2 G).card : ℝ) ≤ B q
          · simp only [hh,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hh (hv q)
          · simp only [hh,ite_false,Finset.sum_const_zero]
            exact mul_nonneg (hB q) (hv q)
        _ = (Fintype.card Code : ℝ)*B q*v q := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hB q)) (hv q)
    _ = (wide_seedPatternChoices q.val.1 R).card *
        ((q.val.1.val^2*9^q.val.2.val : ℕ)*B q*v q) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ 64*((q.val.1.val^2*9^q.val.2.val : ℕ)*B q*v q) := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wide_seedPatternChoices_card hqR hR))
        (mul_nonneg (mul_nonneg (by positivity) (hB q)) (hv q))
    _ = _ := by dsimp only [B]; ring

theorem forest_witness_dimensions_weight_sum {R d : ℕ} {m D C x : ℝ}
    (hR : R ≤ 4) (hm : 0 ≤ m) (hD : 0 ≤ D) (hC : 0 ≤ C) (hx : 0 ≤ x) :
    (∑ q : WitnessDimensions R d,
      64*(q.val.1.val^2*9^q.val.2.val : ℕ)*
        (m*(2*D)^q.val.2.val/D^90)*
          (C^3*((3*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)))) ≤
      (2048*m*C^3/D^90)*Real.exp (72*D*x) := by
  have hnon : 0 ≤ (2048*m*C^3/D^90) := by positivity
  calc
    _ ≤ ∑ q : WitnessDimensions R d,
        (2048*m*C^3/D^90)*((72*D*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro q _
      have hmark := wide_pattern_marks_exponential (s := q.val.2.val) hR
      rw [← q.property] at hmark
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmark (by norm_num : (0 : ℝ) ≤ 64))
          (show 0 ≤ m*(2*D)^q.val.2.val/D^90 by positivity))
        (show 0 ≤ C^3*((3*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)) by positivity)
      apply hh.trans_eq
      have hp : (12 : ℝ)^q.val.2.val*(2*D)^q.val.2.val*(3*x)^q.val.2.val =
          (72*D*x)^q.val.2.val := by
        rw [← mul_pow,← mul_pow]
        congr 1
        ring
      calc
        _ = (2048*m*C^3/D^90)*
            (((12 : ℝ)^q.val.2.val*(2*D)^q.val.2.val*(3*x)^q.val.2.val)/
              (q.val.2.val.factorial : ℝ)) := by ring
        _ = _ := by rw [hp]
    _ = (2048*m*C^3/D^90)*
        (∑ s ∈ Finset.range (2*d+1), (72*D*x)^s/(s.factorial : ℝ)) := by
      rw [← Finset.mul_sum, witness_dimensions_sum (R := R) (d := d)
        (fun s => (72*D*x)^s/(s.factorial : ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_exp_series_le (by positivity) _) hnon


lemma forest_witness_total_weight_bound {n R d r : ℕ} (G : Graph n) (hR : R ≤ 4)
    (hm : 0 ≤ forestMass n R r) {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) :
    (∑ W : wide_BoundedEmbeddedWitness G R d, if forest_WitnessEmbeddingBound r W then
      C^3*((3*x)^W.1.val.2.val/(W.1.val.2.val.factorial : ℝ)) else 0) ≤
      (2048*forestMass n R r*C^3/prefixD n^90)*Real.exp (72*prefixD n*x) := by
  have hD : 0 ≤ prefixD n := by unfold prefixD; positivity
  apply (forest_boundedEmbeddedWitness_weight_sum G r hR hm
    (fun q => C^3*((3*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)))
    (fun _ => by positivity)).trans
  exact forest_witness_dimensions_weight_sum hR hm hD hC hx

end OAI.SharpTerminalLeave
