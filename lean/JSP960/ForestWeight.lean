import JSP960.ForestCount

/-! Adapted from OpenAI's TriangleRemoval development (Apache-2.0).
Modified by the JSP960 project for adjacent edge queries. See SOURCES.md. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical Topology Matrix.Norms.Operator
namespace OAI.SharpTerminalLeave

lemma forest_boundedEmbeddedWitness_weight_sum {n R d : ℕ} (G : Graph n) (r : ℕ)
    (hR : R ≤ 4) (hm : 0 ≤ forestMass n R r) (v : WitnessDimensions R d → ℝ)
    (hv : ∀ q, 0 ≤ v q) :
    (∑ W : BoundedEmbeddedWitness G R d, if forest_WitnessEmbeddingBound r W then v W.1 else 0) ≤
      ∑ q : WitnessDimensions R d,
        64*(q.val.1.val^2*6^q.val.2.val : ℕ) *
          (forestMass n R r*(2*prefixD n)^q.val.2.val/prefixD n^50)*v q := by
  classical
  have hD : 0 ≤ prefixD n := by unfold prefixD; positivity
  let B (q : WitnessDimensions R d) :=
    forestMass n R r*(2*prefixD n)^q.val.2.val/prefixD n^50
  have hB (q : WitnessDimensions R d) : 0 ≤ B q := by dsimp only [B]; positivity
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro q _
  rw [Fintype.sum_sigma]
  have hqR : R ≤ q.val.1.val := by have h := q.property; omega
  calc
    _ ≤ ∑ E : {E : Graph q.val.1 // E ∈ seedPatternChoices q.val.1 R},
        (q.val.1.val^2*6^q.val.2.val : ℕ)*B q*v q := by
      apply Finset.sum_le_sum
      intro E _
      let Code := IndexedWitnessCode E.val (dimensionBirth q) (suffixProjection q.property)
      have hc := indexedWitnessCode_card_bound E.val (dimensionBirth q)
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
    _ = (seedPatternChoices q.val.1 R).card *
        ((q.val.1.val^2*6^q.val.2.val : ℕ)*B q*v q) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ 64*((q.val.1.val^2*6^q.val.2.val : ℕ)*B q*v q) := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (seedPatternChoices_card hqR hR))
        (mul_nonneg (mul_nonneg (by positivity) (hB q)) (hv q))
    _ = _ := by dsimp only [B]; ring

theorem forest_witness_dimensions_weight_sum {R d : ℕ} {m D C x : ℝ}
    (hR : R ≤ 4) (hm : 0 ≤ m) (hD : 0 ≤ D) (hC : 0 ≤ C) (hx : 0 ≤ x) :
    (∑ q : WitnessDimensions R d,
      64*(q.val.1.val^2*6^q.val.2.val : ℕ)*
        (m*(2*D)^q.val.2.val/D^50)*
          (C^3*((3*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)))) ≤
      (2048*m*C^3/D^50)*Real.exp (45*D*x) := by
  have hnon : 0 ≤ (2048*m*C^3/D^50) := by positivity
  calc
    _ ≤ ∑ q : WitnessDimensions R d,
        (2048*m*C^3/D^50)*((45*D*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro q _
      have hmark := pattern_marks_exponential (s := q.val.2.val) hR
      rw [← q.property] at hmark
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmark (by norm_num : (0 : ℝ) ≤ 64))
          (show 0 ≤ m*(2*D)^q.val.2.val/D^50 by positivity))
        (show 0 ≤ C^3*((3*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)) by positivity)
      apply hh.trans_eq
      have hp : (15/2 : ℝ)^q.val.2.val*(2*D)^q.val.2.val*(3*x)^q.val.2.val =
          (45*D*x)^q.val.2.val := by
        rw [← mul_pow,← mul_pow]
        congr 1
        ring
      calc
        _ = (2048*m*C^3/D^50)*
            (((15/2 : ℝ)^q.val.2.val*(2*D)^q.val.2.val*(3*x)^q.val.2.val)/
              (q.val.2.val.factorial : ℝ)) := by ring
        _ = _ := by rw [hp]
    _ = (2048*m*C^3/D^50)*
        (∑ s ∈ Finset.range (2*d+1), (45*D*x)^s/(s.factorial : ℝ)) := by
      rw [← Finset.mul_sum, witness_dimensions_sum (R := R) (d := d)
        (fun s => (45*D*x)^s/(s.factorial : ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_exp_series_le (by positivity) _) hnon


lemma forest_witness_total_weight_bound {n R d r : ℕ} (G : Graph n) (hR : R ≤ 4)
    (hm : 0 ≤ forestMass n R r) {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) :
    (∑ W : BoundedEmbeddedWitness G R d, if forest_WitnessEmbeddingBound r W then
      C^3*((3*x)^W.1.val.2.val/(W.1.val.2.val.factorial : ℝ)) else 0) ≤
      (2048*forestMass n R r*C^3/prefixD n^50)*Real.exp (45*prefixD n*x) := by
  have hD : 0 ≤ prefixD n := by unfold prefixD; positivity
  apply (forest_boundedEmbeddedWitness_weight_sum G r hR hm
    (fun q => C^3*((3*x)^q.val.2.val/(q.val.2.val.factorial : ℝ)))
    (fun _ => by positivity)).trans
  exact forest_witness_dimensions_weight_sum hR hm hD hC hx

end OAI.SharpTerminalLeave
