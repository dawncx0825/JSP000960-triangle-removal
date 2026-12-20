import JSP960.UniformCuts
import JSP960.Distances
import JSP960.CycleLimit
import JSP960.Family
import JSP960.Quantitative
import JSP960.PrefixStructure
import JSP960.TerminalCut
import JSP960.Statistics

/-! Entry point for JSP-000960 (Erdős 1155). The stochastic model is
OAI.Combinatorics.TriangleRemoval.Model, using unordered two-element edge sets.
The structure component of the question is open-ended. Each property
verified here has its own quantifiers below. -/
open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960

/-- Quantitative questions and a collection of structural conclusions.
Volume and cuts hold simultaneously over sets chosen after observing the graph.
The distance statement allows an exceptional fraction of ordered pairs. -/
theorem terminal_results :
    (∀ n, ∀ G ∈ (terminalLaw n).support, triangles G = ∅) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ (3 / 2 : ℝ) ≤ expectation n (fun G => (G.card : ℝ)) ∧
      expectation n (fun G => (G.card : ℝ)) ≤ b * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ C : ℝ, sharpConstant < C → Tendsto (fun n => probability n (fun G =>
      C * (n : ℝ) ^ (3 / 2 : ℝ) < (G.card : ℝ))) atTop (𝓝 0)) ∧
    Tendsto (fun n => expectation n degreeMSE) atTop (𝓝 0) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → Tendsto (fun n => probability n (fun G =>
      δ < ((atypical G ε).card : ℝ) / n)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
      ε < |codegreeMean G - 1/2|)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
      ∃ S : Finset (Fin n), ε < |volumeError G S|)) atTop (𝓝 0)) ∧
    (∀ S T : ∀ n, Finset (Fin n), (∀ n, Disjoint (S n) (T n)) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
        ε < cutDeviation (S n) (T n) G)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
      ∃ x : Spectral.Vec n, Spectral.E x ≤ n ∧ ε^2*n < Spectral.E (Spectral.residual G x)))
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
      ∃ S U : Finset (Fin n), Disjoint S U ∧ ε < cutDeviation S U G)) atTop (𝓝 0)) ∧
    (∀ α ε : ℝ, 0 < α → 0 < ε → Tendsto (fun n => probability n (fun G =>
      ∃ S U : Finset (Fin n), Disjoint S U ∧ α*n ≤ (S.card : ℝ) ∧ α*n ≤ (U.card : ℝ) ∧
        ε*(sharpConstant*cutFraction S U) < cutDeviation S U G)) atTop (𝓝 0)) ∧
    (∀ α : ℝ, 0 < α → Tendsto (fun n => probability n (fun G =>
      ∃ S : Finset (Fin n), Independent G S ∧ α*n ≤ (S.card : ℝ))) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
      ε < Spectral.walkError G)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability n (fun G =>
      ε < missedFraction G)) atTop (𝓝 0)) ∧
    Tendsto (fun n => expectation n (fun G =>
      |Six.scaledCount (Six.labelled G) - 1/8|)) atTop (𝓝 0) ∧
    Tendsto (fun n => expectation n (fun G =>
      |Six.scaledCount (Six.induced G) - 1/8|)) atTop (𝓝 0) ∧
    (∀ K : ℝ, Tendsto (fun n : ℕ => (n : ℝ)^K * probability n
      (fun G => ¬ LocalCaps n G)) atTop (𝓝 0)) :=
  ⟨fun _ _ h => terminal_triangle_free h, expected_order, terminal_tail,
    degree_mse_tendsto, typical_degree, codegree_mean_limit, uniform_volume,
    terminal_cut, Spectral.operator_limit, uniform_cut, linear_cuts, independent_sublinear,
    Spectral.walk_concentration, typical_distance, Six.labelled_L1, Six.induced_L1,
    localCaps_superpolynomial⟩

end JSP960
