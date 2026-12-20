import JSP960.Quantitative
import JSP960.PrefixStructure
import JSP960.TerminalCut
import JSP960.Statistics

/-! Entry point for JSP-000960 (Erdős 1155). The stochastic model is
OAI.SharpTerminalLeave.Model, using unordered two-element edge sets.
The structure component of the question is open-ended. Each property
verified here has its own quantifiers below. -/
open Filter OAI.SharpTerminalLeave
open scoped Topology Classical
namespace JSP960

/-- Quantitative questions and a collection of structural conclusions.
Volume is simultaneous over vertex sets. Cut estimates hold for any
sequence of disjoint sets fixed before revealing the final graph. -/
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
    (∀ K : ℝ, Tendsto (fun n : ℕ => (n : ℝ)^K * probability n
      (fun G => ¬ LocalCaps n G)) atTop (𝓝 0)) :=
  ⟨fun _ _ h => terminal_triangle_free h, expected_order, terminal_tail,
    degree_mse_tendsto, typical_degree, codegree_mean_limit, uniform_volume,
    terminal_cut, localCaps_superpolynomial⟩

end JSP960
