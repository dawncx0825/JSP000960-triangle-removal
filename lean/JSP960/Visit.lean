import OAI.Combinatorics.TriangleRemoval.Main

/-! Repeated queries can be detected using a single fixed priority table.
The equality concerns the flag, even though the rest of the fresh run changes
after the first repeated request. -/
open OAI.SharpTerminalLeave OAI.SharpTerminalLeave.ExposureTree
open scoped Classical
namespace JSP960

section
variable {K V O U A : Type} [DecidableEq K]

def visits (ω : K → V) (t : K) : ExposureTree K V O → ℕ
  | .done _ => 0
  | .ask k g => (if k = t then 1 else 0) + visits ω t (g (ω k))

def Safe (ω : K → V) (P : ExposureTree K V O) (seen : Finset K) : Prop :=
  ∀ t, visits ω t P + (if t ∈ seen then 1 else 0) ≤ 1

lemma safe_ask (ω : K → V) (k : K) (g : V → ExposureTree K V O) (seen : Finset K) :
    Safe ω (.ask k g) seen ↔ k ∉ seen ∧ Safe ω (g (ω k)) (insert k seen) := by
  unfold Safe
  simp only [visits,Finset.mem_insert]
  constructor
  · intro h
    have hk : k ∉ seen := by
      intro hmem
      have hh := h k
      simp only [ite_eq_left hmem,ite_true] at hh
      omega
    refine ⟨hk,fun t => ?_⟩
    by_cases ht : k = t
    · subst t
      simpa [hk,add_comm] using h k
    · simpa [ht,Ne.symm ht] using h t
  · rintro ⟨hk,h⟩ t
    by_cases ht : k = t
    · subst t
      simpa [hk,add_comm] using h k
    · simpa [ht,Ne.symm ht] using h t

lemma coupled_safe (ν : K → PMF V) (ω : K → V) (P : ExposureTree K V O)
    (seen : Finset K) (z : O × Bool) (hz : z ∈ (coupled ν ω P seen).support) :
    z.2 = false ↔ Safe ω P seen := by
  induction P generalizing seen with
  | done o =>
    have he : z = (o,false) := by simpa [coupled] using hz
    subst z
    simp [Safe,visits]
    intro t
    split <;> omega
  | ask k g ih =>
    rw [safe_ask]
    by_cases hk : k ∈ seen
    · simp only [coupled,ite_eq_left hk,PMF.mem_support_bind_iff] at hz
      obtain ⟨v,_,hv⟩ := hz
      obtain ⟨w,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      have h : z.2 = true := by rw [← he]
      simp [h,hk]
    · rw [coupled,ite_eq_right hk] at hz
      simpa [hk] using ih (ω k) (insert k seen) hz

theorem flag_law [Fintype K] [Fintype V] [DecidableEq V] (ν : K → PMF V)
    (P : ExposureTree K V O) :
    (freshRecorded ν P ∅).map Prod.snd =
      (productPMF ν).map (fun ω => decide (¬ Safe ω P ∅)) := by
  rw [← coupled_independent_law_empty,PMF.map_bind]
  change _ = (productPMF ν).bind (fun ω => PMF.pure (decide (¬ Safe ω P ∅)))
  apply pmf_bind_congr_on_support
  intro ω _
  rw [← PMF.map_const (coupled ν ω P ∅)]
  unfold PMF.map
  apply pmf_bind_congr_on_support
  intro z hz
  have hh := coupled_safe ν ω P ∅ z hz
  change PMF.pure z.2 = PMF.pure (decide (¬ Safe ω P ∅))
  cases h : z.2 <;> simp_all

lemma visits_bind (ω : K → V) (t : K) (P : ExposureTree K V O)
    (f : O → ExposureTree K V U) :
    visits ω t (P.bind f) = visits ω t P + visits ω t (f (evaluate ω P)) := by
  induction P with
  | done o => simp [ExposureTree.bind,visits,evaluate]
  | ask k g ih => simp only [ExposureTree.bind,visits,ih,evaluate,add_assoc]

lemma visits_expose (ω : K → V) (t : K) (key : A → K) (as : List A) :
    visits ω t (exposeLabeled key as) =
      (as.map fun a => if key a = t then 1 else 0).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [exposeLabeled,visits,visits_bind,ih]

end
end JSP960
