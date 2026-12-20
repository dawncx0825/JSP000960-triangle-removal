import JSP960.Visit
open OAI.SharpTerminalLeave OAI.SharpTerminalLeave.ExposureTree
open scoped Classical
namespace JSP960

section
variable {K V A : Type} [DecidableEq K] (ω : K → V)
  (r : A → ℕ) (f : A → ExposureTree K V Bool)

def eligible (L : List A) (a : A) : Prop :=
  ∀ b ∈ L, r b < r a → evaluate ω (f b) = false

lemma visits_ordered (t : K) (L : List A) (hs : L.Pairwise (fun a b => r a < r b)) :
    visits ω t (checkNone (L.map f)) =
      (L.map fun a => if eligible ω r f L a then visits ω t (f a) else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    have hel : eligible ω r f (x :: L) x := by
      intro b hb h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (lt_irrefl _ h).elim
      · exact (not_lt_of_ge (hx b hb).le h).elim
    rw [List.map_cons,checkNone,visits_bind,List.map_cons,List.sum_cons,ite_eq_left hel]
    cases he : evaluate ω (f x)
    · simp only [Bool.false_eq_true,ite_false,ih hs]
      congr 2
      apply List.map_congr_left
      intro a ha
      have hid : eligible ω r f (x :: L) a ↔ eligible ω r f L a := by
        simp [eligible,he]
      simp [hid]
    · rw [ite_eq_left rfl,visits]
      have hz : (L.map fun a => if eligible ω r f (x :: L) a then visits ω t (f a) else 0) =
          L.map (fun _ => (0 : ℕ)) := by
        apply List.map_congr_left
        intro a ha
        have hn : ¬ eligible ω r f (x :: L) a := by
          intro h
          have := h x (by simp) (hx a ha)
          simp_all
        simp [hn]
      simp [hz]
end

section
variable {K V A : Type} [DecidableEq K]
  (ω : K → V) (r : A → ℕ) (f : A → ExposureTree K V Bool)

def due (S : Finset A) (a : A) : Prop :=
  ∀ b ∈ S, r b < r a → evaluate ω (f b) = false

lemma visits_sorted {B : Type} (g : A → B) (rank : B → ℕ) (F : B → ExposureTree K V Bool)
    (t : K) (S : Finset A) (hi : Set.InjOn (fun a => rank (g a)) S) :
    visits ω t (checkNone (((S.toList.map g).mergeSort
        (fun x y => rank x ≤ rank y)).map F)) =
      ∑ a ∈ S, if due ω (fun x => rank (g x)) (fun x => F (g x)) S a
        then visits ω t (F (g a)) else 0 := by
  let L := (S.toList.map g).mergeSort (fun x y => rank x ≤ rank y)
  have hp : L.Perm (S.toList.map g) := List.mergeSort_perm _ _
  have hmem (b : B) : b ∈ L ↔ ∃ a ∈ S, g a = b := by
    rw [hp.mem_iff,List.mem_map]
    simp
  have hpair : L.Pairwise (fun a b => rank a ≤ rank b) := by
    have hs := List.pairwise_mergeSort (le := fun x y => decide (rank x ≤ rank y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      (S.toList.map g)
    simpa only [decide_eq_true_eq] using hs
  have hnod : L.Nodup := hp.nodup_iff.mpr (S.nodup_toList.map_on (by
    intro a ha b hb he
    exact hi (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) (congrArg rank he)))
  have hs : L.Pairwise (fun a b => rank a < rank b) := by
    apply (hpair.and hnod).imp_of_mem
    intro a b ha hb h
    obtain ⟨x,hx,rfl⟩ := (hmem a).mp ha
    obtain ⟨y,hy,rfl⟩ := (hmem b).mp hb
    exact lt_of_le_of_ne h.1 (fun e => h.2 (congrArg g (hi hx hy e)))
  rw [visits_ordered ω rank F t L hs,(hp.map _).sum_eq,List.map_map,Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro a _
  have he : eligible ω rank F L (g a) ↔
      due ω (fun x => rank (g x)) (fun x => F (g x)) S a := by
    unfold eligible due
    simp only [hmem,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  simp only [Function.comp_apply,he]

end
end JSP960
