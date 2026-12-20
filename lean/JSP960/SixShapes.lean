import JSP960.ForestSeed

/-! Four-vertex forests used to cover a six-cycle. -/
open OAI.SharpTerminalLeave
namespace JSP960.Six
variable {n : ℕ}

def shape (m : Bool) : Graph 4 :=
  if m then {{0,1},{2,3}} else {{0,1},{1,2},{2,3}}

def size (m : Bool) : ℕ := if m then 2 else 3

lemma shape_size (m : Bool) : (shape m).card = size m := by
  cases m <;> decide

lemma shape_order (m : Bool) : ForestOrder 4 id (shape m) := by
  unfold ForestOrder
  cases m <;> decide

lemma shape_vertices (m : Bool) : seedVertices (shape m) = Finset.univ := by
  cases m <;> decide

def place {k : ℕ} (x : Fin k ↪ Fin n) (E : Graph k) : Graph n :=
  E.image (Finset.image x)

lemma place_card {k : ℕ} (x : Fin k ↪ Fin n) (E : Graph k) :
    (place x E).card = E.card :=
  Finset.card_image_of_injective _ (Finset.image_injective x.injective)

lemma placed_vertices {k : ℕ} (x : Fin k ↪ Fin n) (E : Graph k) :
    seedVertices (place x E) = (seedVertices E).image x := by
  ext y
  simp only [seedVertices,place,Finset.mem_biUnion,Finset.mem_image,id_eq]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hy⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨z,⟨e,he,hz⟩,rfl⟩
  · rintro ⟨z,⟨e,he,hz⟩,rfl⟩
    exact ⟨e.image x,⟨e,he,rfl⟩,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩

lemma seed_criterion {E : Graph n} {k : ℕ} (x : Fin k ↪ Fin n)
    (h : seedVertices E = Finset.univ.image x) (ho : ForestOrder k x E) :
    ForestSeed E := by
  have hcard : (seedVertices E).card = k := by
    rw [h,Finset.card_image_of_injective _ x.injective,Finset.card_univ,Fintype.card_fin]
  unfold ForestSeed
  rw [hcard]
  let f : Fin k → ↥(seedVertices E) := fun i =>
    ⟨x i,by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hi : Function.Injective f := fun _ _ he => x.injective (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rw [h] at hy
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hy
    exact ⟨i,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,ho⟩

lemma placed_forest (m : Bool) (x : Fin 4 ↪ Fin n) :
    ForestSeed (place x (shape m)) := by
  apply seed_criterion x
  · rw [placed_vertices,shape_vertices]
  have hs := shape_order m
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.card_image_of_injective _ x.injective).trans (hs.1 a ha)
  · have back (u v : Fin 4) (h : {x u,x v} ∈ place x (shape m)) :
        {u,v} ∈ shape m := by
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
      have hh : e = {u,v} := Finset.image_injective x.injective
        (heq.trans (by simp))
      rwa [← hh]
    intro v a b hv ha hb he hf
    exact congrArg x (hs.2 v a b hv ha hb (back a v he) (back b v hf))


abbrev Slot := Bool × Fin 6
def hex : Graph 6 := {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0}}

def offset (m : Bool) (j : Fin 4) : Fin 6 :=
  if m then ![0,1,3,4] j else ![0,1,2,3] j

def loc (i : Slot) (j : Fin 4) : Fin 6 := i.2 + offset i.1 j

def slot (i : Slot) : Fin 4 ↪ Fin 6 where
  toFun := loc i
  inj' := by
    have he : ∀ m : Bool, ∀ x y : Fin 4, offset m x = offset m y → x = y := by decide
    exact fun x y h => he i.1 x y (add_left_cancel h)

def stencil (i : Slot) : Graph 6 := place (slot i) (shape i.1)
def first (i : Slot) : Fin 6 := i.2 + if i.1 then 2 else 4
def last (i : Slot) : Fin 6 := i.2 + 5

lemma hex_card : hex.card = 6 := by decide
lemma stencil_sub : ∀ i, stencil i ⊆ hex := by
  intro i
  rcases i with ⟨m,j⟩
  cases m <;> fin_cases j <;> decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
lemma hex_cover : ∀ e ∈ hex, ∀ f ∈ hex, ∃ i, e ∈ stencil i ∧ f ∈ stencil i := by
  decide

lemma slots_complete (i : Slot) :
    ∀ v : Fin 6, v = first i ∨ v = last i ∨ ∃ j, slot i j = v := by
  rcases i with ⟨m,j⟩
  cases m <;> fin_cases j <;> decide

lemma ends (i : Slot) :
    ({slot i 3,last i} ∈ hex ∨ {first i,last i} ∈ hex) ∧
    {slot i 0,last i} ∈ hex ∧ last i ≠ slot i 0 ∧ first i ≠ slot i 0 ∧
    (if i.1 then {slot i 1,first i} ∈ hex ∧ {slot i 2,first i} ∈ hex ∧
      {slot i 3,last i} ∈ hex else {slot i 3,first i} ∈ hex ∧ {first i,last i} ∈ hex) := by
  rcases i with ⟨m,j⟩
  cases m <;> fin_cases j <;> decide

def queries (x : Fin 6 ↪ Fin n) := place x hex
def piece (i : Slot) (x : Fin 6 ↪ Fin n) := place x (stencil i)

lemma piece_id (i : Slot) (x : Fin 6 ↪ Fin n) :
    piece i x = place ((slot i).trans x) (shape i.1) := by
  simp only [piece,stencil,place,Finset.image_image,Function.comp_def]
  rfl

lemma piece_sub (x : Fin 6 ↪ Fin n) (i : Slot) : piece i x ⊆ queries x :=
  Finset.image_mono (Finset.image x) (stencil_sub i)

lemma piece_cover (x : Fin 6 ↪ Fin n) :
    ∀ e ∈ queries x, ∀ f ∈ queries x, ∃ i, e ∈ piece i x ∧ f ∈ piece i x := by
  intro e he f hf
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨i,hi,hj⟩ := hex_cover a ha b hb
  exact ⟨i,Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hj⟩

end JSP960.Six
