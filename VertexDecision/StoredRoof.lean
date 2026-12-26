import VertexDecision.RoofBook

namespace VertexDecision.Scan
open Cap Cap.Patch Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 430000

namespace ProbeRows

variable {I V : Type} (f : I → V × ℕ)

def index (l : List I) :=
  store (fun i =>
    let a := f i
    ((i,a.1),a.2+1)) l

theorem index_cost (l : List I) (k : ℕ) (h : ∀ i, (f i).2 ≤ k) :
    (index f l).2 ≤ 1+l.length*(k+3) :=
  store_cost _ _ (k+1) fun i => Nat.add_le_add_right (h i) 1

theorem index_size (l : List I) : (index f l).1.length = l.length := by
  simp only [index,store_eq,List.length_map]

theorem index_hit [DecidableEq I] (l : List I) (i : I) (h : i ∈ l) :
    (fetch i (index f l).1).1 = some (f i).1 := by
  simp only [index,store_eq]
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases e : i=a
    · simp [e,fetch]
    simp only [List.map_cons,fetch,ite_eq_right e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

end ProbeRows

namespace RoofBook
variable {I : Type}

abbrev Key (I : Type) := I × Row × Fin 3

def tags : Listing (Row × Fin 3) := (Listing.fin 5).prod (Listing.fin 3)
def keys (steps : List I) : List (Key I) :=
  steps.flatMap fun i => tags.data.map (Prod.mk i)

theorem keys_length (steps : List I) : (keys steps).length = steps.length*15 := by
  have z : tags.data.length = 15 := rfl
  induction steps with
  | nil => rfl
  | cons i t ih =>
    simp only [keys,List.flatMap_cons,List.length_append,List.length_map,z,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem keys_all {steps : List I} (full : ∀ i, i ∈ steps) (k : Key I) : k ∈ keys steps :=
  List.mem_flatMap.mpr ⟨k.1,full k.1,List.mem_map.mpr ⟨k.2,tags.all k.2,rfl⟩⟩

def retrieve [DecidableEq I] (a : List (Key I × Space)) (k : Key I) :=
  let z := ProbeRows.fetch k a
  (z.1.getD 0,z.2+1)

theorem retrieve_ok [DecidableEq I] {steps : List I} (full : ∀ i, i ∈ steps)
    (f : Key I → Space × ℕ) (k : Key I) :
    let a := (ProbeRows.index f (keys steps)).1
    (retrieve a k).1 = (f k).1 ∧ (retrieve a k).2 ≤ steps.length*15+2 := by
  have h := ProbeRows.fetch_cost k (ProbeRows.index f (keys steps)).1
  rw [ProbeRows.index_size,keys_length] at h
  simp only [retrieve,ProbeRows.index_hit f _ _ (keys_all full k),Option.getD_some]
  exact ⟨trivial,Nat.add_le_add_right h 1⟩

def total (u s l : ℕ) :=
  budget u s l (l+1) + (1+s*15*(reads s+3)) + (20*s+1)

theorem total_mono {u s l u' s' l' : ℕ} (x : u ≤ u') (y : s ≤ s') (z : l ≤ l') :
    total u s l ≤ total u' s' l' := by
  dsimp only [total,budget,reads,GridSweep.Catalog.fee]
  gcongr

end RoofBook

variable {V T P B : Type} {j : T} {sel : Nonroot j → Fin 3}
variable [DecidableEq (Ordinary P sel)] (n : ℕ) (H W : Header V T P)
    (base : B → Space) (depth : ℚ) (fixed : Join j P → Triangle V T P)
    (rows : List (GridSweep.Check (Ordinary P sel) (Join j P)))
    {m : ℕ} (q : Recipe V T P (Ordinary P sel) m)

def stored : Roof V P B sel × ℕ :=
  let p := 20*(n+1)
  let o := H.switches q p
  let z : Fin (rows.length+1) := ⟨0,Nat.succ_pos _⟩
  let t := RoofBook.prepare W q p o fixed rows z
  let make := fun k : RoofBook.Key (Ordinary P sel) => t.point W q p o z depth k.1 k.2.1 k.2.2
  let data := ProbeRows.index make (RoofBook.keys q.steps)
  let top : V ⊕ Fin 3 × Disk T P (Ordinary P sel) → Space := fun
    | .inl i => W.location q p (.inl i)
    | .inr (i,d) => match Patch.read d with
      | .inl a => W.location q p (.inr (i,a))
      | .inr (l,c) => (RoofBook.retrieve data.1 (c,l,i)).1
  (⟨o,Sum.elim top base⟩,t.cost+data.2+(20*q.steps.length+1))

theorem stored_ok (nd : q.steps.Nodup) (full : ∀ i, i ∈ q.steps) :
    let b := stored n H W base depth fixed rows q
    b.1 = paint n H W base depth fixed rows q rows.length ∧
    b.2 ≤ RoofBook.total (q.tiles.length+q.corners.length) q.steps.length rows.length := by
  let p := 20*(n+1)
  let o := H.switches q p
  let z : Fin (rows.length+1) := ⟨0,Nat.succ_pos _⟩
  let t := RoofBook.prepare W q p o fixed rows z
  let make := fun k : RoofBook.Key (Ordinary P sel) => t.point W q p o z depth k.1 k.2.1 k.2.2
  have hit := RoofBook.retrieve_ok full make
  have a := RoofBook.cost_bound W q p o fixed rows z
  have c := ProbeRows.index_cost make (RoofBook.keys q.steps) (RoofBook.reads q.steps.length)
    (fun _ => RoofBook.read_bound W q p o fixed rows z depth _ _ _)
  rw [RoofBook.keys_length] at c
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add a c) _⟩
  dsimp only [stored,paint]
  congr 1
  ext x : 1
  rcases x with (v|⟨i,d⟩)|b
  · rfl
  · simp only [Header.core,Header.upper,Sum.elim_inl]
    cases Patch.read d with
    | inl a => rfl
    | inr v =>
      rcases v with ⟨l,f⟩
      exact (hit (f,l,i)).1.trans (RoofBook.point_ok W q p o fixed rows z nd full depth f l i)
  rfl

end VertexDecision.Scan
