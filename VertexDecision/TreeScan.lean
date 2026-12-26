import VertexDecision.Cap

namespace VertexDecision.Scan
open Relation

structure Arc (V C : Type) where
  src : V
  dst : V
  tag : C

variable {V C : Type} [DecidableEq V] (r : V) (z : C)
abbrev State (V C : Type) := List (Arc V C)

def seen (l : State V C) (v : V) : Prop := v = r ∨ v ∈ l.map Arc.dst

def visited (l : State V C) (v : V) : Bool :=
  decide (v = r) || l.any (fun e => decide (e.dst = v))

def usable (l : State V C) (e : Arc V C) :=
  visited r l e.src && !(visited r l e.dst)

def read (l : State V C) (v : V) : ℕ × V × C :=
  match l with
  | [] => (0,r,z)
  | e::t => if e.dst = v then (t.length+1,e.src,e.tag) else read t v

def search (edges : State V C) : ℕ → State V C
  | 0 => []
  | i+1 =>
    let l := search edges i
    match edges.find? (usable r l) with
    | none => l
    | some e => e::l

def Complete (l : State V C) := ∀ v, seen r l v

def Inv (edges l : State V C) :=
  (r :: l.map Arc.dst).Nodup ∧
    ∀ v, seen r l v → v ≠ r →
      let a := read r z l v
      Arc.mk a.2.1 v a.2.2 ∈ edges ∧ seen r l a.2.1 ∧ (read r z l a.2.1).1 < a.1

variable {r z} {l edges : State V C} {e : Arc V C} {i : ℕ}

theorem visited_iff (l : State V C) (v : V) : visited r l v ↔ seen r l v := by
  simp [visited,seen]

theorem usable_iff : usable r l e ↔ seen r l e.src ∧ ¬seen r l e.dst := by
  simp only [usable,Bool.and_eq_true,← visited_iff]
  cases visited r l e.dst <;> simp

theorem read_bound (l : State V C) (v : V) : (read r z l v).1 ≤ l.length := by
  induction l with
  | nil => simp [read]
  | cons e l ih =>
    rw [read,List.length_cons]
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

theorem Inv.step (p : Inv r z edges l) (k : e ∈ edges) (u : usable r l e) :
    Inv r z edges (e::l) := by
  obtain ⟨a,b⟩ := usable_iff.mp u
  have nz : r ≠ e.dst := fun eq => b (.inl eq.symm)
  have no : e.dst ∉ l.map Arc.dst := fun t => b (.inr t)
  have old (v : V) (h : seen r l v) : read r z (e::l) v = read r z l v := by
    rw [read,ite_eq_right (show e.dst ≠ v from fun t => b (t.symm ▸ h))]
  have keep (v : V) (h : seen r l v) : seen r (e::l) v := h.imp_right (List.mem_cons_of_mem _)
  constructor
  · obtain ⟨g,h⟩ := List.nodup_cons.mp p.1
    exact List.nodup_cons.mpr ⟨by simp [nz,g],List.nodup_cons.mpr ⟨no,h⟩⟩
  intro v hv ne
  dsimp only
  by_cases eq : e.dst = v
  · subst v
    rw [read,ite_eq_left rfl]
    dsimp only
    rw [old _ a]
    exact ⟨k,keep _ a,Nat.lt_succ_of_le (read_bound _ _)⟩
  have prev : seen r l v := Or.inr ((List.mem_cons.mp (hv.resolve_left ne)).resolve_left (Ne.symm eq))
  obtain ⟨j,t,d⟩ := p.2 v prev ne
  rw [old _ prev,old _ t]
  exact ⟨j,keep _ t,d⟩

def linked (edges : State V C) (x y : V) := ∃ c, Arc.mk x y c ∈ edges

theorem done (h : ∀ v, ReflTransGen (linked edges) r v)
    (f : edges.find? (usable r l) = none) : Complete r l := by
  intro v
  induction h v with
  | refl => exact .inl rfl
  | tail _ a ih =>
    obtain ⟨c,q⟩ := a
    by_contra bad
    exact List.find?_eq_none.mp f _ q (usable_iff.mpr ⟨ih,bad⟩)

theorem search_correct (r : V) (z : C) (edges : State V C)
    (h : ∀ v, ReflTransGen (linked edges) r v) (i : ℕ) :
    Inv r z edges (search r edges i) ∧
      (Complete r (search r edges i) ∨ (search r edges i).length = i) := by
  induction i with
  | zero =>
    refine ⟨⟨by simp [search],?_⟩,.inr rfl⟩
    intro v a b
    exact (b (a.resolve_right (by simp [search]))).elim
  | succ i ih =>
    rw [search]
    dsimp only
    split
    · next f => exact ⟨ih.1,.inl (done h f)⟩
    · next e f =>
      have a := List.find?_some f
      have m := List.mem_of_find?_eq_some f
      have len := ih.2.resolve_left (fun p => (usable_iff.mp a).2 (p _))
      exact ⟨ih.1.step m a,.inr (by rw [List.length_cons,len])⟩

end VertexDecision.Scan
