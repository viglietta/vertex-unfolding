import VertexDecision.SearchTime
import VertexDecision.Offsets

namespace VertexDecision.Scan
open Relation Cap

variable {V C K : Type} [DecidableEq V] (r : V) (edges : State V C)

theorem partial_search (n : ℕ) :
    let l := search r edges n
    (r :: l.map Arc.dst).Nodup ∧
    (∀ v, seen r l v → ReflTransGen (linked edges) r v) ∧
    (edges.find? (usable r l) = none ∨ l.length = n) := by
  induction n with
  | zero =>
    refine ⟨by simp [search],?_,Or.inr rfl⟩
    intro v h
    have e := h.resolve_right (by simp [search])
    exact e ▸ ReflTransGen.refl
  | succ i ih =>
    let l := search r edges i
    have old : (r :: l.map Arc.dst).Nodup := ih.1
    have path : ∀ v, seen r l v → ReflTransGen (linked edges) r v := ih.2.1
    rw [search]
    dsimp only
    split
    · next eq => exact ⟨old,path,.inl eq⟩
    next a eq =>
      have tr := (usable_iff.mp (List.find?_some eq))
      have reach : ReflTransGen (linked edges) r a.src := path _ tr.1
      have into : linked edges a.src a.dst := ⟨a.tag,List.mem_of_find?_eq_some eq⟩
      have toV := reach.tail into
      have len := ih.2.2.resolve_left (by rw [eq];simp)
      obtain ⟨h,f⟩ := List.nodup_cons.mp old
      have nz : r ≠ a.dst := fun k => tr.2 (.inl k.symm)
      have nd : a.dst ∉ l.map Arc.dst := fun k => tr.2 (.inr k)
      refine ⟨List.nodup_cons.mpr ⟨by simp [nz,h,l],List.nodup_cons.mpr ⟨nd,f⟩⟩,?_,
        .inr (by rw [List.length_cons,len])⟩
      intro v s
      rcases s with e|e
      · exact path _ (.inl e)
      rcases List.mem_cons.mp e with e|e
      · exact e ▸ toV
      exact path _ (.inr e)

theorem component [Fintype V] (n : ℕ) (p : Fintype.card V ≤ n) (v : V) :
    visited r (search r edges n) v ↔ ReflTransGen (linked edges) r v := by
  obtain ⟨a,b,c⟩ := partial_search r edges n
  have t := Finset.card_le_univ (r :: (search r edges n).map Arc.dst).toFinset
  rw [List.toFinset_card_of_nodup a,List.length_cons,List.length_map] at t
  have q := c.resolve_right (by omega)
  rw [visited_iff]
  refine ⟨b v,fun h => ?_⟩
  induction h with
  | refl => exact .inl rfl
  | tail _ a ih =>
    obtain ⟨u,g⟩ := a
    by_contra bad
    exact List.find?_eq_none.mp q _ g (usable_iff.mpr ⟨ih,bad⟩)

variable [DecidableEq K] (G : Links V K) (es : List K)

def without (k : K) : State V K :=
  es.flatMap fun i => if i=k then [] else
    [⟨G.left i,G.right i,i⟩,⟨G.right i,G.left i,i⟩]

omit [DecidableEq V] in
theorem without_size (k : K) : (without G es k).length ≤ 2*es.length := by
  induction es with
  | nil => simp [without]
  | cons i es ih =>
    simp only [without,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] at *
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

omit [DecidableEq V] in
theorem adjacent (all : ∀ k, k ∈ es) (k : K) : linked (without G es k) = (G.erase k).Adj := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨i,_,t⟩ := List.mem_flatMap.mp h
    split at t
    · simp at t
    next hi =>
      refine ⟨⟨i,hi⟩,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,Arc.mk.injEq] at t
      rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  rintro ⟨⟨i,ne⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> exact ⟨i,List.mem_flatMap.mpr ⟨i,all i,by
    simp [ne,Links.erase]⟩⟩

def onLeft (k : K) (v : V) :=
  visited (G.left k) (search (G.left k) (without G es k) (es.length+1)) v

theorem onLeft_iff [Fintype V] (all : ∀ i, i ∈ es)
    (deep : Fintype.card V ≤ es.length+1) (k : K) (v : V) : onLeft G es k v ↔ G.side k v := by
  rw [onLeft,component _ _ _ deep,adjacent _ _ all]
  rfl

theorem time (k : K) :
    (run (G.left k) (without G es k) (es.length+1)).2 ≤ 2*es.length*(2*(es.length+1)*(es.length+1)) :=
  (run_spec _ _ _).2.trans (Nat.mul_le_mul_right _ (without_size G es k))

end VertexDecision.Scan
