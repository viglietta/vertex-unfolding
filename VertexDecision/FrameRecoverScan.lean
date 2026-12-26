import VertexDecision.FrameRecoverFlags

namespace VertexDecision.FrameRecover
open Flare Relation Scan

structure Index (X : Type) where
  entries : List X
  first : X
  all : ∀ x, x ∈ entries

variable {X F V : Type}

def Index.pick (l : Index X) (q : X → Prop) [DecidablePred q] : X :=
  (l.entries.find? (fun x => decide (q x))).getD l.first

theorem Index.picked (l : Index X) (q : X → Prop) [DecidablePred q]
    (e : ∃ x, q x) : q (l.pick q) := by
  unfold pick
  cases h : l.entries.find? (fun x => decide (q x)) with
  | none =>
    obtain ⟨x,hx⟩ := e
    exact (List.find?_eq_none.mp h _ (l.all x) (decide_eq_true hx)).elim
  | some x => have z := List.find?_some h; exact of_decide_eq_true z

def Index.product (l : Index F) (k : Index V) : Index (F × V) where
  entries := l.entries.product k.entries
  first := (l.first,k.first)
  all _ := List.mem_product.mpr ⟨l.all _,k.all _⟩

variable (fs : Index F) (vs : Index V) (u : F → V → Prop) (a : V → V → Prop)
    [∀ f i, Decidable (u f i)] [DecidableRel a] [DecidableEq F] [DecidableEq V]

instance (d : Dart F V) : Decidable (Good u a d) := by unfold Good; infer_instance
instance (d e : Dart F V) : Decidable (Switch d e) := by unfold Switch; infer_instance

def start : Dart F V := (fs.product (vs.product vs)).pick (Good u a)

def darts : List (Dart F V) :=
  (fs.product (vs.product vs)).entries.filter (fun d => decide (Good u a d))

omit [DecidableEq F] [DecidableEq V] in
theorem mem_darts (d : Dart F V) : d ∈ darts fs vs u a ↔ Good u a d := by
  simp [darts,Index.all]

def arcs : State (Mark F V) Unit :=
  let l := darts fs vs u a
  (l.product l).flatMap fun t =>
    if Switch t.1 t.2 then [⟨(t.1,true),(t.2,false),()⟩,⟨(t.1,false),(t.2,true),()⟩] else []

theorem arcs_eq : linked (arcs fs vs u a) = Step u a := by
  funext x y
  obtain ⟨d,b⟩ := x
  obtain ⟨e,c⟩ := y
  apply propext
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨⟨r,s⟩,m,k⟩ := List.mem_flatMap.mp h
    obtain ⟨q,w⟩ := List.mem_product.mp m
    split at k
    · next sw =>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Arc.mk.injEq,Prod.mk.injEq] at k
      rcases k with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩ <;>
        exact ⟨(mem_darts _ _ _ _ _).mp q,(mem_darts _ _ _ _ _).mp w,sw,rfl⟩
    contradiction
  rintro ⟨q,w,sw,k⟩
  refine ⟨(),List.mem_flatMap.mpr ⟨(d,e),List.mem_product.mpr
    ⟨(mem_darts _ _ _ _ _).mpr q,(mem_darts _ _ _ _ _).mpr w⟩,?_⟩⟩
  change c = !b at k
  change Switch d e at sw
  subst c
  cases b <;> simp [sw]

def budget := 2 * (darts fs vs u a).length

def signs :=
  let r := (start fs vs u a,true)
  let log := search r (arcs fs vs u a) (budget fs vs u a)
  fun f i j => visited r log ((f,i,j),true)

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
include h

omit [DecidableEq F] [DecidableEq V] in
theorem start_good : Good u a (start fs vs u a) := by
  obtain ⟨i,m⟩ := h.occupied fs.first
  obtain ⟨j,e,t,_⟩ := Direction.third h m i
  exact Index.picked _ _ ⟨(fs.first,i,j),e,m,t⟩

theorem finished :
    let r := (start fs vs u a,true)
    let edges := arcs fs vs u a
    let log := search r edges (budget fs vs u a)
    ∀ x, visited r log x ↔ ReflTransGen (Step u a) r x := by
  let r := (start fs vs u a,true)
  let edges := arcs fs vs u a
  let log := search r edges (budget fs vs u a)
  have q : linked edges = Step u a := arcs_eq fs vs u a
  obtain ⟨nd,path,len⟩ := partial_search r edges (budget fs vs u a)
  have sub : r :: log.map Arc.dst ⊆ (darts fs vs u a) ×ˢ [true,false] := by
    intro x m
    have hit : seen r log x := List.mem_cons.mp m
    have k : ReflTransGen (Step u a) r x := q ▸ path x hit
    refine List.mem_product.mpr ⟨(mem_darts _ _ _ _ _).mpr ?_,by cases x.2 <;> simp⟩
    cases k with
    | refl => exact start_good fs vs u a h
    | tail _ e => exact e.2.1
  have bound := List.Nodup.length_le_of_subset nd sub
  have done : edges.find? (usable r log) = none := by
    refine len.resolve_right ?_
    simp only [List.length_cons,List.length_map,List.length_product,List.length_nil] at bound
    unfold budget at *
    omega
  change ∀ x, visited r log x ↔ ReflTransGen (Step u a) r x
  intro x
  rw [visited_iff,← q]
  refine ⟨path x,fun z => ?_⟩
  induction z with
  | refl => exact .inl rfl
  | tail _ e ih =>
    obtain ⟨_,he⟩ := e
    by_contra bad
    exact List.find?_eq_none.mp done _ he (usable_iff.mpr ⟨ih,bad⟩)

theorem signs_correct :
    ∃ D : Direction u a, ∀ f i j, a i j → u f i → u f j →
      (signs fs vs u a f i j = true ↔ D.forward f i j) := by
  obtain ⟨D,d⟩ := orient h (start_good fs vs u a h)
  exact ⟨D,fun f i j ij fi fj => (finished fs vs u a h _).trans (d f i j ij fi fj)⟩

end VertexDecision.FrameRecover
