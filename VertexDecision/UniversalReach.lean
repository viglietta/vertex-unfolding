import VertexDecision.UniversalCircuit
import VertexDecision.Spine

noncomputable section
namespace VertexDecision.Universal
open Flare Relation
open VertexDecision.Array (Equation)
open VertexDecision.Array.Spine (Body Hinge graph)

variable {F : Type} {D : Board F} {a b : F} {d s : ℝ} {o u v : V2}
    {m n : ℕ} {Q : Fin m → Equation (Fin n)}

theorem Board.adj.reverse (h : ReflTransGen D.adj a b) : ReflTransGen D.adj b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨p,w,k⟩ := e
    exact (ReflTransGen.single ⟨p,w,k.symm⟩).trans ih

theorem Board.joined.path (e : D.joined a b) : ReflTransGen D.adj a b := by
  induction e with
  | refl => exact .refl
  | rel _ _ h =>
    obtain ⟨⟨p,t⟩,_⟩ := h
    exact .single ⟨_,t,.inl ⟨rfl,rfl⟩⟩
  | symm _ _ _ ih => exact Board.adj.reverse ih
  | trans _ _ _ _ _ h k => exact h.trans k

theorem Board.pinAt.adj (h : D.pinAt d a b u v) : D.adj a b := by
  obtain ⟨_,_,w,_,_⟩ := h
  exact ⟨_,w,.inl ⟨rfl,rfl⟩⟩

theorem elbow.path (h : elbow D d s a b o) : ReflTransGen D.adj a b := by
  obtain ⟨_,_,_,_,_,_,_,_,left,right,i,j,k,_,_⟩ := h
  exact ((((Board.adj.reverse left.path).tail i.adj).tail j.adj).tail k.adj).trans right.path

theorem Guide.path (h : Guide D d s a b u v) : ReflTransGen D.adj a b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := h
  exact e.path

theorem Board.pin_bound [Fintype F] (conn : ∀ i, ReflTransGen D.adj a i) :
    Fintype.card F ≤ D.pins.length+1 := by
  let G : Cap.Links F (Fin D.pins.length) :=
    ⟨fun k => (D.pins.get k).src,fun k => (D.pins.get k).dst⟩
  have edge {i j : F} (e : D.adj i j) : G.Adj i j := by
    obtain ⟨p,t,r⟩ := e
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp t
    exact ⟨k,r⟩
  have reach (i : F) : ReflTransGen G.Adj a i := by
    induction conn i with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (edge e)
  simpa only [Fintype.card_fin] using G.bound (fun i j => (G.reverse (reach i)).trans (reach j))

namespace Circuit

variable (C : Circuit D d s Q)

def body : Body (n+3*m) → F
  | .inl (i,j) => C.A i.val j.val
  | .inr (i,j) => C.B i.val j.val

theorem hinge (e : Hinge (n+3*m)) :
    Guide D d s (C.body ((graph _).left e)) (C.body ((graph _).right e))
      (VertexDecision.Array.Spine.axis e).1 (VertexDecision.Array.Spine.axis e).2 := by
  rcases e with ((j|⟨i,j⟩)|⟨i,j⟩)
  · exact C.rise _ j.isLt
  · exact C.along _ i.isLt _ (Nat.le_of_lt_succ j.isLt)
  exact C.aux _ i.isLt _ j.isLt

theorem path (a b : Body (n+3*m)) : ReflTransGen D.adj (C.body a) (C.body b) := by
  induction (VertexDecision.Array.Spine.tree (n+3*m)).1 a b with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
    · exact ih.trans (C.hinge e).path
    exact ih.trans (Board.adj.reverse (C.hinge e).path)

theorem reach (i : Body (n+3*m)) : ReflTransGen D.adj (C.A 0 0) (C.body i) :=
  C.path (.inl (0,0)) i

theorem reachA {i j : ℕ} (hi : i ≤ n+3*m) (hj : j ≤ n+3*m) :
    ReflTransGen D.adj (C.A 0 0) (C.A i j) :=
  C.reach (.inl (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩))

theorem reachB {i j : ℕ} (hi : i < n+3*m) (hj : j < n+3*m) :
    ReflTransGen D.adj (C.A 0 0) (C.B i j) :=
  C.reach (.inr (⟨i,hi⟩,⟨j,hj⟩))

theorem conn (attached : ∀ i : F, ∃ b, ReflTransGen D.adj (C.body b) i) :
    ∀ i, ReflTransGen D.adj (C.A 0 0) i := by
  intro i
  obtain ⟨b,h⟩ := attached i
  exact (C.reach b).trans h

theorem covered [Fintype F] {k : ℕ} (bucket : Body (n+3*m) → List F)
    (size : ∀ b, (bucket b).length ≤ k)
    (attached : ∀ b, ∀ i ∈ bucket b, ReflTransGen D.adj (C.body b) i)
    (cover : ∀ i : F, ∃ b, i ∈ bucket b) :
    (∀ i, ReflTransGen D.adj (C.A 0 0) i) ∧
    Fintype.card F ≤ (2*(n+3*m)*(n+3*m+1)+1)*k ∧ Fintype.card F ≤ D.pins.length+1 := by
  have reach : ∀ i, ReflTransGen D.adj (C.A 0 0) i := by
    apply C.conn
    intro i
    obtain ⟨b,h⟩ := cover i
    exact ⟨b,attached b i h⟩
  refine ⟨reach,?_,Board.pin_bound reach⟩
  let f : Body (n+3*m) × Fin k → F := fun t =>
    if h : t.2.val < (bucket t.1).length then (bucket t.1).get ⟨t.2.val,h⟩ else C.A 0 0
  have onto : Function.Surjective f := by
    intro i
    obtain ⟨b,e⟩ := cover i
    obtain ⟨q,rfl⟩ := List.mem_iff_get.mp e
    exact ⟨(b,⟨q.val,q.isLt.trans_le (size b)⟩),by simp [f,q.isLt]⟩
  simpa only [Fintype.card_prod,Fintype.card_fin,(VertexDecision.Array.Spine.counts _).1]
    using Fintype.card_le_of_surjective f onto

end Circuit
end VertexDecision.Universal
