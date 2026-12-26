import VertexDecision.UniversalDecorPorts

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

open Tilt

structure Base (flip : Weld D → Bool) where
  rim : F → List V2
  rich : ∀ i, Lock.Plate.Perimeter (rim i)
  point : Port D → V2
  mem : ∀ k, point k ∈ Lock.Plate.corners (rim (owner flip k))
  once : ∀ i j, owner flip i = owner flip j → point i = point j → i = j

variable {flip : Weld D → Bool} {L : ℚ}

def outline (B : Base flip) (L : ℚ) (d : ℕ) : Face D d → List V2 :=
  Sum.elim B.rim (fun p => Stock.rim L d (.inr p.2))

theorem perimeter (B : Base flip) (big : 40000 ≤ L) (i : Face D d) :
    Lock.Plate.Perimeter (outline B L d i) := by
  cases i with
  | inl v => exact B.rich v
  | inr k => exact Stock.rich big d (.inr k.2)

theorem corner (a : Sound D) (B : Base flip) (L : ℚ) (i : End D d) :
    joint L B.point i ∈ Lock.Plate.corners (outline B L d ((graph d flip).endAt i)) := by
  rcases kinds a L flip B.point i with ⟨k,rfl⟩|⟨w,e,j,_,u,v,z⟩
  · rw [port_joint,ports]
    exact B.mem k
  rw [v,z]
  have h := Stock.existsAt L d e
  rw [u] at h
  exact h

theorem once (a : Sound D) (B : Base flip) (big : 40000 ≤ L) (i j : End D d)
    (e : (graph d flip).endAt i = (graph d flip).endAt j)
    (q : joint L B.point i = joint L B.point j) : i = j := by
  rcases kinds a L flip B.point i with ⟨k,rfl⟩|⟨w,x,l,rfl,h,p,r⟩ <;>
    rcases kinds a L flip B.point j with ⟨t,rfl⟩|⟨z,y,b,rfl,g,o,s⟩
  · rw [ports,ports] at e
    rw [port_joint,port_joint] at q
    exact congrArg _ (B.once k t (Sum.inl.inj e) q)
  · rw [ports,o] at e
    contradiction
  · rw [p,ports] at e
    contradiction
  rw [p,o] at e
  rw [r,s] at q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
  exact congrArg _ (Stock.once (by linarith only [big] : 0 < L) x y
    (h.trans g.symm) (Stock.from_real q))

def kit [Fintype F] (root : F) (a : Sound D) (t : D.graph.Tree) (B : Base flip)
    (big : 40000 ≤ L) (d : ℕ) (scale : Face D d → ℝ) :
    Kit (Face D d) (Edge D d) where
  graph := graph d flip
  tree := tree root a t d flip
  list := outline B L d
  ring := perimeter B big
  joint := joint L B.point
  mem := corner a B L
  once := once a B big
  scale := scale

theorem branches_short (B : Base flip) (L : ℚ) (p : Branch D d) :
    5 ≤ (outline B L d (.inr p)).length ∧ (outline B L d (.inr p)).length ≤ 10 := by
  change 5 ≤ (Stock.rim L d (.inr p.2)).length ∧ (Stock.rim L d (.inr p.2)).length ≤ 10
  rw [Stock.rim,List.length_reverse,List.length_map]
  exact Stock.vertex_bound L (.inr p.2)

theorem sides (B : Base flip) (L : ℚ) (small : ∀ i, (B.rim i).length ≤ 10)
    (i : Face D d) : (outline B L d i).length ≤ 10 := by
  cases i with
  | inl p => exact small p
  | inr q => exact (branches_short B L q).2

end VertexDecision.Universal.Decor
