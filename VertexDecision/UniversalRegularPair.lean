import VertexDecision.UniversalRegularRail

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

def cell (h : 0 < u) (v : Distance.Block Q) : Sheet u h Q := .inl (Block.face u h v)
def edge (e : Rail u h Q) : Sheet u h Q := .inl (Rail.face e)

theorem apart (v : Distance.Block Q) (e : Rail u h Q) : Block.face u h v ≠ Rail.face e := by
  intro w
  exact Bool.false_ne_true ((passive h v).symm.trans ((congrArg Decor.connector w).trans (active e)))

def paired (i j : Sheet u h Q) (x : XY) :=
  Wire.contact i j x ∈ (route u h Q).board.pins ∨ Wire.contact j i x ∈ (route u h Q).board.pins

theorem found {p : Pin (Frame u h Q)} {k : Sheet u h Q} (hp : p ∈ (Wire.frame u h Q).pins)
    (q : (Wire.contact (cell h v) k x = p.map Sum.inl ∨
      Wire.contact k (cell h v) x = p.map Sum.inl)) :
    ∃ e : Rail u h Q, ∃ far, Block.cell v = socket e far ∧ k = edge e ∧ x = Rail.tip e far := by
  obtain ⟨w,e,b,l,rfl⟩ := classify hp
  refine ⟨e,b,?_⟩
  cases b <;> rcases q with q|q <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Pin.map,Wire.contact,Pin.mk.injEq,cell,
      Sum.inl.injEq] at q
  · exact ⟨(congrArg Block.cell (unique h q.1)).trans l,q.2.1,q.2.2.1⟩
  · exact (apart _ _ q.2.1).elim
  · exact (apart _ _ q.1).elim
  exact ⟨(congrArg Block.cell (unique h q.2.1)).trans l,q.1,q.2.2.1⟩

theorem pair {k : Sheet u h Q} (g : paired (cell h v) k x) :
    ∃ e : Rail u h Q, ∃ far, Block.cell v = socket e far ∧ k = edge e ∧ x = Rail.tip e far := by
  rcases g with g|g
  · rcases List.mem_append.mp g with b|l
    · rcases List.mem_append.mp b with f|r
      · obtain ⟨p,hp,q⟩ := List.mem_map.mp f
        exact found hp (.inl q.symm)
      obtain ⟨p,_,q⟩ := List.mem_map.mp r
      cases congrArg Pin.src q
    obtain ⟨j,_,q⟩ := List.mem_map.mp l
    have q' := congrArg Pin.src q
    exact (apart v (.inr (.inr j) : Rail u h Q) (Sum.inl.inj q'.symm)).elim
  rcases List.mem_append.mp g with b|l
  · rcases List.mem_append.mp b with f|r
    · obtain ⟨p,hp,q⟩ := List.mem_map.mp f
      exact found hp (.inr q.symm)
    obtain ⟨p,_,q⟩ := List.mem_map.mp r
    cases congrArg Pin.dst q
  obtain ⟨j,_,q⟩ := List.mem_map.mp l
  cases congrArg Pin.dst q

end VertexDecision.Universal.Regular
