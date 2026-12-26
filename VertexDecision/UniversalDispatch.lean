import VertexDecision.UniversalPlan
import VertexDecision.UniversalReduction

noncomputable section
namespace VertexDecision.Universal.Plan
open Flare Trace Trace.Build Slide
open VertexDecision.Array (Equation schedule)

variable {F : Type} {D : Board F} {d s : ℝ}
    {n m : ℕ} {Q : Fin m → Equation (Fin n)}
    (P : Plan D d s Q) {i : ℕ}

def main (P : Plan D d s Q) : MapAt F := fun i j => P.owner (.main i j)
def aux (P : Plan D d s Q) : MapAt F := fun i j => P.owner (.aux i j)

theorem bound (hi : i < n) :
    Stops D d (P.main i 0) (P.main (i+1) 0) (s^4/2) (2*s^4) := by
  have used : (Slot.across i 0).used (n+3*m) := ⟨by omega,Nat.zero_le _⟩
  have l : Build.code Q (.across i 0) 4 = some (.check .low) := by simp [Build.code,hi]
  have r : Build.code Q (.across i 0) 5 = some (.check .high) := by simp [Build.code,hi]
  refine ⟨focus (.across i 0) 4,focus (.across i 0) 5,?_,?_⟩
  · simpa [request,frontLine,inward,Build.Test.rise,Slot.left,Slot.right,E,main] using
      P.serves _ used 4 _ l
  simpa [request,frontLine,inward,Build.Test.rise,Slot.left,Slot.right,E,main] using
    P.serves _ used 5 _ r

theorem one (hi : i < n)
    (a : VertexDecision.Array.Task.choose Q (.across i 0) = some (.unit i)) :
    Stops D d (P.main i 0) (P.main (i+1) 0) (s^4) (s^4) := by
  have used : (Slot.across i 0).used (n+3*m) := ⟨by omega,Nat.zero_le _⟩
  have l : Build.code Q (.across i 0) 6 = some (.check .lower) := by simp [Build.code,hi,a]
  have r : Build.code Q (.across i 0) 7 = some (.check .upper) := by simp [Build.code,hi,a]
  refine ⟨focus (.across i 0) 6,focus (.across i 0) 7,?_,?_⟩
  · simpa [request,frontLine,inward,Build.Test.rise,Slot.left,Slot.right,E,main] using
      P.serves _ used 6 _ l
  simpa [request,frontLine,inward,Build.Test.rise,Slot.left,Slot.right,E,main] using
    P.serves _ used 7 _ r

theorem tasks (t : VertexDecision.Array.Task) (h : t ∈ schedule Q) :
    job D d (s^4) P.main P.aux t := by
  have k := VertexDecision.Array.Task.get h
  have u := Trace.requested h
  have a := VertexDecision.Array.Task.allowed h
  cases t with
  | unit i => exact P.one (VertexDecision.Array.legal Q h).1 k
  | diagonal i j =>
    change VertexDecision.Array.Task.choose Q (.diagonal i j) = _ at k
    exact P.incline u rfl (by simp [VertexDecision.Array.Task.slot,Build.code,k,pair])
      (by simp [VertexDecision.Array.Task.slot,Build.code,k,pair])
  | sum i j =>
    change VertexDecision.Array.Task.choose Q (.upper i j) = _ at k
    exact P.incline u rfl (by simp [VertexDecision.Array.Task.slot,Build.code,k,pair])
      (by simp [VertexDecision.Array.Task.slot,Build.code,k,pair])
  | bar i j b =>
    change VertexDecision.Array.Task.choose Q (.diagonal i j) = _ at k
    have ne : ¬ (i < n ∧ i = j) := fun v => (Nat.not_lt.mpr a.1) v.1
    have g : Build.code Q (.diagonal i j) 0 = some (.bar b) := by simp [Build.code,k,ne]
    exact P.serves _ u 0 _ g

def circuit (P : Plan D d s Q) : Circuit D d s Q where
  A := P.main
  B := P.aux
  scale := P.scale
  pos := P.tiny.1
  sm := P.tiny.sm
  rise j b := P.guide (z:=.rise 0 j) ⟨Nat.zero_le _,b⟩ (pin_cols ..)
  along i a j b := P.guide (z:=.across i j) ⟨a,b⟩ (pin_rows ..)
  aux i a j b := P.guide (z:=.rise (i+1) j) ⟨a,b⟩ (pin_cols ..)
  column i a j b := P.column i j a b
  slope i a j b := P.incline (z:=.lower i j) ⟨a,b⟩ rfl rfl rfl
  stops _ hi := P.bound hi
  init i hi := P.incline (z:=.diagonal i i) ⟨by omega,by omega⟩ rfl
    (by simp [Build.code,hi,pair]) (by simp [Build.code,hi,pair])
  tasks := P.tasks

theorem source {V : Type} [Fintype V] [RealSystem.Enumeration V] {t : ETR.Formula V}
    (design : Plan D d s (Reduction.generate t).equations)
    {M : F → Motion} (w : D.rigid M) : ∃ x, t.eval x := design.circuit.source w

end VertexDecision.Universal.Plan
