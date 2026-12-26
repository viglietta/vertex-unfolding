import VertexDecision.UniversalLatticeBarTime
import VertexMachine.BoardTaps
import VertexMachine.Source

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun

namespace VertexDecision.Universal.Lattice.Time
open Trace Trace.Build
open VertexMachine.Board (Small)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u a b : A → ℤ}
  {i j : A → ℕ} {x y : A → XY}

set_option synthInstance.maxSize 16384
open VertexDecision.Array (Equation)
open VertexMachine.Board (tapCode devSmall byPairs)

theorem stationT {f : A → Fin 6} {z : A → Fin 8} {d : A → Device} (hu : ∀ x, 0 < u x)
    (h : Zval w u) (g : Small w f) (r : BNat w i) (s : BNat w j) (k : Small w z)
    (e : Small w d) :
    Fast w fun x => encode (station (u x) (hu x) (slotAt (f x) (i x) (j x)) (z x) (d x)) := by
  apply e (fun t x => encode (station (u x) (hu x) (slotAt (f x) (i x) (j x)) (z x) t))
  intro t
  cases t with
  | hinge => exact memberBlockT h (tipT h g r s)
  | bar long =>
    have p := (focusT h g r s k).sub ((Point.const (0,50)).scale (factorT h))
    exact barBlockT hu h p long
  | check t =>
    exact encodeT (b:=fun x => panel (u x) (slotAt (f x) (i x) (j x)) (z x) t)
      (panelT h g r s k (Small.const t)) (Fast.const [])
      (Fast.const (pairWords [] (pairWords (encodeList [label false]) (encodeList [label true]))))

section
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

def entry (u : ℤ) (hu : 0 < u) (p : Tap Q) :=
  pairWords (tapCode p) (encode (station u hu p.port.slot p.port.num p.dev))

def table (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  ((taps Q).data.filter Tap.left).map (entry u hu)

theorem covers (u : ℤ) (hu : 0 < u) (p : Address Q) :
    pairWords (tapCode p.val) (encode (blockAt u hu p)) ∈ table u hu Q :=
  List.mem_map.mpr ⟨p.val,List.mem_filter.mpr ⟨(taps Q).all p.val,p.property⟩,rfl⟩

end

variable {m n : A → ℕ} {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}
  {p : ∀ x, Tap (Q x)}

theorem entryT (hu : ∀ x, 0 < u x) (h : Zval w u) (q : Fast w (fun x => tapCode (p x))) :
    Fast w fun x => entry (u x) (hu x) (p x) := by
  have a := left q
  have g : Small w fun x => (p x).addr.1 := byPairs (left a)
  have r : Len w fun x => (p x).addr.2.1.val := left (right a)
  have s : Len w fun x => (p x).addr.2.2.1.val := left (right (right a))
  have k : Small w fun x => (p x).addr.2.2.2.1 := byPairs (left (right (right (right a))))
  have e := stationT hu h g (Param.castQ r) (Param.castQ s) k (devSmall q)
  apply (q.pair e).change
  intro x
  change pairWords (tapCode (p x)) (encode (station (u x) (hu x) (readPort (p x).addr).slot
    (readPort (p x).addr).num (p x).dev)) = _
  rw [readPort_addr]
  rfl

theorem listT (hu : ∀ x, 0 < u x) (h : Zval w u)
    (z : VertexMachine.Board.Given w (fun x => taps (Q x)) (fun _ => tapCode)) :
    Fast w fun x => encodeList (table (u x) (hu x) (Q x)) := by
  have r := Rows.filter z (d:=fun _ i => i.left)
    (fun _ _ _ hp => (VertexMachine.Board.leftSmall hp).post (fun b => [b]))
  exact Rows.transform r (d:=fun x i => entry (u x) (hu x) i)
    (fun t i e hp => entryT (fun x => hu (t x)) (h.via t e) hp)

theorem tableT (hu : ∀ x, 0 < u x) (h : Zval w u) (z : EquationTime w Q) :
    Fast w fun x => encodeList (table (u x) (hu x) (Q x)) :=
  listT hu h (VertexMachine.Board.tapList z)

end
end VertexDecision.Universal.Lattice.Time
