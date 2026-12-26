import VertexDecision.UniversalLatticeTime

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

variable {f : A → Fin 6} {z : A → Fin 8} {t : A → Build.Test}

theorem sideT (g : Small w f) (k : Small w z) (i j : A → ℕ) :
    Point w fun x => side (slotAt (f x) (i x) (j x)) (z x) := by
  have e := (g.prod k).map fun a => side (slotAt a.1 0 0) a.2
  apply (Point.table e).change
  intro x
  generalize f x = b
  fin_cases b <;> rfl

theorem lineT (g : Small w f) (k : Small w z) (d : Small w t) (i j : A → ℕ) :
    Point w fun x => line (slotAt (f x) (i x) (j x)) (z x) (t x) := by
  have e := (g.prod (k.prod d)).map fun a => line (slotAt a.1 0 0) a.2.1 a.2.2
  apply (Point.table e).change
  intro x
  generalize f x = b
  fin_cases b <;> rfl

theorem riseT (d : Small w t) (u : A → ℤ) :
    Zval w fun x => rise (u x) (t x) :=
  (d.post fun r => ratWord (rise 0 r : ℚ)).change fun x => by dsimp only; cases t x <;> rfl

def points (ps : List XY) := encodeList (ps.map pointCode)

theorem four {c d : A → XY} (p : Point w x) (q : Point w y) (r : Point w c) (s : Point w d) :
    Fast w fun a => points [x a,y a,c a,d a] :=
  p.emit.pair (q.emit.pair (r.emit.pair (s.emit.pair (Fast.const []))))

theorem pairT {p q a b : A → XY} (h : Zval w u) (r : Point w p) (s : Point w q)
    (m : Point w a) (n : Point w b) (side : Bool) :
    Fast w fun x => points ((pairBlock (u x) (p x) (q x) (a x) (b x)).data.corners side) := by
  have v := m.scale (fortiethsT h 4)
  have c := n.scale (times (factorT h) (fixed 2))
  have d := n.scale (fortiethsT h 115)
  cases side
  · exact four (r.sub v) (r.add v) (r.sub c) (r.sub d)
  exact four (s.sub v) (s.add v) (s.add c) (r.add d)

theorem panelT (h : Zval w u) (g : Small w f) (r : BNat w i) (s : BNat w j)
    (k : Small w z) (d : Small w t) (side : Bool) :
    Fast w fun x => points ((panel (u x) (slotAt (f x) (i x) (j x)) (z x) (t x)).data.corners side) := by
  have p := focusT h g r s k
  have c := sideT g k i j
  have q := p.sub (c.scale (riseT d u))
  exact pairT h p q (lineT g k d i j) c side

def index : Build.Test → Fin 6
  | .zero => 0
  | .slant => 1
  | .low => 2
  | .high => 3
  | .lower => 4
  | .upper => 5

def inverse : Fin 6 → Build.Test
  | 0 => .zero
  | 1 => .slant
  | 2 => .low
  | 3 => .high
  | 4 => .lower
  | _ => .upper

theorem testT (h : Len w fun x => (index (t x)).val) : Small w t :=
  ((Small.fin (f:=fun x => index (t x)) h).map inverse).change fun x => by cases t x <;> rfl

structure Query where
  denominator : ℤ
  kind : Fin 6
  row : ℕ
  column : ℕ
  port : Fin 8
  test : Build.Test

namespace Query

def input (q : Query) :=
  pairWords (Binary.integer q.denominator) (pairWords (rep q.kind.val)
    (pairWords (Binary.number q.row) (pairWords (Binary.number q.column)
      (pairWords (rep q.port.val) (rep (index q.test).val)))))

def block (q : Query) := panel q.denominator (slotAt q.kind q.row q.column) q.port q.test

def output (q : Query) := pairWords (points (q.block.data.corners false))
  (points (q.block.data.corners true))

theorem outputT : Fast input output := by
  have e := Fast.self input
  have h : Zval input denominator := readZ (VertexMachine.whole (left e))
  have g := Small.fin (f:=kind) (left (right e))
  have r := readBNat (n:=row) (left (right (right e)))
  have s := readBNat (n:=column) (left (right (right (right e))))
  have b := right (right (right (right e)))
  have k := Small.fin (f:=port) (left b)
  have d := testT (t:=test) (right b)
  exact (panelT h g r s k d false).pair (panelT h g r s k d true)

theorem machine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ q : Query, x = q.input → tape.output = q.output := singleTape outputT

end Query

end
end VertexDecision.Universal.Lattice.Time
