import VertexDecision.OrbitClock
import VertexDecision.TrialCost

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates Cap.Patch.Select DiskSection.Alg

variable {U K R : Type} [DecidableEq U] [DecidableEq R] [Fintype R]
  (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es) (r : R ≃ Fin (Fintype.card R))

def tokenClock (z : Token R) :=
  let h := hubClock A es z
  let v := swapClock A (A.along z.1) es
  let y := A.along.symm v.1
  let f := if z.2=3 then (y,5) else forward A es z
  let b := if z.2=5 then (y,3) else backward A es z
  ((h.1,f,b),h.2+v.2+20)

theorem tokenClock_eq (z : Token R) :
    (tokenClock A es z).1 = (hub A es z,forward A es z,backward A es z) := by
  simp only [tokenClock,hubClock_eq,swapClock_eq]
  rcases z with ⟨x,i⟩
  rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def tokenBudget (r k : ℕ) := hubBudget r k+(1+2*k)+20

theorem tokenClock_le (z : Token R) :
    (tokenClock A es z).2 ≤ tokenBudget (Fintype.card R) es.length :=
  Nat.add_le_add_right (Nat.add_le_add (hubClock_le _ _ _) (swapClock_le _ _ _)) _

def recordedTile (z : Token R) : Bool :=
  let p := (tokenClock A es z).1
  decide (z ≠ p.1 ∧ p.2.1 ≠ p.1)

theorem recordedTile_eq (z : Token R) : recordedTile A es z = tile A es z := by
  simp only [recordedTile,tokenClock_eq,tile]

def recordedLift (z : Token R) : Fin 3 × Token R :=
  let p := (tokenClock A es z).1
  if z=p.1 then (2,p.2.1) else if p.2.1=p.1 then (1,p.2.2) else (0,z)

theorem recordedLift_eq (z : Token R) : recordedLift A es z = lift A es z := by
  simp only [recordedLift,tokenClock_eq,lift]

def recordedBase (s : Side A.Tile) :=
  let p := (tokenClock A es s.2.val).1
  start A (if s.1=0 then s.2.val else if s.1=1 then p.2.1 else p.1)

theorem recordedBase_eq (s : Side A.Tile) : recordedBase A es s = base A es s := by
  simp only [recordedBase,tokenClock_eq]
  rcases s with ⟨i,c⟩
  fin_cases i <;> rfl

def recordedOpposite (s : Side A.Tile) : Fin 3 × Token R :=
  let p := (tokenClock A es s.2.val).1
  let z := if s.1=0 then s.2.val else if s.1=1 then p.2.1 else p.2.2
  if recordedLift A es z = forget A s then recordedLift A es (Plates.seam z)
  else if s.1=1 then (2,z) else (1,z)

theorem recordedOpposite_eq (s : Side A.Tile) :
    recordedOpposite A es s = opposite A es s := by
  simp only [recordedOpposite,tokenClock_eq,recordedLift_eq]
  rcases s with ⟨i,c⟩
  fin_cases i <;> rfl

def recordedTiles : List A.Tile :=
  (pairs r 6).filterMap fun z =>
    if h : recordedTile A es z then
      some ⟨z,(tile_iff A es all z).mp ((recordedTile_eq A es z) ▸ h)⟩ else none

theorem recordedTiles_eq : recordedTiles A es all r = tiles A es all r := by
  simp only [recordedTiles,tiles,recordedTile_eq]

def recordedMate (s : Side A.Tile) : Side A.Tile :=
  let t := recordedOpposite A es s
  (t.1,⟨t.2,by
    change (A.plates.subdivision A.visible).Live (recordedOpposite A es s).2
    rw [recordedOpposite_eq,opposite_eq A es all]
    exact (A.plan.mate s).2.property⟩)

def recordedWall (w : Option A.WallIndex) : Side A.Tile :=
  let t := recordedLift A es (Plates.onBelt (label A w))
  (t.1,⟨t.2,by
    change (A.plates.subdivision A.visible).Live
      (recordedLift A es (Plates.onBelt (label A w))).2
    rw [recordedLift_eq]
    change (A.plates.subdivision A.visible).Live (wallKey A es w).2
    rw [wallKey_eq A es all]
    exact (A.plan.wall w).2.property⟩)

def recordedOutline : InputKey (Belt R) A.Tile A.WallIndex :=
  ⟨recordedBase A es,recordedMate A es all,recordedWall A es all,special A,walls A r⟩

theorem recordedOutline_eq : recordedOutline A es all r = outline A es all r := by
  have m : recordedMate A es all = mate A es all := by
    funext s
    exact forget_inj A (recordedOpposite_eq A es s)
  have w : recordedWall A es all = wall A es all := by
    funext i
    exact forget_inj A (recordedLift_eq A es _)
  rw [recordedOutline,m,w,funext (recordedBase_eq A es),outline]

def outlineClock :=
  let l := recordedTiles A es all r
  let w := recordedOutline A es all r
  let b := bottoms A es all r
  let t := charge (pairs r 6) (fun z => (tokenClock A es z).2+6)
  let c := charge w.walls (fun _ => 15)
  let s := charge l (fun _ => 3*30)
  let f := charge (order r) (fun _ => es.length+3)
  ((w,l,b),t+c+s+f+4)

theorem outlineClock_eq :
    (outlineClock A es all r).1 = (outline A es all r,tiles A es all r,bottoms A es all r) := by
  simp only [outlineClock,recordedTiles_eq,recordedOutline_eq]

def outlineBudget (r k : ℕ) :=
  6*r*(tokenBudget r k+6)+4*r*15+6*r*(3*30)+r*(k+3)+4

theorem outlineClock_bound :
    (outlineClock A es all r).2 ≤ outlineBudget (Fintype.card R) es.length := by
  simp only [outlineClock,recordedTiles_eq,recordedOutline]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_) _
  · exact (charge_le (pairs r 6) _ _ (fun z _ =>
      Nat.add_le_add_right (tokenClock_le A es z) 6)).trans_eq (by rw [pairs_size])
  · exact (charge_le (walls A r) (fun _ => 15) _ (fun _ _ => le_rfl)).trans_eq
      (by rw [walls_size])
  · exact (charge_le (tiles A es all r) (fun _ => 3*30) _ (fun _ _ => le_rfl)).trans
      (Nat.mul_le_mul_right _ (tiles_size _ _ _ _))
  exact (charge_le (order r) (fun _ => es.length+3) _ (fun _ _ => le_rfl)).trans_eq
    (by rw [order_size])

end VertexDecision.Scan
