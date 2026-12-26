module

public import ConvexUnfolding.Nets.FixedSupport.IntraTables

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A leaner evaluation of the same-cell row checks

`rowN` is `rowCheck` written with `Nat.add`/`Nat.mul` directly, with the row coefficient of a
height part that vanishes at all four points read off as zero (`compZ`), and `recRowsN` is
`recRows` written with the list recursor; `rowN_eq` and `recRowsN_eq` prove them equal to the
originals. `intraOKT` is `intraOK` on the fixed tables with every lookup in the literal trees of
`IntraTables`; `intraOKT_eq` proves it equal.
-/

@[expose] public section

namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData

/-- `s = ⟨0,0⟩`, by two `Nat.beq`. -/
def SP.isZero (s : SP) : Bool := Nat.beq s.p 0 && Nat.beq s.n 0

theorem SP.eq_zero_of_isZero (s : SP) (h : s.isZero = true) : s = ⟨0,0⟩ := by
  cases s with
  | mk p n =>
    simp only [SP.isZero, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

/-- `comp`, written with `Nat.add` and `Nat.mul`. -/
def compN (det wx wy p q jv ja : SP) : SP :=
  ⟨Nat.add (Nat.add (Nat.add (Nat.mul wx.p p.p) (Nat.mul wx.n p.n))
      (Nat.add (Nat.mul wy.p q.p) (Nat.mul wy.n q.n)))
      (Nat.add (Nat.mul det.p (Nat.add jv.n ja.p)) (Nat.mul det.n (Nat.add jv.p ja.n))),
   Nat.add (Nat.add (Nat.add (Nat.mul wx.p p.n) (Nat.mul wx.n p.p))
      (Nat.add (Nat.mul wy.p q.n) (Nat.mul wy.n q.p)))
      (Nat.add (Nat.mul det.p (Nat.add jv.p ja.n)) (Nat.mul det.n (Nat.add jv.n ja.p)))⟩

theorem compN_eq : compN = comp := by
  funext det wx wy p q jv ja
  simp only [compN, comp, SP.mul, SP.add, SP.sub, Nat.add_eq, Nat.mul_eq]

/-- `comp`, with a height part that vanishes at all four points read off as zero. -/
def compZ (det wx wy p q jv ja : SP) : SP :=
  if jv.isZero && (p.isZero && q.isZero && ja.isZero) then ⟨0,0⟩ else compN det wx wy p q jv ja

theorem compZ_eq : compZ = comp := by
  funext det wx wy p q jv ja
  unfold compZ
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [SP.eq_zero_of_isZero _ h.1, SP.eq_zero_of_isZero _ h.2.1.1,
      SP.eq_zero_of_isZero _ h.2.1.2, SP.eq_zero_of_isZero _ h.2.2]
    simp [comp, SP.mul, SP.add, SP.sub]
  · rw [compN_eq]

def compsOfZ (fp : FPre) (v : VRec) : Comps :=
  let wx : SP := ⟨Nat.add v.x.p fp.a.x.n, Nat.add v.x.n fp.a.x.p⟩
  let wy : SP := ⟨Nat.add v.y.p fp.a.y.n, Nat.add v.y.n fp.a.y.p⟩
  ⟨compZ fp.det wx wy fp.ph0 fp.qh0 v.h0 fp.a.h0,compZ fp.det wx wy fp.pg fp.qg v.g fp.a.g,
   compZ fp.det wx wy fp.pb0 fp.qb0 v.b0 fp.a.b0,compZ fp.det wx wy fp.pb1 fp.qb1 v.b1 fp.a.b1,
   compZ fp.det wx wy fp.pb2 fp.qb2 v.b2 fp.a.b2⟩

theorem compsOfZ_eq : compsOfZ = compsOf := by
  funext fp v
  simp only [compsOfZ, compsOf, compZ_eq, SP.sub, Nat.add_eq]

def spAddN (a b : SP) : SP := ⟨Nat.add a.p b.p, Nat.add a.n b.n⟩

def mOfN (k : Comps) : SP :=
  spAddN (spAddN (spAddN (spAddN k.ch0 k.cg.min0) k.cb0.min0) k.cb1.min0) k.cb2.min0

def okPosN (M R : Nat) (c : SP) : Bool :=
  Nat.blt c.n c.p && Nat.ble (Nat.add R (Nat.mul M c.n)) (Nat.mul M c.p)
def okNegN (M R : Nat) (c : SP) : Bool :=
  Nat.blt c.p c.n && Nat.ble (Nat.add (Nat.mul 2 R) (Nat.mul M c.p)) (Nat.mul M c.n)
def okFN (M R : Nat) (c : SP) (fn fd : Nat) : Bool :=
  Nat.blt c.n c.p && Nat.ble (Nat.add (Nat.mul R fd) (Nat.mul (Nat.mul M fn) c.n))
    (Nat.mul (Nat.mul M fn) c.p)

def caseCheckN (G : CGlob) (k : Comps) (R : Nat) : Bool :=
  Nat.ble (mOfN k).n (mOfN k).p &&
    (okPosN G.M R (mOfN k) || okPosN G.M R k.cg ||
     okNegN G.M R k.cb0 || okNegN G.M R k.cb1 || okNegN G.M R k.cb2 ||
     okFN G.M R k.cb0 G.f0n G.f0d || okFN G.M R k.cb1 G.f1n G.f1d || okFN G.M R k.cb2 G.f2n G.f2d)

theorem caseCheckN_eq : caseCheckN = caseCheck := by
  funext G k R
  rfl

def sensN (fp : FPre) (v : VRec) : Nat :=
  if fp.act then sensOf fp v else Nat.mul fp.detAbs v.dm

theorem sensN_eq : sensN = sensOf := by
  funext fp v
  unfold sensN sensOf
  split <;> rfl

def rowN (G : CGlob) (fp : FPre) (v : VRec) : Bool :=
  caseCheckN G (compsOfZ fp v) (Nat.mul G.dh (sensN fp v))

theorem rowN_eq : rowN = rowCheck := by
  funext G fp v
  simp only [rowN, rowCheck, caseCheckN_eq, compsOfZ_eq, sensN_eq, Nat.mul_eq]

/-- `recRows`, written with the list recursor. -/
noncomputable def recRowsN (G : CGlob) (fp : FPre) (t : Labels) (rs : List (Nat×VRec)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun r _ ih => ((Nat.beq r.1 t.1 || Nat.beq r.1 t.2.1 || Nat.beq r.1 t.2.2) ||
      rowN G fp r.2) && ih) rs

theorem recRowsN_eq : recRowsN = recRows := by
  funext G fp t rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [recRows, ← ih, ← rowN_eq]
    rfl

end ConvexUnfolding.SectionH.FixedSupport

namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.HistoryPlan

/-- The records of a list of table positions, read from `vtabT`. -/
def recsOfT (js : List Nat) : List (Nat×VRec) :=
  js.filterMap (fun j => (FastTable.get none vtabT j).map (fun v => (j,v)))

/-- `intraOK` on the fixed tables, with lookups in the literal trees. -/
noncomputable def intraOKT (G : CGlob) (i : Nat) : Bool :=
  match FastTable.get none labels14T i,FastTable.get none facetCellT i with
  | some t,some C =>
    match FastTable.get none cellLabelsT C with
    | some js =>
      match FastTable.get none vtabT t.1,FastTable.get none vtabT t.2.1,
        FastTable.get none vtabT t.2.2 with
      | some a,some b,some c => recRowsN G (mkPre a b c) t (recsOfT js)
      | _,_,_ => false
    | none => false
  | _,_ => false

theorem intraOKT_eq (G : CGlob) : intraOKT G = intraOK G vtab labels14 facetCell cellLabels := by
  rw [← intraOKF_eq]
  funext i
  simp only [intraOKT, intraOKF, recsOfT, recsOfF, fl_vtab, fl_labels14, fl_facetCell,
    fl_cellLabels, recRowsN_eq]
  rfl

end ConvexUnfolding.SectionH.FixedSupport.Cert
