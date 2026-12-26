module

public import ConvexUnfolding.Nets.FixedSupport.IntraCell

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The cross-cell family by a uniform argument (no per-row checks)

For a facet `F = (a,b,c)` of coarse cell `C = (A,B,C)` whose relief-free corners
lie on the plane of `C`, and any vertex `z`:

* `plane_identity`: `dC·row(F⁰,z) + λa rC(a) + λb rC(b) + λc rC(c) - dF·rC(z) = 0`
  (pure polynomial identity; `rC` = coarse row at relief-free heights);
* `cross_abstract`: with heights `h⁰ + δ`, `|δ| ≤ eC` at the corners of `F`,
  `|δ_z| ≤ ez`, `Σ|λ_w(z)| ≤ Λ|dF|` and `dF dC > 0`, the coarse gap
  `rC(z) > |dC|(Λ eC + ez)` forces `row(F,z) > 0`;
* `bary_affine`: barycentric numerators reproduce any affine function, which
  turns the per-macro-point bounds `Σ|λ_w(m)| ≤ Λ|dF|` into the bound at every
  vertex certified to lie in a macro triangle (`vcertOK`);
* `delta_bound`: over the Theorem A box, `|δ_w| ≤ vE w/(2dh) + dm_w/(2M)`.

The three checkers are `facetXOK` (per facet: corners on the cell plane,
orientation, profile/size bounds against the cell constants, `λ`-sums at the 14
macro labels), `vcertOK` (per vertex: macro triangle containing it) and
`gapCell` (per coarse cell: the gap inequality against every table vertex not
in the closed cell). `cross_rowpos` combines them into `RowPos` for a
cross-cell pair. `intraOK` is the same-cell checker with cached records.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData

/-! ### Pure algebra -/

theorem plane_identity (xA yA hA xB yB hB xC yC hC xa ya ha xb yb hb xc yc hc xz yz hz : Rat) :
    let rC := fun (x y h : Rat) => rowValue ⟨⟨xA,yA,hA⟩,⟨xB,yB,hB⟩,⟨xC,yC,hC⟩⟩ x y h
    let dC := (xB-xA)*(yC-yA)-(yB-yA)*(xC-xA)
    let dF := (xb-xa)*(yc-ya)-(yb-ya)*(xc-xa)
    let lb := (xz-xa)*(yc-ya)-(yz-ya)*(xc-xa)
    let lc := (xb-xa)*(yz-ya)-(yb-ya)*(xz-xa)
    let la := dF-lb-lc
    dC*rowValue ⟨⟨xa,ya,ha⟩,⟨xb,yb,hb⟩,⟨xc,yc,hc⟩⟩ xz yz hz+la*rC xa ya ha+lb*rC xb yb hb+lc*rC xc yc hc-
      dF*rC xz yz hz=0 := by
  intro rC dC dF lb lc la
  simp only [rC,dC,dF,lb,lc,la,rowValue]
  grind

theorem row_delta (xa ya ha xb yb hb xc yc hc xz yz hz da db dc dz : Rat) :
    rowValue ⟨⟨xa,ya,ha+da⟩,⟨xb,yb,hb+db⟩,⟨xc,yc,hc+dc⟩⟩ xz yz (hz+dz)=
      rowValue ⟨⟨xa,ya,ha⟩,⟨xb,yb,hb⟩,⟨xc,yc,hc⟩⟩ xz yz hz+
      ((((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa))-((xz-xa)*(yc-ya)-(yz-ya)*(xc-xa))-
        ((xb-xa)*(yz-ya)-(yb-ya)*(xz-xa)))*da+
       ((xz-xa)*(yc-ya)-(yz-ya)*(xc-xa))*db+((xb-xa)*(yz-ya)-(yb-ya)*(xz-xa))*dc-
       ((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa))*dz) := by
  simp only [rowValue]
  grind

theorem mul_bound (l a d e : Rat) (h1 : -a≤l) (h2 : l≤a) (h3 : -e≤d) (h4 : d≤e) :
    -(a*e)≤l*d ∧ l*d≤a*e := by
  have p1 := Rat.mul_nonneg (show 0≤a-l by grind) (show 0≤e+d by grind)
  have p2 := Rat.mul_nonneg (show 0≤a+l by grind) (show 0≤e-d by grind)
  have p3 := Rat.mul_nonneg (show 0≤a+l by grind) (show 0≤e+d by grind)
  have p4 := Rat.mul_nonneg (show 0≤a-l by grind) (show 0≤e-d by grind)
  constructor <;> grind

/-- The uniform cross-cell bound (abstract form). -/
theorem cross_abstract (xA yA hA xB yB hB xC yC hC xa ya ha xb yb hb xc yc hc xz yz hz
    da db dc dz eC ez L αa αb αc absF absC : Rat)
    (ra : rowValue ⟨⟨xA,yA,hA⟩,⟨xB,yB,hB⟩,⟨xC,yC,hC⟩⟩ xa ya ha=0)
    (rb : rowValue ⟨⟨xA,yA,hA⟩,⟨xB,yB,hB⟩,⟨xC,yC,hC⟩⟩ xb yb hb=0)
    (rc : rowValue ⟨⟨xA,yA,hA⟩,⟨xB,yB,hB⟩,⟨xC,yC,hC⟩⟩ xc yc hc=0)
    (horient : 0<((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa))*((xB-xA)*(yC-yA)-(yB-yA)*(xC-xA)))
    (habsF : absF=(xb-xa)*(yc-ya)-(yb-ya)*(xc-xa) ∨ absF=-((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa)))
    (hF0 : 0≤absF)
    (habsC : absC=(xB-xA)*(yC-yA)-(yB-yA)*(xC-xA) ∨ absC=-((xB-xA)*(yC-yA)-(yB-yA)*(xC-xA)))
    (hC0 : 0≤absC)
    (hda : -eC≤da ∧ da≤eC) (hdb : -eC≤db ∧ db≤eC) (hdc : -eC≤dc ∧ dc≤eC) (hdz : -ez≤dz ∧ dz≤ez)
    (hαa : -αa≤((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa))-((xz-xa)*(yc-ya)-(yz-ya)*(xc-xa))-
        ((xb-xa)*(yz-ya)-(yb-ya)*(xz-xa)) ∧
      ((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa))-((xz-xa)*(yc-ya)-(yz-ya)*(xc-xa))-
        ((xb-xa)*(yz-ya)-(yb-ya)*(xz-xa))≤αa)
    (hαb : -αb≤(xz-xa)*(yc-ya)-(yz-ya)*(xc-xa) ∧ (xz-xa)*(yc-ya)-(yz-ya)*(xc-xa)≤αb)
    (hαc : -αc≤(xb-xa)*(yz-ya)-(yb-ya)*(xz-xa) ∧ (xb-xa)*(yz-ya)-(yb-ya)*(xz-xa)≤αc)
    (hsum : αa+αb+αc≤L*absF)
    (hgap : absC*(L*eC+ez)<rowValue ⟨⟨xA,yA,hA⟩,⟨xB,yB,hB⟩,⟨xC,yC,hC⟩⟩ xz yz hz) :
    0<rowValue ⟨⟨xa,ya,ha+da⟩,⟨xb,yb,hb+db⟩,⟨xc,yc,hc+dc⟩⟩ xz yz (hz+dz) := by
  have hid := plane_identity xA yA hA xB yB hB xC yC hC xa ya ha xb yb hb xc yc hc xz yz hz
  simp only [ra,rb,rc] at hid
  rw [row_delta]
  generalize rowValue ⟨⟨xA,yA,hA⟩,⟨xB,yB,hB⟩,⟨xC,yC,hC⟩⟩ xz yz hz = rz at hid hgap
  generalize rowValue ⟨⟨xa,ya,ha⟩,⟨xb,yb,hb⟩,⟨xc,yc,hc⟩⟩ xz yz hz = r0 at hid ⊢
  generalize (xb-xa)*(yc-ya)-(yb-ya)*(xc-xa) = dF at *
  generalize (xB-xA)*(yC-yA)-(yB-yA)*(xC-xA) = dC at *
  generalize (xz-xa)*(yc-ya)-(yz-ya)*(xc-xa) = lb at *
  generalize (xb-xa)*(yz-ya)-(yb-ya)*(xz-xa) = lc at *
  have e0 : 0≤eC := by grind
  have z0 : 0≤ez := by grind
  obtain ⟨ma1,ma2⟩ := mul_bound _ αa da eC hαa.1 hαa.2 hda.1 hda.2
  obtain ⟨mb1,mb2⟩ := mul_bound lb αb db eC hαb.1 hαb.2 hdb.1 hdb.2
  obtain ⟨mc1,mc2⟩ := mul_bound lc αc dc eC hαc.1 hαc.2 hdc.1 hdc.2
  obtain ⟨mz1,mz2⟩ := mul_bound dF absF dz ez (by rcases habsF with h|h <;> grind)
    (by rcases habsF with h|h <;> grind) hdz.1 hdz.2
  have hs := Rat.mul_le_mul_of_nonneg_right hsum e0
  generalize hS : (dF-lb-lc)*da+lb*db+lc*dc-dF*dz = S
  have hSb : -(absF*(L*eC+ez))≤S ∧ S≤absF*(L*eC+ez) := by
    constructor <;> grind
  generalize hK : L*eC+ez = K at hSb hgap
  by_cases hC : 0<dC
  · have hF : 0<dF := by
      by_cases h : 0<dF
      · exact h
      · have : dF*dC≤0 := by
          have := Rat.mul_le_mul_of_nonneg_right (show dF≤0 by grind) (Rat.le_of_lt hC)
          grind
        grind
    have eF : absF=dF := by rcases habsF with h|h <;> grind
    have eC' : absC=dC := by rcases habsC with h|h <;> grind
    have m1 := Rat.mul_le_mul_of_nonneg_left hSb.1 (Rat.le_of_lt hC)
    rw [eF] at m1
    have m2 := Rat.mul_pos hF (show 0<rz-dC*K by grind)
    have hr0 : dC*r0=dF*rz := by grind
    have key : 0<dC*(r0+S) := by
      have e : dC*(r0+S)=dC*r0+dC*S := by grind
      rw [e,hr0]
      have e2 : dF*(rz-dC*K)=dF*rz-dC*(dF*K) := by grind
      grind
    by_cases hp : 0<r0+S
    · exact hp
    · have := Rat.mul_le_mul_of_nonneg_left (show r0+S≤0 by grind) (Rat.le_of_lt hC)
      grind
  · have hC' : dC<0 := by
      by_cases h : dC=0
      · rw [h] at horient; grind
      · grind
    have hF : dF<0 := by
      by_cases h : dF<0
      · exact h
      · have : 0≤dF := by grind
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hC') this
        grind
    have eF : absF=-dF := by rcases habsF with h|h <;> grind
    have eC' : absC=-dC := by rcases habsC with h|h <;> grind
    have m1 := Rat.mul_le_mul_of_nonneg_left hSb.1 (show 0≤-dC by grind)
    rw [eF] at m1
    have m1' : dC*S≤dC*dF*K := by grind
    have m2 := Rat.mul_pos (show 0 < -dF by grind) (show 0<rz-absC*K by grind)
    rw [eC'] at m2
    have m2' : dF*(rz+dC*K)<0 := by grind
    have hr0 : dC*r0=dF*rz := by grind
    have key : dC*(r0+S)<0 := by
      have e : dC*(r0+S)=dC*r0+dC*S := by grind
      rw [e,hr0]
      have e2 : dF*(rz+dC*K)=dF*rz+dC*dF*K := by grind
      grind
    by_cases hp : 0<r0+S
    · exact hp
    · have := Rat.mul_le_mul_of_nonneg_left (show 0≤-(r0+S) by grind) (show 0≤-dC by grind)
      grind

/-! ### Checkers -/

/-- Per-cell constants: `λ`-ratio bound, profile-size bound `vE`, `dm` bound. -/
structure CellInfo where
  lam : Nat
  e : Nat
  dm : Nat
  deriving Repr

/-- Integer size of the box part of a vertex's height deviation (scaled by `2 dh`). -/
def vE (v : VRec) : Nat := 2*v.g.absN+v.b0.absN+v.b1.absN+v.b2.absN

def macroVertexLabels : List Nat := [0,1,2,3,4,5,6,7,8,9,285,286,287,288]

def onPlane (pC : FPre) (w : VRec) : Bool := Nat.beq (compsOf pC w).ch0.p (compsOf pC w).ch0.n

def eOK (info : CellInfo) (w : VRec) : Bool := Nat.ble (vE w) info.e && Nat.ble w.dm info.dm

def lamOK (info : CellInfo) (pF : FPre) (m : VRec) : Bool :=
  Nat.ble ((laOf pF m).absN+(lbOf pF m).absN+(lcOf pF m).absN) (info.lam*pF.detAbs)

def lamAll (vt : List VRec) (info : CellInfo) (pF : FPre) : List Nat → Bool
  | [] => true
  | m::ms => (match vt[m]? with
      | some vm => lamOK info pF vm
      | none => false) && lamAll vt info pF ms

/-- Per facet: corners on the cell plane, orientation, size bounds, `λ`-sums. -/
def facetXOK (vt : List VRec) (ft : List Labels) (fc : List Nat) (ci : List CellInfo) (i : Nat) : Bool :=
  match ft[i]?,fc[i]? with
  | some t,some C =>
    match macroLabels[C]?,ci[C]? with
    | some ct,some info =>
      match vt[t.1]?,vt[t.2.1]?,vt[t.2.2]?,vt[ct.1]?,vt[ct.2.1]?,vt[ct.2.2]? with
      | some a,some b,some c,some A,some B,some Cc =>
        onPlane (mkPre A B Cc) a && onPlane (mkPre A B Cc) b && onPlane (mkPre A B Cc) c &&
        ((mkPre a b c).det.mul (mkPre A B Cc).det).isPos &&
        eOK info a && eOK info b && eOK info c &&
        lamAll vt info (mkPre a b c) macroVertexLabels
      | _,_,_,_,_,_ => false
    | _,_ => false
  | _,_ => false

def cross2 (ax ay bx by' : SP) : SP := (ax.mul by').sub (ay.mul bx)

/-- Barycentric numerators of `z` in the triangle `(m0,m1,m2)`. -/
def baryN (m0 m1 m2 z : VRec) : SP×SP×SP :=
  (cross2 (m1.x.sub z.x) (m1.y.sub z.y) (m2.x.sub z.x) (m2.y.sub z.y),
   cross2 (m2.x.sub z.x) (m2.y.sub z.y) (m0.x.sub z.x) (m0.y.sub z.y),
   cross2 (m0.x.sub z.x) (m0.y.sub z.y) (m1.x.sub z.x) (m1.y.sub z.y))

def SP.isNonpos (a : SP) : Bool := Nat.ble a.p a.n

def baryOK (m0 m1 m2 z : VRec) : Bool :=
  let n := baryN m0 m1 m2 z
  (n.1.isNonneg && n.2.1.isNonneg && n.2.2.isNonneg && ((n.1.add n.2.1).add n.2.2).isPos) ||
  (n.1.isNonpos && n.2.1.isNonpos && n.2.2.isNonpos && ((n.1.add n.2.1).add n.2.2).isNeg)

def memNat (j : Nat) : List Nat → Bool
  | [] => false
  | k::ks => Nat.beq j k || memNat j ks

theorem memNat_sound (j : Nat) : ∀ ks : List Nat, memNat j ks=true → j∈ks
  | [],h => by simp [memNat] at h
  | k::ks,h => by
    simp only [memNat,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.eq_of_beq_eq_true h]; simp
    · exact List.mem_cons_of_mem _ (memNat_sound j ks h)

theorem memNat_complete (j : Nat) : ∀ ks : List Nat, j∈ks → memNat j ks=true
  | [],h => by simp at h
  | k::ks,h => by
    simp only [memNat,Bool.or_eq_true]
    rcases List.mem_cons.mp h with h|h
    · left; subst h; exact Nat.beq_refl j
    · right; exact memNat_complete j ks h

/-- Per vertex: a macro triangle containing it. -/
def vcertOK (vt : List VRec) (vc : List (Nat×Nat×Nat)) (j : Nat) : Bool :=
  match vc[j]?,vt[j]? with
  | some m,some z =>
    memNat m.1 macroVertexLabels && memNat m.2.1 macroVertexLabels && memNat m.2.2 macroVertexLabels &&
    (match vt[m.1]?,vt[m.2.1]?,vt[m.2.2]? with
     | some A,some B,some C => baryOK A B C z
     | _,_,_ => false)
  | _,_ => false

/-- The coarse gap inequality, cleared of denominators. -/
def gapOK (G : CGlob) (info : CellInfo) (pC : FPre) (z : VRec) : Bool :=
  Nat.blt (2*G.M*(compsOf pC z).ch0.n+
      pC.detAbs*(info.lam*(info.e*G.M+info.dm*G.dh)+vE z*G.M+z.dm*G.dh))
    (2*G.M*(compsOf pC z).ch0.p)

def gapLoop (G : CGlob) (info : CellInfo) (pC : FPre) (js : List Nat) : Nat → List VRec → Bool
  | _,[] => true
  | j,z::zs => (memNat j js || gapOK G info pC z) && gapLoop G info pC js (j+1) zs

/-- Per coarse cell: the gap against every table vertex outside the closed cell. -/
def gapCell (G : CGlob) (vt : List VRec) (cl : List (List Nat)) (ci : List CellInfo) (C : Nat) : Bool :=
  match macroLabels[C]?,ci[C]?,cl[C]? with
  | some ct,some info,some js =>
    match vt[ct.1]?,vt[ct.2.1]?,vt[ct.2.2]? with
    | some A,some B,some Cc => gapLoop G info (mkPre A B Cc) js 0 vt
    | _,_,_ => false
  | _,_,_ => false

/-- Same-cell checker with the cell's records fetched once. -/
def recsOf (vt : List VRec) (js : List Nat) : List (Nat×VRec) :=
  js.filterMap (fun j => (vt[j]?).map (fun v => (j,v)))

def recRows (G : CGlob) (fp : FPre) (t : Labels) : List (Nat×VRec) → Bool
  | [] => true
  | r::rs => ((Nat.beq r.1 t.1 || Nat.beq r.1 t.2.1 || Nat.beq r.1 t.2.2) || rowCheck G fp r.2) &&
      recRows G fp t rs

def intraOK (G : CGlob) (vt : List VRec) (ft : List Labels) (fc : List Nat) (cl : List (List Nat))
    (i : Nat) : Bool :=
  match ft[i]?,fc[i]? with
  | some t,some C =>
    match cl[C]? with
    | some js =>
      match vt[t.1]?,vt[t.2.1]?,vt[t.2.2]? with
      | some a,some b,some c => recRows G (mkPre a b c) t (recsOf vt js)
      | _,_,_ => false
    | none => false
  | _,_ => false

/-- A range of indices. -/
def rangeAll (P : Nat → Bool) (lo len : Nat) : Bool := (List.range' lo len).all P

theorem rangeAll_sound (P : Nat → Bool) (lo len : Nat) (h : rangeAll P lo len=true) (i : Nat)
    (h1 : lo≤i) (h2 : i<lo+len) : P i=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨h1,h2⟩)

/-! ### Soundness of the auxiliary checkers -/

theorem lamAll_sound (vt : List VRec) (info : CellInfo) (pF : FPre) :
    ∀ ms : List Nat, lamAll vt info pF ms=true → ∀ m vm, m∈ms → vt[m]?=some vm → lamOK info pF vm=true
  | [],_,m,_,hm,_ => by simp at hm
  | k::ks,h,m,vm,hm,hv => by
    simp only [lamAll,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl|hm
    · rw [hv] at h; exact h.1
    · exact lamAll_sound vt info pF ks h.2 m vm hm hv

theorem SP.isNonpos_iff (a : SP) (h : a.isNonpos=true) : a.val≤0 := by
  unfold SP.isNonpos at h; unfold SP.val; have := Nat.le_of_ble_eq_true h; omega

theorem bary_lin (x0 y0 x1 y1 x2 y2 xz yz xa ya p q r : Int) :
    ((x1-xz)*(y2-yz)-(y1-yz)*(x2-xz))*((x0-xa)*p-(y0-ya)*q+r)+
    ((x2-xz)*(y0-yz)-(y2-yz)*(x0-xz))*((x1-xa)*p-(y1-ya)*q+r)+
    ((x0-xz)*(y1-yz)-(y0-yz)*(x1-xz))*((x2-xa)*p-(y2-ya)*q+r)=
    (((x1-xz)*(y2-yz)-(y1-yz)*(x2-xz))+((x2-xz)*(y0-yz)-(y2-yz)*(x0-xz))+
      ((x0-xz)*(y1-yz)-(y0-yz)*(x1-xz)))*((xz-xa)*p-(yz-ya)*q+r) := by
  grind

theorem abs_comb (N n0 n1 n2 L L0 L1 L2 : Int) (h : n0*L0+n1*L1+n2*L2=N*L) :
    N.natAbs*L.natAbs≤n0.natAbs*L0.natAbs+n1.natAbs*L1.natAbs+n2.natAbs*L2.natAbs := by
  rw [← Int.natAbs_mul,← h,← Int.natAbs_mul,← Int.natAbs_mul,← Int.natAbs_mul]
  have h1 := Int.natAbs_add_le (n0*L0+n1*L1) (n2*L2)
  have h2 := Int.natAbs_add_le (n0*L0) (n1*L1)
  omega

/-- The `λ`-sum bound at any vertex certified to lie in a macro triangle. -/
theorem lam_at_vertex (a b c z A B C : VRec) (info : CellInfo) (hb : baryOK A B C z=true)
    (hA : lamOK info (mkPre a b c) A=true) (hB : lamOK info (mkPre a b c) B=true)
    (hC : lamOK info (mkPre a b c) C=true) :
    (laOf (mkPre a b c) z).absN+(lbOf (mkPre a b c) z).absN+(lcOf (mkPre a b c) z).absN≤
      info.lam*(mkPre a b c).detAbs := by
  unfold lamOK at hA hB hC
  have hA' := Nat.le_of_ble_eq_true hA
  have hB' := Nat.le_of_ble_eq_true hB
  have hC' := Nat.le_of_ble_eq_true hC
  generalize hD : info.lam*(mkPre a b c).detAbs = D at hA' hB' hC' ⊢
  -- integer forms
  have absE : ∀ s : SP, s.absN=s.val.natAbs := fun s => by have := SP.absN_val s; omega
  simp only [absE] at hA' hB' hC' ⊢
  have flb : ∀ p : VRec, (lbOf (mkPre a b c) p).val=(p.x.val-a.x.val)*(c.y.val-a.y.val)-
      (p.y.val-a.y.val)*(c.x.val-a.x.val)+0 := by
    intro p; simp only [lbOf,mkPre,SP.val_sub,SP.val_mul]; omega
  have flc : ∀ p : VRec, (lcOf (mkPre a b c) p).val=(p.x.val-a.x.val)*(-(b.y.val-a.y.val))-
      (p.y.val-a.y.val)*(-(b.x.val-a.x.val))+0 := by
    intro p; simp only [lcOf,mkPre,SP.val_sub,SP.val_mul]; grind
  have fla : ∀ p : VRec, (laOf (mkPre a b c) p).val=(p.x.val-a.x.val)*(-(c.y.val-a.y.val)+(b.y.val-a.y.val))-
      (p.y.val-a.y.val)*(-(c.x.val-a.x.val)+(b.x.val-a.x.val))+
      ((b.x.val-a.x.val)*(c.y.val-a.y.val)-(b.y.val-a.y.val)*(c.x.val-a.x.val)) := by
    intro p; simp only [laOf,lbOf,lcOf,mkPre,SP.val_sub,SP.val_mul]; grind
  -- barycentric facts
  unfold baryOK baryN cross2 at hb
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hb
  have hn0 : (((B.x.sub z.x).mul (C.y.sub z.y)).sub ((B.y.sub z.y).mul (C.x.sub z.x))).val=
      (B.x.val-z.x.val)*(C.y.val-z.y.val)-(B.y.val-z.y.val)*(C.x.val-z.x.val) := by
    simp only [SP.val_sub,SP.val_mul]
  have hn1 : (((C.x.sub z.x).mul (A.y.sub z.y)).sub ((C.y.sub z.y).mul (A.x.sub z.x))).val=
      (C.x.val-z.x.val)*(A.y.val-z.y.val)-(C.y.val-z.y.val)*(A.x.val-z.x.val) := by
    simp only [SP.val_sub,SP.val_mul]
  have hn2 : (((A.x.sub z.x).mul (B.y.sub z.y)).sub ((A.y.sub z.y).mul (B.x.sub z.x))).val=
      (A.x.val-z.x.val)*(B.y.val-z.y.val)-(A.y.val-z.y.val)*(B.x.val-z.x.val) := by
    simp only [SP.val_sub,SP.val_mul]
  generalize (((B.x.sub z.x).mul (C.y.sub z.y)).sub ((B.y.sub z.y).mul (C.x.sub z.x))) = s0 at hb hn0
  generalize (((C.x.sub z.x).mul (A.y.sub z.y)).sub ((C.y.sub z.y).mul (A.x.sub z.x))) = s1 at hb hn1
  generalize (((A.x.sub z.x).mul (B.y.sub z.y)).sub ((A.y.sub z.y).mul (B.x.sub z.x))) = s2 at hb hn2
  have hsign : (0≤s0.val ∧ 0≤s1.val ∧ 0≤s2.val ∧ 0<s0.val+s1.val+s2.val) ∨
      (s0.val≤0 ∧ s1.val≤0 ∧ s2.val≤0 ∧ s0.val+s1.val+s2.val<0) := by
    rcases hb with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩|⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
    · left
      have := SP.isPos_iff _ h3; simp only [SP.val_add] at this
      exact ⟨SP.isNonneg_iff _ h0,SP.isNonneg_iff _ h1,SP.isNonneg_iff _ h2,this⟩
    · right
      have := SP.isNeg_iff _ h3; simp only [SP.val_add] at this
      exact ⟨SP.isNonpos_iff _ h0,SP.isNonpos_iff _ h1,SP.isNonpos_iff _ h2,this⟩
  -- the three affine identities
  have comb : ∀ (p q r : Int) (L : VRec → Int),
      (∀ v, L v=(v.x.val-a.x.val)*p-(v.y.val-a.y.val)*q+r) →
      (s0.val+s1.val+s2.val).natAbs*(L z).natAbs≤
        s0.val.natAbs*(L A).natAbs+s1.val.natAbs*(L B).natAbs+s2.val.natAbs*(L C).natAbs := by
    intro p q r L hL
    apply abs_comb
    rw [hL,hL,hL,hL,hn0,hn1,hn2]
    exact bary_lin _ _ _ _ _ _ _ _ _ _ p q r
  have ca := comb _ _ _ (fun v => (laOf (mkPre a b c) v).val) fla
  have cb := comb _ _ _ (fun v => (lbOf (mkPre a b c) v).val) flb
  have cc := comb _ _ _ (fun v => (lcOf (mkPre a b c) v).val) flc
  have hN : (s0.val+s1.val+s2.val).natAbs=s0.val.natAbs+s1.val.natAbs+s2.val.natAbs ∧
      0<(s0.val+s1.val+s2.val).natAbs := by omega
  generalize (s0.val+s1.val+s2.val).natAbs = N at ca cb cc hN
  generalize s0.val.natAbs = A0 at ca cb cc hN
  generalize s1.val.natAbs = A1 at ca cb cc hN
  generalize s2.val.natAbs = A2 at ca cb cc hN
  generalize (laOf (mkPre a b c) z).val.natAbs = la at ca ⊢
  generalize (lbOf (mkPre a b c) z).val.natAbs = lb at cb ⊢
  generalize (lcOf (mkPre a b c) z).val.natAbs = lc at cc ⊢
  generalize (laOf (mkPre a b c) A).val.natAbs = la0 at ca hA'
  generalize (lbOf (mkPre a b c) A).val.natAbs = lb0 at cb hA'
  generalize (lcOf (mkPre a b c) A).val.natAbs = lc0 at cc hA'
  generalize (laOf (mkPre a b c) B).val.natAbs = la1 at ca hB'
  generalize (lbOf (mkPre a b c) B).val.natAbs = lb1 at cb hB'
  generalize (lcOf (mkPre a b c) B).val.natAbs = lc1 at cc hB'
  generalize (laOf (mkPre a b c) C).val.natAbs = la2 at ca hC'
  generalize (lbOf (mkPre a b c) C).val.natAbs = lb2 at cb hC'
  generalize (lcOf (mkPre a b c) C).val.natAbs = lc2 at cc hC'
  have m0 := Nat.mul_le_mul_left A0 hA'
  have m1 := Nat.mul_le_mul_left A1 hB'
  have m2 := Nat.mul_le_mul_left A2 hC'
  have key : N*(la+lb+lc)≤N*D := by
    rw [hN.1,Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul] at *
    simp only [Nat.add_mul] at m0 m1 m2 ca cb cc ⊢
    omega
  exact Nat.le_of_mul_le_mul_left key hN.2

theorem recRows_sound (G : CGlob) (fp : FPre) (t : Labels) :
    ∀ rs : List (Nat×VRec), recRows G fp t rs=true →
      ∀ j v, (j,v)∈rs → j≠t.1 → j≠t.2.1 → j≠t.2.2 → rowCheck G fp v=true
  | [],_,j,v,hm,_,_,_ => by simp at hm
  | r::rs,h,j,v,hm,h1,h2,h3 => by
    simp only [recRows,Bool.and_eq_true,Bool.or_eq_true] at h
    rcases List.mem_cons.mp hm with rfl|hm
    · rcases h.1 with ((e|e)|e)|e
      · exact absurd (Nat.eq_of_beq_eq_true e) h1
      · exact absurd (Nat.eq_of_beq_eq_true e) h2
      · exact absurd (Nat.eq_of_beq_eq_true e) h3
      · exact e
    · exact recRows_sound G fp t rs h.2 j v hm h1 h2 h3

theorem mem_recsOf (vt : List VRec) (js : List Nat) (j : Nat) (v : VRec) (hj : j∈js)
    (hv : vt[j]?=some v) : (j,v)∈recsOf vt js := by
  unfold recsOf
  rw [List.mem_filterMap]
  exact ⟨j,hj,by rw [hv]; rfl⟩

theorem intraOK_sound (G : CGlob) (vt : List VRec) (ft : List Labels) (fc : List Nat)
    (cl : List (List Nat)) (i : Nat) (h : intraOK G vt ft fc cl i=true) (t : Labels) (C : Nat)
    (js : List Nat) (ht : ft[i]?=some t) (hC : fc[i]?=some C) (hjs : cl[C]?=some js) :
    ∀ va vb vc vj j, vt[t.1]?=some va → vt[t.2.1]?=some vb → vt[t.2.2]?=some vc →
      j∈js → vt[j]?=some vj → j≠t.1 → j≠t.2.1 → j≠t.2.2 → rowCheck G (mkPre va vb vc) vj=true := by
  intro va vb vc vj j ha hb hc hj hv h1 h2 h3
  unfold intraOK at h
  rw [ht,hC] at h
  simp only [hjs,ha,hb,hc] at h
  exact recRows_sound G _ t _ h j vj (mem_recsOf vt js j vj hj hv) h1 h2 h3

theorem gapLoop_sound (G : CGlob) (info : CellInfo) (pC : FPre) (js : List Nat) :
    ∀ (vs : List VRec) (k : Nat), gapLoop G info pC js k vs=true →
      ∀ j z, vs[j]?=some z → k+j∉js → gapOK G info pC z=true
  | [],_,_,j,z,hz,_ => by simp at hz
  | w::ws,k,h,j,z,hz,hn => by
    simp only [gapLoop,Bool.and_eq_true,Bool.or_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hz
      subst hz
      rcases h.1 with e|e
      · exact absurd (memNat_sound _ _ e) hn
      · exact e
    | succ j =>
      simp only [List.getElem?_cons_succ] at hz
      exact gapLoop_sound G info pC js ws (k+1) h.2 j z hz (by rw [show k+1+j=k+(j+1) by omega]; exact hn)

/-! ### The δ bound over the box -/

theorem absN_bounds (s : SP) : -((s.absN:Nat):Rat)≤(s.val:Rat) ∧ (s.val:Rat)≤((s.absN:Nat):Rat) := by
  have h := SP.absN_val s
  have h1 : -((s.absN:Nat):Int)≤s.val ∧ s.val≤((s.absN:Nat):Int) := by omega
  have c1 : ((-((s.absN:Nat):Int):Int):Rat)≤((s.val:Int):Rat) := by exact_mod_cast h1.1
  have c2 : ((s.val:Int):Rat)≤((((s.absN:Nat):Int)):Rat) := by exact_mod_cast h1.2
  push_cast at c1 c2
  exact ⟨c1,c2⟩

/-- `δ_w` of a table vertex at a box point, and its bound. -/
def deltaOf (G : CGlob) (w : VRec) (t3 t0 t1 t2 eps d : Rat) : Rat :=
  (t3*(w.g.val:Rat)+t0*(w.b0.val:Rat)+t1*(w.b1.val:Rat)+t2*(w.b2.val:Rat))*(1/(G.dh:Rat))+
    ((t3/power 768)*eps)*d

def ebound (G : CGlob) (e dm : Nat) : Rat := (e:Rat)*(1/(2*(G.dh:Rat)))+(dm:Rat)*(1/(2*(G.M:Rat)))

theorem pt_split (G : CGlob) (w : VRec) (t3 t0 t1 t2 eps d : Rat) :
    w.pt G t3 t0 t1 t2 eps d=⟨(w.x.val:Rat)*(1/(G.dx:Rat)),(w.y.val:Rat)*(1/(G.dx:Rat)),
      (w.h0.val:Rat)*(1/(G.dh:Rat))+deltaOf G w t3 t0 t1 t2 eps d⟩ := by
  unfold VRec.pt deltaOf
  congr 1
  grind

theorem pt_zero (G : CGlob) (w : VRec) :
    w.pt G 0 0 0 0 0 0=⟨(w.x.val:Rat)*(1/(G.dx:Rat)),(w.y.val:Rat)*(1/(G.dx:Rat)),
      (w.h0.val:Rat)*(1/(G.dh:Rat))⟩ := by
  rw [pt_split]
  unfold deltaOf
  congr 1
  grind

theorem delta_bound (G : CGlob) (hdh : 0<G.dh) (hdD : 0<G.dD)
    (hM : (G.M:Rat)=power 259*power 768*G.dD) (w : VRec)
    (T t0 t1 t2 eps d : Rat) (hT : 1≤T) (b0 : 0≤t0) (u0 : t0<1/2) (b1 : 0≤t1) (u1 : t1<1/2)
    (b2 : 0≤t2) (u2 : t2<1/2) (he0 : 0≤eps) (he1 : eps≤1/power 260) (hd : DOk G w d) :
    -(ebound G (vE w) w.dm)≤deltaOf G w (1/T) t0 t1 t2 eps d ∧
      deltaOf G w (1/T) t0 t1 t2 eps d≤ebound G (vE w) w.dm := by
  obtain ⟨p3,u3⟩ := ConvexUnfolding.SectionG.RowChecker.guard_unit T (1/T) hT rfl
  have hdhR : (0:Rat)<(G.dh:Rat) := by exact_mod_cast hdh
  have hdDR : (0:Rat)<(G.dD:Rat) := by exact_mod_cast hdD
  obtain ⟨g1,g2⟩ := mul_bound _ _ (1/T) 1 (absN_bounds w.g).1 (absN_bounds w.g).2 (by grind) u3
  obtain ⟨c01,c02⟩ := mul_bound _ _ t0 (1/2) (absN_bounds w.b0).1 (absN_bounds w.b0).2 (by grind) (by grind)
  obtain ⟨c11,c12⟩ := mul_bound _ _ t1 (1/2) (absN_bounds w.b1).1 (absN_bounds w.b1).2 (by grind) (by grind)
  obtain ⟨c21,c22⟩ := mul_bound _ _ t2 (1/2) (absN_bounds w.b2).1 (absN_bounds w.b2).2 (by grind) (by grind)
  -- the box part
  have hvE : ((vE w:Nat):Rat)=2*((w.g.absN:Nat):Rat)+((w.b0.absN:Nat):Rat)+((w.b1.absN:Nat):Rat)+
      ((w.b2.absN:Nat):Rat) := by unfold vE; push_cast; rfl
  have hk : 0<1/(G.dh:Rat) := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ hdhR
  generalize hX : (1/T)*(w.g.val:Rat)+t0*(w.b0.val:Rat)+t1*(w.b1.val:Rat)+t2*(w.b2.val:Rat) = X
  have hXb : -(((vE w:Nat):Rat)/2)≤X ∧ X≤((vE w:Nat):Rat)/2 := by
    rw [hvE]; constructor <;> grind
  have kx1 := Rat.mul_le_mul_of_nonneg_right hXb.1 (Rat.le_of_lt hk)
  have kx2 := Rat.mul_le_mul_of_nonneg_right hXb.2 (Rat.le_of_lt hk)
  -- the profile part
  have hq0 : 0≤(1/T/power 768)*eps := by
    have := ConvexUnfolding.SectionG.RowChecker.div_nonneg_core (1/T) (power 768) (power_pos 768)
      (Rat.le_of_lt p3)
    exact Rat.mul_nonneg this he0
  have hq1 : (1/T/power 768)*eps≤1/(power 768*power 260) := by
    have h1 : 1/T/power 768≤1/power 768 := by
      have := Rat.mul_le_mul_of_nonneg_right u3
        (Rat.le_of_lt (ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ (power_pos 768)))
      have e1 : 1/T/power 768=(1/T)*(1/power 768) := by grind
      rw [e1]; grind
    have := Rat.mul_le_mul_of_nonneg_left he1 (Rat.le_of_lt
      (ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ (power_pos 768)))
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 he0
    have e2 : 1/(power 768*power 260)=(1/power 768)*(1/power 260) := by
      have := power_pos 768; have := power_pos 260; grind
    rw [e2]; exact Rat.le_trans h2 this
  have hdle : d≤(w.dm:Rat)*(1/(G.dD:Rat)) := by
    have hv : 0<1/(G.dD:Rat) := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ hdDR
    have := Rat.mul_le_mul_of_nonneg_right hd.2 (Rat.le_of_lt hv)
    have e : d*G.dD*(1/(G.dD:Rat))=d := by have : (G.dD:Rat)≠0 := Rat.ne_of_gt hdDR; grind
    rw [e] at this; exact this
  have hqd0 : 0≤((1/T/power 768)*eps)*d := Rat.mul_nonneg hq0 hd.1
  have hqd1 : ((1/T/power 768)*eps)*d≤(w.dm:Rat)*(1/(2*(G.M:Rat))) := by
    have m1 := Rat.mul_le_mul_of_nonneg_right hq1 hd.1
    have m2 := Rat.mul_le_mul_of_nonneg_left hdle (Rat.le_of_lt
      (ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _
        (Rat.mul_pos (power_pos 768) (power_pos 260))))
    have e : 1/(power 768*power 260)*((w.dm:Rat)*(1/(G.dD:Rat)))=(w.dm:Rat)*(1/(2*(G.M:Rat))) := by
      rw [hM]
      have h260 : power 260=power 259*2 := power_succ 259
      rw [h260]
      have := power_pos 259; have := power_pos 768
      have : (G.dD:Rat)≠0 := Rat.ne_of_gt hdDR
      grind
    rw [e] at m2
    exact Rat.le_trans m1 m2
  unfold deltaOf ebound
  rw [hX]
  have e1 : ((vE w:Nat):Rat)*(1/(2*(G.dh:Rat)))=((vE w:Nat):Rat)/2*(1/(G.dh:Rat)) := by
    have : (G.dh:Rat)≠0 := Rat.ne_of_gt hdhR; grind
  rw [e1]
  constructor <;> grind

/-! ### The cross-cell row bound in table terms -/

theorem coarse_row (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (A B Cc w : VRec) :
    rowValue ⟨⟨(A.x.val:Rat)*(1/(G.dx:Rat)),(A.y.val:Rat)*(1/(G.dx:Rat)),(A.h0.val:Rat)*(1/(G.dh:Rat))⟩,
      ⟨(B.x.val:Rat)*(1/(G.dx:Rat)),(B.y.val:Rat)*(1/(G.dx:Rat)),(B.h0.val:Rat)*(1/(G.dh:Rat))⟩,
      ⟨(Cc.x.val:Rat)*(1/(G.dx:Rat)),(Cc.y.val:Rat)*(1/(G.dx:Rat)),(Cc.h0.val:Rat)*(1/(G.dh:Rat))⟩⟩
      ((w.x.val:Rat)*(1/(G.dx:Rat))) ((w.y.val:Rat)*(1/(G.dx:Rat))) ((w.h0.val:Rat)*(1/(G.dh:Rat)))*
      ((G.dx:Rat)*G.dx*G.dh)=(((compsOf (mkPre A B Cc) w).ch0.val:Int):Rat) := by
  have h := geo_row_identity G hdx hdh A B Cc w 0 0 0 0 0 0 0 0 0
  rw [pt_zero,pt_zero,pt_zero,pt_zero] at h
  rw [h]
  unfold ConvexUnfolding.SectionG.RowChecker.rowCorr geoRow
  have z : (0:Rat)/power 768=0 := by grind
  simp only [z,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]

theorem det_scaled (k : Rat) (a b c : VRec) :
    ((b.x.val:Rat)*k-(a.x.val:Rat)*k)*((c.y.val:Rat)*k-(a.y.val:Rat)*k)-
      ((b.y.val:Rat)*k-(a.y.val:Rat)*k)*((c.x.val:Rat)*k-(a.x.val:Rat)*k)=
      (((mkPre a b c).det.val:Int):Rat)*(k*k) := by
  simp only [mkPre,cast_val_sub,cast_val_mul]
  grind

theorem lb_scaled (k : Rat) (a b c z : VRec) :
    ((z.x.val:Rat)*k-(a.x.val:Rat)*k)*((c.y.val:Rat)*k-(a.y.val:Rat)*k)-
      ((z.y.val:Rat)*k-(a.y.val:Rat)*k)*((c.x.val:Rat)*k-(a.x.val:Rat)*k)=
      (((lbOf (mkPre a b c) z).val:Int):Rat)*(k*k) := by
  simp only [lbOf,mkPre,cast_val_sub,cast_val_mul]
  grind

theorem lc_scaled (k : Rat) (a b c z : VRec) :
    ((b.x.val:Rat)*k-(a.x.val:Rat)*k)*((z.y.val:Rat)*k-(a.y.val:Rat)*k)-
      ((b.y.val:Rat)*k-(a.y.val:Rat)*k)*((z.x.val:Rat)*k-(a.x.val:Rat)*k)=
      (((lcOf (mkPre a b c) z).val:Int):Rat)*(k*k) := by
  simp only [lcOf,mkPre,cast_val_sub,cast_val_mul]
  grind

theorem la_cast (a b c z : VRec) :
    (((laOf (mkPre a b c) z).val:Int):Rat)=(((mkPre a b c).det.val:Int):Rat)-
      (((lbOf (mkPre a b c) z).val:Int):Rat)-(((lcOf (mkPre a b c) z).val:Int):Rat) := by
  simp only [laOf,cast_val_sub]

theorem absN_cast_cases (s : SP) :
    ((s.absN:Nat):Rat)=((s.val:Int):Rat) ∨ ((s.absN:Nat):Rat)=-((s.val:Int):Rat) := by
  have h := SP.absN_val s
  rcases Int.natAbs_eq s.val with e|e
  · left
    have : ((s.absN:Nat):Int)=s.val := by omega
    have c : ((((s.absN:Nat):Int)):Rat)=((s.val:Int):Rat) := by rw [this]
    push_cast at c; exact c
  · right
    have : ((s.absN:Nat):Int)=-s.val := by omega
    have c : ((((s.absN:Nat):Int)):Rat)=((-s.val:Int):Rat) := by rw [this]
    push_cast at c; exact c

theorem gap_alg (D L e dm E zd kk dh M : Rat) (hdh : dh≠0) (hM : M≠0) :
    D*kk*(L*(e*(1/(2*dh))+dm*(1/(2*M)))+(E*(1/(2*dh))+zd*(1/(2*M))))=
      (D*(L*(e*M+dm*dh)+E*M+zd*dh))*(kk/(2*dh*M)) := by
  have h1 : 1/(2*dh)=M*(1/(2*dh*M)) := by grind
  have h2 : 1/(2*M)=dh*(1/(2*dh*M)) := by grind
  have h3 : kk/(2*dh*M)=kk*(1/(2*dh*M)) := by grind
  rw [h1,h2,h3]
  generalize 1/(2*dh*M) = w
  grind

/-- `RowPos` for a facet/vertex pair from the cross-cell certificates. -/
theorem cross_rowpos (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (hdD : 0<G.dD)
    (hM : (G.M:Rat)=power 259*power 768*G.dD)
    (hf0 : 0<G.f0n) (hf0d : 0<G.f0d) (hf1 : 0<G.f1n) (hf1d : 0<G.f1d)
    (hf2 : 0<G.f2n) (hf2d : 0<G.f2d)
    (a b c z A B Cc : VRec) (info : CellInfo)
    (hpa : onPlane (mkPre A B Cc) a=true) (hpb : onPlane (mkPre A B Cc) b=true)
    (hpc : onPlane (mkPre A B Cc) c=true)
    (hor : ((mkPre a b c).det.mul (mkPre A B Cc).det).isPos=true)
    (hea : eOK info a=true) (heb : eOK info b=true) (hec : eOK info c=true)
    (hlam : (laOf (mkPre a b c) z).absN+(lbOf (mkPre a b c) z).absN+(lcOf (mkPre a b c) z).absN≤
      info.lam*(mkPre a b c).detAbs)
    (hgap : gapOK G info (mkPre A B Cc) z=true) :
    RowPos G a b c z := by
  intro T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi h2lo h2hi he0 he1 da db dc dz hda hdb hdc hdz
  have pos : ∀ n d : Nat, 0<n → 0<d → (0:Rat)<(n:Rat)/d := by
    intro n d hn hd
    have h1 : (0:Rat)<(n:Rat) := by exact_mod_cast hn
    have h2 : (0:Rat)<(d:Rat) := by exact_mod_cast hd
    have h3 := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ h2
    have h4 : (n:Rat)/d=(n:Rat)*(1/d) := by grind
    rw [h4]; exact Rat.mul_pos h1 h3
  obtain ⟨b0,_⟩ := ConvexUnfolding.SectionG.RowChecker.box_unit T _ t0 hT (pos _ _ hf0 hf0d) h0lo h0hi
  obtain ⟨b1,_⟩ := ConvexUnfolding.SectionG.RowChecker.box_unit T _ t1 hT (pos _ _ hf1 hf1d) h1lo h1hi
  obtain ⟨b2,_⟩ := ConvexUnfolding.SectionG.RowChecker.box_unit T _ t2 hT (pos _ _ hf2 hf2d) h2lo h2hi
  have hdxR : (0:Rat)<(G.dx:Rat) := by exact_mod_cast hdx
  have hdhR : (0:Rat)<(G.dh:Rat) := by exact_mod_cast hdh
  have hdDR : (0:Rat)<(G.dD:Rat) := by exact_mod_cast hdD
  have hMR : (0:Rat)<(G.M:Rat) := by
    rw [hM]; exact Rat.mul_pos (Rat.mul_pos (power_pos 259) (power_pos 768)) hdDR
  generalize hk : 1/(G.dx:Rat) = k
  have hkdx : k*G.dx=1 := by rw [← hk]; have : (G.dx:Rat)≠0 := Rat.ne_of_gt hdxR; grind
  have hk0 : 0<k := by rw [← hk]; exact ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ hdxR
  have hkk : 0<k*k := Rat.mul_pos hk0 hk0
  rw [pt_split,pt_split,pt_split,pt_split]
  simp only [hk]
  -- delta bounds
  have dA := delta_bound G hdh hdD hM a T t0 t1 t2 eps da hT b0 h0hi b1 h1hi b2 h2hi he0 he1 hda
  have dB := delta_bound G hdh hdD hM b T t0 t1 t2 eps db hT b0 h0hi b1 h1hi b2 h2hi he0 he1 hdb
  have dC := delta_bound G hdh hdD hM c T t0 t1 t2 eps dc hT b0 h0hi b1 h1hi b2 h2hi he0 he1 hdc
  have dZ := delta_bound G hdh hdD hM z T t0 t1 t2 eps dz hT b0 h0hi b1 h1hi b2 h2hi he0 he1 hdz
  have emono : ∀ w : VRec, eOK info w=true → ebound G (vE w) w.dm≤ebound G info.e info.dm := by
    intro w hw
    unfold eOK at hw
    simp only [Bool.and_eq_true] at hw
    have h1 : ((vE w:Nat):Rat)≤(info.e:Rat) := by exact_mod_cast Nat.le_of_ble_eq_true hw.1
    have h2 : ((w.dm:Nat):Rat)≤(info.dm:Rat) := by exact_mod_cast Nat.le_of_ble_eq_true hw.2
    unfold ebound
    have p1 : 0<1/(2*(G.dh:Rat)) := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ (by grind)
    have p2 : 0<1/(2*(G.M:Rat)) := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ (by grind)
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt p1)
    have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt p2)
    grind
  have ma := emono a hea
  have mb := emono b heb
  have mc := emono c hec
  -- coarse rows
  have rowA := coarse_row G hdx hdh A B Cc a
  have rowB := coarse_row G hdx hdh A B Cc b
  have rowC := coarse_row G hdx hdh A B Cc c
  have rowZ := coarse_row G hdx hdh A B Cc z
  simp only [hk] at rowA rowB rowC rowZ
  have hP : (0:Rat)<(G.dx:Rat)*G.dx*G.dh := Rat.mul_pos (Rat.mul_pos hdxR hdxR) hdhR
  have zero_of : ∀ w : VRec, onPlane (mkPre A B Cc) w=true →
      (((compsOf (mkPre A B Cc) w).ch0.val:Int):Rat)=0 := by
    intro w hw
    unfold onPlane at hw
    have := Nat.eq_of_beq_eq_true hw
    unfold SP.val; rw [this]; simp
  have rz0 : ∀ r : Rat, r*((G.dx:Rat)*G.dx*G.dh)=0 → r=0 := by
    intro r hr
    rcases Rat.mul_eq_zero.mp hr with h|h
    · exact h
    · exact absurd h (Rat.ne_of_gt hP)
  have hdetF := det_scaled k a b c
  have hdetC := det_scaled k A B Cc
  have hlb := lb_scaled k a b c z
  have hlc := lc_scaled k a b c z
  have hla := la_cast a b c z
  have hdetabs : (mkPre a b c).detAbs=(mkPre a b c).det.absN := rfl
  have hdetabsC : (mkPre A B Cc).detAbs=(mkPre A B Cc).det.absN := rfl
  -- orientation
  have horR : 0<(((mkPre a b c).det.val:Int):Rat)*(((mkPre A B Cc).det.val:Int):Rat) := by
    have := SP.isPos_iff _ hor
    rw [SP.val_mul] at this
    have c : ((0:Int):Rat)<(((mkPre a b c).det.val*(mkPre A B Cc).det.val:Int):Rat) := by
      exact_mod_cast this
    push_cast at c; exact c
  have absb := fun s => absN_bounds s
  have hlamR : ((laOf (mkPre a b c) z).absN:Rat)+((lbOf (mkPre a b c) z).absN:Rat)+
      ((lcOf (mkPre a b c) z).absN:Rat)≤(info.lam:Rat)*((mkPre a b c).detAbs:Rat) := by
    exact_mod_cast hlam
  have hgapR : (((mkPre A B Cc).detAbs*(info.lam*(info.e*G.M+info.dm*G.dh)+vE z*G.M+z.dm*G.dh):Nat):Rat)<
      2*(G.M:Rat)*(((compsOf (mkPre A B Cc) z).ch0.val:Int):Rat) := by
    unfold gapOK at hgap
    have h := Nat.blt_eq.mp hgap
    have h' : ((2*G.M*(compsOf (mkPre A B Cc) z).ch0.n+(mkPre A B Cc).detAbs*
        (info.lam*(info.e*G.M+info.dm*G.dh)+vE z*G.M+z.dm*G.dh):Nat):Rat)<
        ((2*G.M*(compsOf (mkPre A B Cc) z).ch0.p:Nat):Rat) := by exact_mod_cast h
    unfold SP.val; push_cast at h' ⊢; grind
  apply cross_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ (ebound G info.e info.dm) (ebound G (vE z) z.dm) (info.lam:Rat)
    (((laOf (mkPre a b c) z).absN:Rat)*(k*k)) (((lbOf (mkPre a b c) z).absN:Rat)*(k*k))
    (((lcOf (mkPre a b c) z).absN:Rat)*(k*k)) (((mkPre a b c).detAbs:Rat)*(k*k))
    (((mkPre A B Cc).detAbs:Rat)*(k*k))
  · exact rz0 _ (by rw [rowA]; exact zero_of a hpa)
  · exact rz0 _ (by rw [rowB]; exact zero_of b hpb)
  · exact rz0 _ (by rw [rowC]; exact zero_of c hpc)
  · rw [hdetF,hdetC]
    have := Rat.mul_pos horR (Rat.mul_pos hkk hkk)
    grind
  · rw [hdetF,hdetabs]
    rcases absN_cast_cases (mkPre a b c).det with e|e <;> rw [e] <;> grind
  · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt hkk)
  · rw [hdetC,hdetabsC]
    rcases absN_cast_cases (mkPre A B Cc).det with e|e <;> rw [e] <;> grind
  · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt hkk)
  · constructor <;> grind
  · constructor <;> grind
  · constructor <;> grind
  · exact dZ
  · rw [hdetF,hlb,hlc]
    have h1 := Rat.mul_le_mul_of_nonneg_right (absb (laOf (mkPre a b c) z)).1 (Rat.le_of_lt hkk)
    have h2 := Rat.mul_le_mul_of_nonneg_right (absb (laOf (mkPre a b c) z)).2 (Rat.le_of_lt hkk)
    rw [hla] at h1 h2
    constructor <;> grind
  · rw [hlb]
    have h1 := Rat.mul_le_mul_of_nonneg_right (absb (lbOf (mkPre a b c) z)).1 (Rat.le_of_lt hkk)
    have h2 := Rat.mul_le_mul_of_nonneg_right (absb (lbOf (mkPre a b c) z)).2 (Rat.le_of_lt hkk)
    constructor <;> grind
  · rw [hlc]
    have h1 := Rat.mul_le_mul_of_nonneg_right (absb (lcOf (mkPre a b c) z)).1 (Rat.le_of_lt hkk)
    have h2 := Rat.mul_le_mul_of_nonneg_right (absb (lcOf (mkPre a b c) z)).2 (Rat.le_of_lt hkk)
    constructor <;> grind
  · have := Rat.mul_le_mul_of_nonneg_right hlamR (Rat.le_of_lt hkk)
    grind
  · -- the gap
    have hrz : rowValue ⟨⟨(A.x.val:Rat)*k,(A.y.val:Rat)*k,(A.h0.val:Rat)*(1/(G.dh:Rat))⟩,
        ⟨(B.x.val:Rat)*k,(B.y.val:Rat)*k,(B.h0.val:Rat)*(1/(G.dh:Rat))⟩,
        ⟨(Cc.x.val:Rat)*k,(Cc.y.val:Rat)*k,(Cc.h0.val:Rat)*(1/(G.dh:Rat))⟩⟩
        ((z.x.val:Rat)*k) ((z.y.val:Rat)*k) ((z.h0.val:Rat)*(1/(G.dh:Rat)))=
        (2*(G.M:Rat)*(((compsOf (mkPre A B Cc) z).ch0.val:Int):Rat))*(k*k/(2*(G.dh:Rat)*G.M)) := by
      have hne : (G.dh:Rat)≠0 := Rat.ne_of_gt hdhR
      have hMne : (G.M:Rat)≠0 := Rat.ne_of_gt hMR
      generalize rowValue _ _ _ _ = rz at rowZ ⊢
      rw [← rowZ]
      have : k*k*((G.dx:Rat)*G.dx)=1 := by
        have : k*k*((G.dx:Rat)*G.dx)=(k*G.dx)*(k*G.dx) := by grind
        rw [this,hkdx]; exact Rat.mul_one 1
      grind
    rw [hrz]
    have hq : 0<k*k/(2*(G.dh:Rat)*G.M) := by
      have : 0<2*(G.dh:Rat)*G.M := Rat.mul_pos (Rat.mul_pos (by grind) hdhR) hMR
      have h3 := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ this
      have e : k*k/(2*(G.dh:Rat)*G.M)=(k*k)*(1/(2*(G.dh:Rat)*G.M)) := by grind
      rw [e]; exact Rat.mul_pos hkk h3
    have hl := Rat.mul_lt_mul_of_pos_right hgapR hq
    have e1 : ((mkPre A B Cc).detAbs:Rat)*(k*k)*((info.lam:Rat)*ebound G info.e info.dm+ebound G (vE z) z.dm)=
        (((mkPre A B Cc).detAbs*(info.lam*(info.e*G.M+info.dm*G.dh)+vE z*G.M+z.dm*G.dh):Nat):Rat)*
          (k*k/(2*(G.dh:Rat)*G.M)) := by
      unfold ebound
      push_cast
      exact gap_alg _ _ _ _ _ _ _ _ _ (Rat.ne_of_gt hdhR) (Rat.ne_of_gt hMR)
    rw [e1]; exact hl

/-! ### Checker soundness and the cross-cell pair theorem -/

theorem facetXOK_sound (vt : List VRec) (ft : List Labels) (fc : List Nat) (ci : List CellInfo)
    (i : Nat) (h : facetXOK vt ft fc ci i=true) (t : Labels) (C : Nat) (ht : ft[i]?=some t)
    (hC : fc[i]?=some C) :
    ∃ ct info a b c A B Cc, macroLabels[C]?=some ct ∧ ci[C]?=some info ∧
      vt[t.1]?=some a ∧ vt[t.2.1]?=some b ∧ vt[t.2.2]?=some c ∧
      vt[ct.1]?=some A ∧ vt[ct.2.1]?=some B ∧ vt[ct.2.2]?=some Cc ∧
      onPlane (mkPre A B Cc) a=true ∧ onPlane (mkPre A B Cc) b=true ∧ onPlane (mkPre A B Cc) c=true ∧
      ((mkPre a b c).det.mul (mkPre A B Cc).det).isPos=true ∧
      eOK info a=true ∧ eOK info b=true ∧ eOK info c=true ∧
      lamAll vt info (mkPre a b c) macroVertexLabels=true := by
  unfold facetXOK at h
  simp only [ht,hC] at h
  cases hct : macroLabels[C]? with
  | none => simp [hct] at h
  | some ct =>
    cases hci : ci[C]? with
    | none => simp [hct,hci] at h
    | some info =>
      simp only [hct,hci] at h
      cases ha : vt[t.1]? <;> cases hb : vt[t.2.1]? <;> cases hc : vt[t.2.2]? <;>
        cases hA : vt[ct.1]? <;> cases hB : vt[ct.2.1]? <;> cases hCc : vt[ct.2.2]? <;>
        simp only [ha,hb,hc,hA,hB,hCc,Bool.false_eq_true,Bool.and_eq_true] at h
      rename_i a b c A B Cc
      obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
      refine ⟨ct,info,a,b,c,A,B,Cc,?_,?_,?_,?_,?_,?_,?_,?_,h1,h2,h3,h4,h5,h6,h7,h8⟩ <;>
        first | rfl | assumption

theorem vcertOK_sound (vt : List VRec) (vc : List (Nat×Nat×Nat)) (j : Nat) (h : vcertOK vt vc j=true)
    (z : VRec) (hz : vt[j]?=some z) :
    ∃ m A B C, vc[j]?=some m ∧ m.1∈macroVertexLabels ∧ m.2.1∈macroVertexLabels ∧
      m.2.2∈macroVertexLabels ∧ vt[m.1]?=some A ∧ vt[m.2.1]?=some B ∧ vt[m.2.2]?=some C ∧
      baryOK A B C z=true := by
  unfold vcertOK at h
  simp only [hz] at h
  cases hm : vc[j]? with
  | none => simp [hm] at h
  | some m =>
    simp only [hm] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨m1,m2⟩,m3⟩,h⟩ := h
    cases hA : vt[m.1]? <;> cases hB : vt[m.2.1]? <;> cases hC : vt[m.2.2]? <;>
      simp only [hA,hB,hC,Bool.false_eq_true] at h
    rename_i A B C
    refine ⟨m,A,B,C,?_,memNat_sound _ _ m1,memNat_sound _ _ m2,memNat_sound _ _ m3,?_,?_,?_,h⟩ <;>
      first | rfl | assumption

theorem gapCell_sound (G : CGlob) (vt : List VRec) (cl : List (List Nat)) (ci : List CellInfo) (C : Nat)
    (h : gapCell G vt cl ci C=true) (ct : Labels) (info : CellInfo) (js : List Nat)
    (hct : macroLabels[C]?=some ct) (hci : ci[C]?=some info) (hjs : cl[C]?=some js)
    (A B Cc : VRec) (hA : vt[ct.1]?=some A) (hB : vt[ct.2.1]?=some B) (hCc : vt[ct.2.2]?=some Cc) :
    ∀ j z, vt[j]?=some z → j∉js → gapOK G info (mkPre A B Cc) z=true := by
  intro j z hz hn
  unfold gapCell at h
  simp only [hct,hci,hjs,hA,hB,hCc] at h
  exact gapLoop_sound G info (mkPre A B Cc) js vt 0 h j z hz (by simpa using hn)

/-- Cross-cell pairs: `RowPos` from the three certificates, no per-row check. -/
theorem cross_pair (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (hdD : 0<G.dD)
    (hM : (G.M:Rat)=power 259*power 768*G.dD)
    (hf0 : 0<G.f0n) (hf0d : 0<G.f0d) (hf1 : 0<G.f1n) (hf1d : 0<G.f1d)
    (hf2 : 0<G.f2n) (hf2d : 0<G.f2d)
    (vt : List VRec) (ft : List Labels) (fc : List Nat) (cl : List (List Nat)) (ci : List CellInfo)
    (vc : List (Nat×Nat×Nat)) (i C : Nat) (t : Labels) (js : List Nat)
    (ht : ft[i]?=some t) (hC : fc[i]?=some C) (hjs : cl[C]?=some js)
    (hF : facetXOK vt ft fc ci i=true) (hG : gapCell G vt cl ci C=true)
    (va vb vc' vj : VRec) (j : Nat) (ha : vt[t.1]?=some va) (hb : vt[t.2.1]?=some vb)
    (hc : vt[t.2.2]?=some vc') (hj : vt[j]?=some vj) (hV : vcertOK vt vc j=true) (hn : j∉js) :
    RowPos G va vb vc' vj := by
  obtain ⟨ct,info,a,b,c,A,B,Cc,hct,hci,ha',hb',hc',hA,hB,hCc,p1,p2,p3,hor,e1,e2,e3,hl⟩ :=
    facetXOK_sound vt ft fc ci i hF t C ht hC
  rw [ha] at ha'; rw [hb] at hb'; rw [hc] at hc'
  cases Option.some.inj ha'; cases Option.some.inj hb'; cases Option.some.inj hc'
  obtain ⟨m,MA,MB,MC,_,m1,m2,m3,hMA,hMB,hMC,hbary⟩ := vcertOK_sound vt vc j hV vj hj
  have lA := lamAll_sound vt info _ _ hl _ MA m1 hMA
  have lB := lamAll_sound vt info _ _ hl _ MB m2 hMB
  have lC := lamAll_sound vt info _ _ hl _ MC m3 hMC
  have hlam := lam_at_vertex va vb vc' vj MA MB MC info hbary lA lB lC
  have hgap := gapCell_sound G vt cl ci C hG ct info js hct hci hjs A B Cc hA hB hCc j vj hj hn
  exact cross_rowpos G hdx hdh hdD hM hf0 hf0d hf1 hf1d hf2 hf2d va vb vc' vj A B Cc info p1 p2 p3 hor
    e1 e2 e3 hlam hgap

end ConvexUnfolding.SectionH.FixedSupport
