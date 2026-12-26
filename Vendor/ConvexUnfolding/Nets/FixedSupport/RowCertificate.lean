module

public import ConvexUnfolding.Nets.FixedSupport.SignedRow
public import ConvexUnfolding.Nets.FixedSupport.HeightForms
public import ConvexUnfolding.Nets.FixedSupport.PerturbationLemma

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A compact certificate for the fixed support rows, and its soundness

Certificate data: a vertex table (integer-scaled footprint `x y`, height form
`h0 g b0 b1 b2`, and an integer upper bound `dm` for the perturbation profile)
and, per facet, three indices into the table. The rows are NOT stored: for a
facet `(a,b,c)` the checker precomputes ten plane coefficients, and for every
table vertex `v` outside the facet it computes the five integer row
coefficients `C_J = wx P_J + wy Q_J - det (J_v - J_a)` (`J ∈ {h0,g,b0,b1,b2}`)
and the sensitivity `S = Σ |λ_w| dm_w`, then performs the box case analysis.
All kernel arithmetic is on pairs of natural numbers `p - n` (no `Int`/`Rat`
in the hot loop), which the kernel evaluates with GMP-accelerated `Nat`
primitives only.

Soundness (`rowCheck_sound`): if `rowCheck` accepts `(a,b,c;v)`, then for every
box point (`T ≥ 1`, `f_i/T ≤ t_i < 1/2`, `0 ≤ ε ≤ 2^-260`) and every
perturbation profile `0 ≤ d_w ≤ dm_w/dD` at the four vertices, the support row
`rowValue` of the facet at the vertex is strictly positive. The proof
instantiates the abstract row `RowChecker.Row` with the computed
integers (`geo_row_identity`: `dx² dh · rowValue = RowChecker.rowCorr + pert`)
and closes with the `RowChecker.theoremA` and the box
lemmas, so the abstract rows ARE the geometry rows here.

`checkRange_sound` lifts this to a range of facets of the table. Nothing in
this module refers to the specific fixed geometry; `CertTable` binds the table
to `formRun 1`, and `FixedSupportAssembly` to the inherited Lean output.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionG.RowChecker (Row rowCorr mval term term_of_nonneg term_of_neg
  rowCorr_ge_mval rowCorr_ge_term theoremA bBE div_le_self_core box_unit guard_unit)

/-! ### Signed natural pairs -/

/-- The integer `p - n`. -/
structure SP where
  p : Nat
  n : Nat
  deriving Repr, DecidableEq

def SP.val (a : SP) : Int := (a.p:Int)-(a.n:Int)
def SP.add (a b : SP) : SP := ⟨a.p+b.p,a.n+b.n⟩
def SP.sub (a b : SP) : SP := ⟨a.p+b.n,a.n+b.p⟩
def SP.mul (a b : SP) : SP := ⟨a.p*b.p+a.n*b.n,a.p*b.n+a.n*b.p⟩
def SP.isPos (a : SP) : Bool := Nat.blt a.n a.p
def SP.isNeg (a : SP) : Bool := Nat.blt a.p a.n
def SP.isNonneg (a : SP) : Bool := Nat.ble a.n a.p
def SP.min0 (a : SP) : SP := if Nat.ble a.n a.p then ⟨0,0⟩ else a
def SP.absN (a : SP) : Nat := if Nat.ble a.n a.p then a.p-a.n else a.n-a.p

theorem SP.val_add (a b : SP) : (a.add b).val=a.val+b.val := by
  unfold SP.add SP.val; push_cast; omega
theorem SP.val_sub (a b : SP) : (a.sub b).val=a.val-b.val := by
  unfold SP.sub SP.val; push_cast; omega
theorem SP.val_mul (a b : SP) : (a.mul b).val=a.val*b.val := by
  unfold SP.mul SP.val; push_cast
  generalize (a.p:Int)=w; generalize (a.n:Int)=x; generalize (b.p:Int)=y; generalize (b.n:Int)=z
  grind
theorem SP.isPos_iff (a : SP) (h : a.isPos=true) : 0<a.val := by
  unfold SP.isPos at h; unfold SP.val; have := Nat.blt_eq.mp h; omega
theorem SP.isNeg_iff (a : SP) (h : a.isNeg=true) : a.val<0 := by
  unfold SP.isNeg at h; unfold SP.val; have := Nat.blt_eq.mp h; omega
theorem SP.isNonneg_iff (a : SP) (h : a.isNonneg=true) : 0≤a.val := by
  unfold SP.isNonneg at h; unfold SP.val; have := Nat.le_of_ble_eq_true h; omega
theorem SP.val_min0 (a : SP) : a.min0.val=min 0 a.val := by
  unfold SP.min0 SP.val
  by_cases h : a.n≤a.p
  · have hb : Nat.ble a.n a.p=true := Nat.ble_eq.mpr h
    simp only [hb,↓reduceIte]; omega
  · have hb : Nat.ble a.n a.p=false := by
      cases e : Nat.ble a.n a.p
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    simp only [hb,Bool.false_eq_true,↓reduceIte]; omega
theorem SP.absN_val (a : SP) : (a.absN:Int)=a.val.natAbs := by
  unfold SP.absN SP.val
  by_cases h : a.n≤a.p
  · have hb : Nat.ble a.n a.p=true := Nat.ble_eq.mpr h
    simp only [hb,↓reduceIte]; omega
  · have hb : Nat.ble a.n a.p=false := by
      cases e : Nat.ble a.n a.p
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    simp only [hb,Bool.false_eq_true,↓reduceIte]; omega

/-! ### Certificate records and the checker -/

/-- A table vertex (all fields integer-scaled; see `VRec.pt`). -/
structure VRec where
  x : SP
  y : SP
  h0 : SP
  g : SP
  b0 : SP
  b1 : SP
  b2 : SP
  dm : Nat
  deriving Repr, DecidableEq

/-- Global scalings and constants: `x = X/dx`, heights `H/dh`, `d ≤ DM/dD`,
`M = 2^1027 dD`, baseline lower constants `f_i = fn_i/fd_i`. -/
structure CGlob where
  dx : Nat
  dh : Nat
  dD : Nat
  M : Nat
  f0n : Nat
  f0d : Nat
  f1n : Nat
  f1d : Nat
  f2n : Nat
  f2d : Nat
  deriving Repr

/-- Per-facet precomputation. -/
structure FPre where
  a : VRec
  b : VRec
  c : VRec
  ux : SP
  uy : SP
  vx : SP
  vy : SP
  det : SP
  detAbs : Nat
  act : Bool
  ph0 : SP
  qh0 : SP
  pg : SP
  qg : SP
  pb0 : SP
  qb0 : SP
  pb1 : SP
  qb1 : SP
  pb2 : SP
  qb2 : SP

def pcoef (vy uy jb ja jc : SP) : SP := (vy.mul (jb.sub ja)).sub (uy.mul (jc.sub ja))
def qcoef (ux vx jb ja jc : SP) : SP := (ux.mul (jc.sub ja)).sub (vx.mul (jb.sub ja))

def mkPre (a b c : VRec) : FPre :=
  let ux := b.x.sub a.x
  let uy := b.y.sub a.y
  let vx := c.x.sub a.x
  let vy := c.y.sub a.y
  let det := (ux.mul vy).sub (uy.mul vx)
  ⟨a,b,c,ux,uy,vx,vy,det,det.absN,!(Nat.beq a.dm 0 && Nat.beq b.dm 0 && Nat.beq c.dm 0),
   pcoef vy uy b.h0 a.h0 c.h0,qcoef ux vx b.h0 a.h0 c.h0,
   pcoef vy uy b.g a.g c.g,qcoef ux vx b.g a.g c.g,
   pcoef vy uy b.b0 a.b0 c.b0,qcoef ux vx b.b0 a.b0 c.b0,
   pcoef vy uy b.b1 a.b1 c.b1,qcoef ux vx b.b1 a.b1 c.b1,
   pcoef vy uy b.b2 a.b2 c.b2,qcoef ux vx b.b2 a.b2 c.b2⟩

/-- One integer row coefficient. -/
def comp (det wx wy p q jv ja : SP) : SP := ((wx.mul p).add (wy.mul q)).sub (det.mul (jv.sub ja))

structure Comps where
  ch0 : SP
  cg : SP
  cb0 : SP
  cb1 : SP
  cb2 : SP

def compsOf (fp : FPre) (v : VRec) : Comps :=
  let wx := v.x.sub fp.a.x
  let wy := v.y.sub fp.a.y
  ⟨comp fp.det wx wy fp.ph0 fp.qh0 v.h0 fp.a.h0,comp fp.det wx wy fp.pg fp.qg v.g fp.a.g,
   comp fp.det wx wy fp.pb0 fp.qb0 v.b0 fp.a.b0,comp fp.det wx wy fp.pb1 fp.qb1 v.b1 fp.a.b1,
   comp fp.det wx wy fp.pb2 fp.qb2 v.b2 fp.a.b2⟩

def lbOf (fp : FPre) (v : VRec) : SP :=
  ((v.x.sub fp.a.x).mul fp.vy).sub ((v.y.sub fp.a.y).mul fp.vx)
def lcOf (fp : FPre) (v : VRec) : SP :=
  (fp.ux.mul (v.y.sub fp.a.y)).sub (fp.uy.mul (v.x.sub fp.a.x))
def laOf (fp : FPre) (v : VRec) : SP := (fp.det.sub (lbOf fp v)).sub (lcOf fp v)

/-- Sensitivity `Σ |λ_w| dm_w` (only the vertex term when no facet corner is active). -/
def sensOf (fp : FPre) (v : VRec) : Nat :=
  if fp.act then
    (laOf fp v).absN*fp.a.dm+(lbOf fp v).absN*fp.b.dm+(lcOf fp v).absN*fp.c.dm+fp.detAbs*v.dm
  else fp.detAbs*v.dm

def okPos (M R : Nat) (c : SP) : Bool := c.isPos && Nat.ble (R+M*c.n) (M*c.p)
def okNeg (M R : Nat) (c : SP) : Bool := c.isNeg && Nat.ble (2*R+M*c.p) (M*c.n)
def okF (M R : Nat) (c : SP) (fn fd : Nat) : Bool :=
  c.isPos && Nat.ble (R*fd+M*fn*c.n) (M*fn*c.p)

def mOf (k : Comps) : SP := (((k.ch0.add k.cg.min0).add k.cb0.min0).add k.cb1.min0).add k.cb2.min0

/-- The box case analysis with the sensitivity bound (Lemmas 2 and 5 jointly). -/
def caseCheck (G : CGlob) (k : Comps) (R : Nat) : Bool :=
  (mOf k).isNonneg &&
    (okPos G.M R (mOf k) || okPos G.M R k.cg ||
     okNeg G.M R k.cb0 || okNeg G.M R k.cb1 || okNeg G.M R k.cb2 ||
     okF G.M R k.cb0 G.f0n G.f0d || okF G.M R k.cb1 G.f1n G.f1d || okF G.M R k.cb2 G.f2n G.f2d)

def rowCheck (G : CGlob) (fp : FPre) (v : VRec) : Bool :=
  caseCheck G (compsOf fp v) (G.dh*sensOf fp v)

/-- All table vertices except the facet's own three corners. -/
def facetRows (G : CGlob) (fp : FPre) (ia ib ic : Nat) : Nat → List VRec → Bool
  | _,[] => true
  | j,v::vs => ((Nat.beq j ia || Nat.beq j ib || Nat.beq j ic) || rowCheck G fp v) &&
      facetRows G fp ia ib ic (j+1) vs

def facetOK (G : CGlob) (vt : List VRec) (t : Nat×Nat×Nat) : Bool :=
  match vt[t.1]?,vt[t.2.1]?,vt[t.2.2]? with
  | some a,some b,some c => facetRows G (mkPre a b c) t.1 t.2.1 t.2.2 0 vt
  | _,_,_ => false

/-- The facets `lo, …, lo+len-1` of the facet table. -/
def checkRange (G : CGlob) (vt : List VRec) (ft : List (Nat×Nat×Nat)) (lo len : Nat) : Bool :=
  ((ft.drop lo).take len).all (facetOK G vt)

/-- One extra point (the comparison apex) against a range of facets. -/
def apexOK (G : CGlob) (vt : List VRec) (A : VRec) (t : Nat×Nat×Nat) : Bool :=
  match vt[t.1]?,vt[t.2.1]?,vt[t.2.2]? with
  | some a,some b,some c => rowCheck G (mkPre a b c) A
  | _,_,_ => false

/-! ### Semantics -/

/-- The point denoted by a table vertex at a box point, with profile value `d`. -/
def VRec.pt (G : CGlob) (v : VRec) (t3 t0 t1 t2 eps d : Rat) : RPt Rat :=
  ⟨(v.x.val:Rat)*(1/(G.dx:Rat)),(v.y.val:Rat)*(1/(G.dx:Rat)),
   ((v.h0.val:Rat)+t3*v.g.val+t0*v.b0.val+t1*v.b1.val+t2*v.b2.val)*(1/(G.dh:Rat))+
     ((t3/power 768)*eps)*d⟩

/-- Admissible profile value at a table vertex. -/
def DOk (G : CGlob) (v : VRec) (d : Rat) : Prop := 0≤d ∧ d*G.dD≤v.dm

/-- The abstract row carried by a facet/vertex pair. -/
def geoRow (fp : FPre) (v : VRec) : Row :=
  let k := compsOf fp v
  ⟨k.ch0.val,k.cb0.val,k.cb1.val,k.cb2.val,k.cg.val,(sensOf fp v:Int)⟩

/-- The row of the reference facet `(a,b,c)` at `p`, as an affine function. -/
theorem rowValue_expand (ax ay ah bx by' bh cx cy ch px py ph : Rat) :
    rowValue ⟨⟨ax,ay,ah⟩,⟨bx,by',bh⟩,⟨cx,cy,ch⟩⟩ px py ph=
      ((px-ax)*(cy-ay)-(py-ay)*(cx-ax))*(bh-ah)+((bx-ax)*(py-ay)-(by'-ay)*(px-ax))*(ch-ah)-
        ((bx-ax)*(cy-ay)-(by'-ay)*(cx-ax))*(ph-ah) := by
  unfold rowValue
  grind

/-- Integer identity behind `comp`. -/
theorem comp_identity (ux uy vx vy wx wy jb ja jc jv : Int) :
    (wx*(vy*(jb-ja)-uy*(jc-ja))+wy*(ux*(jc-ja)-vx*(jb-ja)))-(ux*vy-uy*vx)*(jv-ja)=
      (wx*vy-wy*vx)*(jb-ja)+(ux*wy-uy*wx)*(jc-ja)-(ux*vy-uy*vx)*(jv-ja) := by
  grind

theorem comp_val (a b c v : VRec) (jv ja jb jc : SP) (p q : SP)
    (hp : p=pcoef (c.y.sub a.y) (b.y.sub a.y) jb ja jc)
    (hq : q=qcoef (b.x.sub a.x) (c.x.sub a.x) jb ja jc) :
    (comp (((b.x.sub a.x).mul (c.y.sub a.y)).sub ((b.y.sub a.y).mul (c.x.sub a.x)))
      (v.x.sub a.x) (v.y.sub a.y) p q jv ja).val=
      (lbOf (mkPre a b c) v).val*(jb.val-ja.val)+(lcOf (mkPre a b c) v).val*(jc.val-ja.val)-
        (((b.x.sub a.x).mul (c.y.sub a.y)).sub ((b.y.sub a.y).mul (c.x.sub a.x))).val*(jv.val-ja.val) := by
  subst hp hq
  simp only [comp,pcoef,qcoef,lbOf,lcOf,mkPre,SP.val_add,SP.val_sub,SP.val_mul]
  exact comp_identity _ _ _ _ _ _ _ _ _ _

/-- Pure algebra: clearing the footprint and height scalings of a row. -/
theorem row_scaling (k kh dx dh : Rat) (hk : k*dx=1) (hkh : kh*dh=1)
    (Xa Ya Xb Yb Xc Yc Xv Yv Ha Hb Hc Hv q da db dc dv : Rat) :
    rowValue ⟨⟨Xa*k,Ya*k,Ha*kh+q*da⟩,⟨Xb*k,Yb*k,Hb*kh+q*db⟩,⟨Xc*k,Yc*k,Hc*kh+q*dc⟩⟩
      (Xv*k) (Yv*k) (Hv*kh+q*dv)*(dx*dx*dh)=
    ((Xv-Xa)*(Yc-Ya)-(Yv-Ya)*(Xc-Xa))*(Hb-Ha)+((Xb-Xa)*(Yv-Ya)-(Yb-Ya)*(Xv-Xa))*(Hc-Ha)-
      ((Xb-Xa)*(Yc-Ya)-(Yb-Ya)*(Xc-Xa))*(Hv-Ha)+
    dh*q*(((Xv-Xa)*(Yc-Ya)-(Yv-Ya)*(Xc-Xa))*(db-da)+((Xb-Xa)*(Yv-Ya)-(Yb-Ya)*(Xv-Xa))*(dc-da)-
      ((Xb-Xa)*(Yc-Ya)-(Yb-Ya)*(Xc-Xa))*(dv-da)) := by
  rw [rowValue_expand]
  have e1 : ∀ A B C D : Rat, (A*k-B*k)*(C*k-D*k)=(A-B)*(C-D)*(k*k) := by intros; grind
  generalize hL : (Xv-Xa)*(Yc-Ya)-(Yv-Ya)*(Xc-Xa) = L
  generalize hM : (Xb-Xa)*(Yv-Ya)-(Yb-Ya)*(Xv-Xa) = M
  generalize hD : (Xb-Xa)*(Yc-Ya)-(Yb-Ya)*(Xc-Xa) = D
  have hL' : (Xv*k-Xa*k)*(Yc*k-Ya*k)-(Yv*k-Ya*k)*(Xc*k-Xa*k)=L*(k*k) := by rw [e1,e1,← hL]; grind
  have hM' : (Xb*k-Xa*k)*(Yv*k-Ya*k)-(Yb*k-Ya*k)*(Xv*k-Xa*k)=M*(k*k) := by rw [e1,e1,← hM]; grind
  have hD' : (Xb*k-Xa*k)*(Yc*k-Ya*k)-(Yb*k-Ya*k)*(Xc*k-Xa*k)=D*(k*k) := by rw [e1,e1,← hD]; grind
  rw [hL',hM',hD']
  have hk2 : (k*k)*(dx*dx)=1 := by
    have : (k*k)*(dx*dx)=(k*dx)*(k*dx) := by grind
    rw [this,hk]; exact Rat.mul_one 1
  generalize k*k = K at hk2 ⊢
  generalize dx*dx = DX at hk2 ⊢
  grind

theorem cast_val_sub (a b : SP) : (((a.sub b).val:Int):Rat)=(a.val:Rat)-(b.val:Rat) := by
  rw [SP.val_sub]; push_cast; rfl
theorem cast_val_mul (a b : SP) : (((a.mul b).val:Int):Rat)=(a.val:Rat)*(b.val:Rat) := by
  rw [SP.val_mul]; push_cast; rfl

/-- The abstract row IS the integer-scaled geometry row:
`dx² dh · rowValue = RowChecker.rowCorr (geoRow …) t0 t1 t2 t3 + dh ρ ε Π`. -/
theorem geo_row_identity (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (a b c v : VRec)
    (t3 t0 t1 t2 eps da db dc dv : Rat) :
    rowValue ⟨a.pt G t3 t0 t1 t2 eps da,b.pt G t3 t0 t1 t2 eps db,c.pt G t3 t0 t1 t2 eps dc⟩
      (v.pt G t3 t0 t1 t2 eps dv).x (v.pt G t3 t0 t1 t2 eps dv).y (v.pt G t3 t0 t1 t2 eps dv).z*
      ((G.dx:Rat)*G.dx*G.dh)=
    rowCorr (geoRow (mkPre a b c) v) t0 t1 t2 t3+
      (G.dh:Rat)*((t3/power 768)*eps)*
        (((laOf (mkPre a b c) v).val:Rat)*da+((lbOf (mkPre a b c) v).val:Rat)*db+
          ((lcOf (mkPre a b c) v).val:Rat)*dc-(((mkPre a b c).det.val:Int):Rat)*dv) := by
  have hdx0 : (0:Rat)<G.dx := by exact_mod_cast hdx
  have hdh0 : (0:Rat)<G.dh := by exact_mod_cast hdh
  have hdx' : (G.dx:Rat)≠0 := Rat.ne_of_gt hdx0
  have hdh' : (G.dh:Rat)≠0 := Rat.ne_of_gt hdh0
  have hk : (1/(G.dx:Rat))*G.dx=1 := by grind
  have hkh : (1/(G.dh:Rat))*G.dh=1 := by grind
  unfold VRec.pt
  dsimp only
  rw [row_scaling _ _ _ _ hk hkh]
  -- the computed integers
  have hc : ∀ (jv ja jb jc : SP) (p q : SP),
      p=pcoef (c.y.sub a.y) (b.y.sub a.y) jb ja jc → q=qcoef (b.x.sub a.x) (c.x.sub a.x) jb ja jc →
      (((comp (mkPre a b c).det (v.x.sub a.x) (v.y.sub a.y) p q jv ja).val:Int):Rat)=
        ((lbOf (mkPre a b c) v).val:Rat)*((jb.val:Rat)-ja.val)+
        ((lcOf (mkPre a b c) v).val:Rat)*((jc.val:Rat)-ja.val)-
        (((mkPre a b c).det.val:Int):Rat)*((jv.val:Rat)-ja.val) := by
    intro jv ja jb jc p q hp hq
    have h := comp_val a b c v jv ja jb jc p q hp hq
    have hdet : (mkPre a b c).det=((b.x.sub a.x).mul (c.y.sub a.y)).sub ((b.y.sub a.y).mul (c.x.sub a.x)) := rfl
    rw [hdet, h]; push_cast; rfl
  have hlb : ((lbOf (mkPre a b c) v).val:Rat)=
      ((v.x.val:Rat)-a.x.val)*((c.y.val:Rat)-a.y.val)-((v.y.val:Rat)-a.y.val)*((c.x.val:Rat)-a.x.val) := by
    simp only [lbOf,mkPre,cast_val_sub,cast_val_mul]
  have hlc : ((lcOf (mkPre a b c) v).val:Rat)=
      ((b.x.val:Rat)-a.x.val)*((v.y.val:Rat)-a.y.val)-((b.y.val:Rat)-a.y.val)*((v.x.val:Rat)-a.x.val) := by
    simp only [lcOf,mkPre,cast_val_sub,cast_val_mul]
  have hdt : (((mkPre a b c).det.val:Int):Rat)=
      ((b.x.val:Rat)-a.x.val)*((c.y.val:Rat)-a.y.val)-((b.y.val:Rat)-a.y.val)*((c.x.val:Rat)-a.x.val) := by
    simp only [mkPre,cast_val_sub,cast_val_mul]
  have hla : ((laOf (mkPre a b c) v).val:Rat)=(((mkPre a b c).det.val:Int):Rat)-
      ((lbOf (mkPre a b c) v).val:Rat)-((lcOf (mkPre a b c) v).val:Rat) := by
    simp only [laOf,cast_val_sub]
  have e0 := hc v.h0 a.h0 b.h0 c.h0 _ _ rfl rfl
  have e1 := hc v.g a.g b.g c.g _ _ rfl rfl
  have e2 := hc v.b0 a.b0 b.b0 c.b0 _ _ rfl rfl
  have e3 := hc v.b1 a.b1 b.b1 c.b1 _ _ rfl rfl
  have e4 := hc v.b2 a.b2 b.b2 c.b2 _ _ rfl rfl
  unfold rowCorr geoRow compsOf
  dsimp only [mkPre] at *
  rw [e0,e1,e2,e3,e4,hla]
  rw [hlb,hlc,hdt]
  generalize ((v.x.val:Int):Rat) = Xv at *
  generalize ((v.y.val:Int):Rat) = Yv at *
  generalize ((a.x.val:Int):Rat) = Xa at *
  generalize ((a.y.val:Int):Rat) = Ya at *
  generalize ((b.x.val:Int):Rat) = Xb at *
  generalize ((b.y.val:Int):Rat) = Yb at *
  generalize ((c.x.val:Int):Rat) = Xc at *
  generalize ((c.y.val:Int):Rat) = Yc at *
  generalize (Xv-Xa)*(Yc-Ya)-(Yv-Ya)*(Xc-Xa) = L
  generalize (Xb-Xa)*(Yv-Ya)-(Yb-Ya)*(Xv-Xa) = M
  generalize (Xb-Xa)*(Yc-Ya)-(Yb-Ya)*(Xc-Xa) = D
  grind

/-- Bool-to-arithmetic for the three threshold forms. -/
theorem okPos_sound (M R : Nat) (c : SP) (h : okPos M R c=true) :
    0<c.val ∧ (R:Int)≤(M:Int)*c.val := by
  unfold okPos at h
  simp only [Bool.and_eq_true] at h
  refine ⟨SP.isPos_iff c h.1,?_⟩
  have h2 := Nat.le_of_ble_eq_true h.2
  have h3 : ((R+M*c.n:Nat):Int)≤((M*c.p:Nat):Int) := by exact_mod_cast h2
  push_cast at h3
  unfold SP.val
  rw [Int.mul_sub]
  omega

theorem okNeg_sound (M R : Nat) (c : SP) (h : okNeg M R c=true) :
    c.val<0 ∧ 2*(R:Int)≤(M:Int)*(-c.val) := by
  unfold okNeg at h
  simp only [Bool.and_eq_true] at h
  refine ⟨SP.isNeg_iff c h.1,?_⟩
  have h2 := Nat.le_of_ble_eq_true h.2
  have h3 : ((2*R+M*c.p:Nat):Int)≤((M*c.n:Nat):Int) := by exact_mod_cast h2
  push_cast at h3
  unfold SP.val
  rw [Int.neg_sub,Int.mul_sub]
  omega

theorem okF_sound (M R : Nat) (c : SP) (fn fd : Nat) (h : okF M R c fn fd=true) :
    0<c.val ∧ (R:Int)*fd≤(M:Int)*fn*c.val := by
  unfold okF at h
  simp only [Bool.and_eq_true] at h
  refine ⟨SP.isPos_iff c h.1,?_⟩
  have h2 := Nat.le_of_ble_eq_true h.2
  have h3 : ((R*fd+M*fn*c.n:Nat):Int)≤((M*fn*c.p:Nat):Int) := by exact_mod_cast h2
  push_cast at h3
  unfold SP.val
  rw [Int.mul_sub]
  omega

/-- The box case analysis (Corollary 3) for one accepted row. -/
theorem caseCheck_sound (G : CGlob) (k : Comps) (R : Nat) (s : Int)
    (hok : caseCheck G k R=true)
    (hf0 : 0<G.f0n) (hf0d : 0<G.f0d) (hf1 : 0<G.f1n) (hf1d : 0<G.f1d)
    (hf2 : 0<G.f2n) (hf2d : 0<G.f2d)
    (T t0 t1 t2 : Rat) (hT : 1≤T)
    (h0lo : (G.f0n:Rat)/G.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (G.f1n:Rat)/G.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (G.f2n:Rat)/G.f2d/T≤t2) (h2hi : t2<1/2) :
    ∃ K : Rat, 0<K ∧ K/T≤rowCorr ⟨k.ch0.val,k.cb0.val,k.cb1.val,k.cb2.val,k.cg.val,s⟩ t0 t1 t2 (1/T) ∧
      (R:Rat)≤(G.M:Rat)*K := by
  let r : Row := ⟨k.ch0.val,k.cb0.val,k.cb1.val,k.cb2.val,k.cg.val,s⟩
  have hTp : 0<T := by grind
  have pos : ∀ n d : Nat, 0<n → 0<d → (0:Rat)<(n:Rat)/d := by
    intro n d hn hd
    have h1 : (0:Rat)<(n:Rat) := by exact_mod_cast hn
    have h2 : (0:Rat)<(d:Rat) := by exact_mod_cast hd
    have h3 := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive _ h2
    have h4 : (n:Rat)/d=(n:Rat)*(1/d) := by grind
    rw [h4]; exact Rat.mul_pos h1 h3
  obtain ⟨b0,u0⟩ := box_unit T _ t0 hT (pos _ _ hf0 hf0d) h0lo h0hi
  obtain ⟨b1,u1⟩ := box_unit T _ t1 hT (pos _ _ hf1 hf1d) h1lo h1hi
  obtain ⟨b2,u2⟩ := box_unit T _ t2 hT (pos _ _ hf2 hf2d) h2lo h2hi
  obtain ⟨p3,u3⟩ := guard_unit T (1/T) hT rfl
  have b3 : 0≤1/T := Rat.le_of_lt p3
  unfold caseCheck at hok
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hok
  obtain ⟨hm,hcase⟩ := hok
  have hmv : (mOf k).val=mval r := by
    simp only [mOf,SP.val_add,SP.val_min0,mval,r]
    omega
  have hm0 : 0≤mval r := by rw [← hmv]; exact SP.isNonneg_iff _ hm
  have hmR : 0≤((mval r:Int):Rat) := by exact_mod_cast hm0
  have hge := rowCorr_ge_mval r t0 t1 t2 (1/T) b0 u0 b1 u1 b2 u2 b3 u3
  obtain ⟨g0,g1,g2,g3⟩ := rowCorr_ge_term r t0 t1 t2 (1/T) hmR b0 u0 b1 u1 b2 u2 b3 u3
  have castM : ∀ x y : Int, x≤y → (x:Rat)≤(y:Rat) := fun x y h => by exact_mod_cast h
  -- negative baseline coefficient
  have caseC : ∀ (cc : SP) (t : Rat), t<1/2 → term cc.val t≤rowCorr r t0 t1 t2 (1/T) →
      okNeg G.M R cc=true →
      ∃ K : Rat, 0<K ∧ K/T≤rowCorr r t0 t1 t2 (1/T) ∧ (R:Rat)≤(G.M:Rat)*K := by
    intro cc t ht hterm hneg
    obtain ⟨hc,hR⟩ := okNeg_sound _ _ _ hneg
    have hcR : (cc.val:Rat)<0 := by exact_mod_cast hc
    refine ⟨-(cc.val:Rat)/2,by grind,?_,?_⟩
    · rw [term_of_neg _ _ hc] at hterm
      have hm : (-(cc.val:Rat))*(1/2)≤(-(cc.val:Rat))*(1-t) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      exact Rat.le_trans (div_le_self_core _ T (by grind) hT) (by grind)
    · have := castM _ _ hR
      push_cast at this
      grind
  -- positive baseline coefficient
  have caseD : ∀ (cc : SP) (t : Rat) (fn fd : Nat), 0<fn → 0<fd → (fn:Rat)/fd/T≤t →
      term cc.val t≤rowCorr r t0 t1 t2 (1/T) → okF G.M R cc fn fd=true →
      ∃ K : Rat, 0<K ∧ K/T≤rowCorr r t0 t1 t2 (1/T) ∧ (R:Rat)≤(G.M:Rat)*K := by
    intro cc t fn fd hfn hfd hlo hterm hF
    obtain ⟨hc,hR⟩ := okF_sound _ _ _ _ _ hF
    have hcR : (0:Rat)<(cc.val:Rat) := by exact_mod_cast hc
    have hq := pos fn fd hfn hfd
    have hfdR : (0:Rat)<(fd:Rat) := by exact_mod_cast hfd
    refine ⟨(cc.val:Rat)*((fn:Rat)/fd),Rat.mul_pos hcR hq,?_,?_⟩
    · rw [term_of_nonneg _ _ (Int.le_of_lt hc)] at hterm
      have hm : (cc.val:Rat)*((fn:Rat)/fd/T)≤(cc.val:Rat)*t :=
        Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt hcR)
      have he : (cc.val:Rat)*((fn:Rat)/fd)/T=(cc.val:Rat)*((fn:Rat)/fd/T) := by grind
      rw [he]; exact Rat.le_trans hm hterm
    · have h1 := castM _ _ hR
      push_cast at h1
      have hfd' : (fd:Rat)≠0 := Rat.ne_of_gt hfdR
      have key : (G.M:Rat)*((cc.val:Rat)*((fn:Rat)/fd))*fd=(G.M:Rat)*fn*cc.val := by grind
      have h2 : (R:Rat)*fd≤(G.M:Rat)*((cc.val:Rat)*((fn:Rat)/fd))*fd := by rw [key]; exact h1
      generalize (G.M:Rat)*((cc.val:Rat)*((fn:Rat)/fd)) = Z at h2 ⊢
      by_cases hlt : Z<(R:Rat)
      · have := Rat.mul_lt_mul_of_pos_right hlt hfdR
        grind
      · grind
  rcases hcase with ((((((hA|hB)|hC0)|hC1)|hC2)|hD0)|hD1)|hD2
  · obtain ⟨h1,h2⟩ := okPos_sound _ _ _ hA
    rw [hmv] at h1 h2
    have h1R : (0:Rat)<((mval r:Int):Rat) := by exact_mod_cast h1
    refine ⟨((mval r:Int):Rat),h1R,Rat.le_trans (div_le_self_core _ T hmR hT) hge,?_⟩
    have := castM _ _ h2
    push_cast at this
    exact this
  · obtain ⟨h1,h2⟩ := okPos_sound _ _ _ hB
    have h1R : (0:Rat)<(k.cg.val:Rat) := by exact_mod_cast h1
    refine ⟨(k.cg.val:Rat),h1R,?_,?_⟩
    · have ht := term_of_nonneg r.c3 (1/T) (Int.le_of_lt h1)
      have hdiv : (k.cg.val:Rat)/T=(r.c3:Rat)*(1/T) := by
        show (k.cg.val:Rat)/T=(k.cg.val:Rat)*(1/T)
        grind
      rw [hdiv,← ht]; exact g3
    · have := castM _ _ h2
      push_cast at this
      exact this
  · exact caseC k.cb0 t0 h0hi g0 hC0
  · exact caseC k.cb1 t1 h1hi g1 hC1
  · exact caseC k.cb2 t2 h2hi g2 hC2
  · exact caseD k.cb0 t0 G.f0n G.f0d hf0 hf0d h0lo g0 hD0
  · exact caseD k.cb1 t1 G.f1n G.f1d hf1 hf1d h1lo g1 hD1
  · exact caseD k.cb2 t2 G.f2n G.f2d hf2 hf2d h2lo g2 hD2

/-- One weighted profile term is bounded below by its sensitivity share. -/
theorem weight_lower (L : Int) (d DM dD : Rat) (hdD : 0<dD) (hd0 : 0≤d) (hd1 : d*dD≤DM) :
    -(((L.natAbs:Nat):Rat)*DM)/dD≤(L:Rat)*d := by
  have hDM : 0≤DM := Rat.le_trans (Rat.mul_nonneg hd0 (Rat.le_of_lt hdD)) hd1
  have hdle : d≤DM/dD := by
    have hne : dD≠0 := Rat.ne_of_gt hdD
    have : d=d*dD/dD := by grind
    rw [this]
    have hv : 0<1/dD := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive dD hdD
    have h1 := Rat.mul_le_mul_of_nonneg_right hd1 (Rat.le_of_lt hv)
    grind
  by_cases hL : 0≤L
  · have h1 : (0:Rat)≤(L:Rat)*d := Rat.mul_nonneg (by exact_mod_cast hL) hd0
    have h2 : 0≤((L.natAbs:Nat):Rat)*DM := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) hDM
    have hv : 0<1/dD := ConvexUnfolding.SectionC.CircuitBounds.inverse_positive dD hdD
    have h3 : 0≤(((L.natAbs:Nat):Rat)*DM)*(1/dD) := Rat.mul_nonneg h2 (Rat.le_of_lt hv)
    grind
  · have hLn : L<0 := by omega
    have habs : ((L.natAbs:Nat):Rat)=-(L:Rat) := by
      have : ((L.natAbs:Nat):Int)=-L := by omega
      have h : (((L.natAbs:Nat):Int):Rat)=((-L:Int):Rat) := congrArg (fun z : Int => (z:Rat)) this
      push_cast at h
      exact h
    rw [habs]
    have hpos : (0:Rat)≤-(L:Rat) := by
      have : (L:Rat)<0 := by exact_mod_cast hLn
      grind
    have := Rat.mul_le_mul_of_nonneg_left hdle hpos
    grind

/-- Row-level soundness: an accepted facet/vertex pair has a strictly positive
support row for every box point and every admissible perturbation profile. -/
theorem rowCheck_sound (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (hdD : 0<G.dD)
    (hM : (G.M:Rat)=power 259*power 768*G.dD)
    (hf0 : 0<G.f0n) (hf0d : 0<G.f0d) (hf1 : 0<G.f1n) (hf1d : 0<G.f1d)
    (hf2 : 0<G.f2n) (hf2d : 0<G.f2d)
    (a b c v : VRec) (hok : rowCheck G (mkPre a b c) v=true)
    (T t0 t1 t2 eps : Rat) (hT : 1≤T)
    (h0lo : (G.f0n:Rat)/G.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (G.f1n:Rat)/G.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (G.f2n:Rat)/G.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260)
    (da db dc dv : Rat) (hda : DOk G a da) (hdb : DOk G b db) (hdc : DOk G c dc) (hdv : DOk G v dv) :
    0<rowValue ⟨a.pt G (1/T) t0 t1 t2 eps da,b.pt G (1/T) t0 t1 t2 eps db,c.pt G (1/T) t0 t1 t2 eps dc⟩
      (v.pt G (1/T) t0 t1 t2 eps dv).x (v.pt G (1/T) t0 t1 t2 eps dv).y
      (v.pt G (1/T) t0 t1 t2 eps dv).z := by
  have hTp : 0<T := by grind
  have hid := geo_row_identity G hdx hdh a b c v (1/T) t0 t1 t2 eps da db dc dv
  let fp := mkPre a b c
  let S := sensOf fp v
  obtain ⟨K,hK,hcorr,hRK⟩ := caseCheck_sound G (compsOf fp v) (G.dh*S) (S:Int) hok
    hf0 hf0d hf1 hf1d hf2 hf2d T t0 t1 t2 hT h0lo h0hi h1lo h1hi h2lo h2hi
  have hdDR : (0:Rat)<(G.dD:Rat) := by exact_mod_cast hdD
  have hdhR : (0:Rat)<(G.dh:Rat) := by exact_mod_cast hdh
  have hdxR : (0:Rat)<(G.dx:Rat) := by exact_mod_cast hdx
  -- the profile term
  let Pi : Rat := ((laOf fp v).val:Rat)*da+((lbOf fp v).val:Rat)*db+((lcOf fp v).val:Rat)*dc-
    ((fp.det.val:Int):Rat)*dv
  have hPi : -((S:Rat)/G.dD)≤Pi := by
    have wv := weight_lower (-fp.det.val) dv v.dm G.dD hdDR hdv.1 hdv.2
    have hdetabs : fp.detAbs=fp.det.absN := rfl
    have habs : ((((-fp.det.val).natAbs:Nat)):Rat)=(fp.detAbs:Rat) := by
      rw [hdetabs]
      have h1 : ((fp.det.absN:Nat):Int)=fp.det.val.natAbs := SP.absN_val fp.det
      have h2 : (-fp.det.val).natAbs=fp.det.val.natAbs := Int.natAbs_neg _
      rw [h2]
      have h3 : fp.det.absN=fp.det.val.natAbs := by omega
      rw [h3]
    rw [habs] at wv
    push_cast at wv
    by_cases hact : fp.act=true
    · have hS : S=(laOf fp v).absN*fp.a.dm+(lbOf fp v).absN*fp.b.dm+(lcOf fp v).absN*fp.c.dm+
          fp.detAbs*v.dm := by
        show sensOf fp v=_
        simp only [sensOf,hact,↓reduceIte]
      have absC : ∀ x : SP, (((x.val).natAbs:Nat):Rat)=(x.absN:Rat) := by
        intro x
        have h1 : ((x.absN:Nat):Int)=x.val.natAbs := SP.absN_val x
        have h3 : x.absN=x.val.natAbs := by omega
        rw [h3]
      have wa := weight_lower (laOf fp v).val da a.dm G.dD hdDR hda.1 hda.2
      have wb := weight_lower (lbOf fp v).val db b.dm G.dD hdDR hdb.1 hdb.2
      have wc := weight_lower (lcOf fp v).val dc c.dm G.dD hdDR hdc.1 hdc.2
      rw [absC] at wa wb wc
      have hSR : (S:Rat)=((laOf fp v).absN:Rat)*a.dm+((lbOf fp v).absN:Rat)*b.dm+
          ((lcOf fp v).absN:Rat)*c.dm+(fp.detAbs:Rat)*v.dm := by
        rw [hS]; push_cast; rfl
      have hne : (G.dD:Rat)≠0 := Rat.ne_of_gt hdDR
      have hsplit : (S:Rat)/G.dD=((laOf fp v).absN:Rat)*a.dm/G.dD+((lbOf fp v).absN:Rat)*b.dm/G.dD+
          ((lcOf fp v).absN:Rat)*c.dm/G.dD+(fp.detAbs:Rat)*v.dm/G.dD := by
        rw [hSR]; grind
      show _≤((laOf fp v).val:Rat)*da+((lbOf fp v).val:Rat)*db+((lcOf fp v).val:Rat)*dc-
        ((fp.det.val:Int):Rat)*dv
      have hneg : -((fp.det.val:Int):Rat)*dv=(((-fp.det.val):Int):Rat)*dv := by push_cast; grind
      grind
    · have hact' : fp.act=false := by cases h : fp.act <;> simp_all
      have hS : S=fp.detAbs*v.dm := by
        show sensOf fp v=_
        simp only [sensOf,hact',Bool.false_eq_true,↓reduceIte]
      have hz : Nat.beq a.dm 0=true ∧ Nat.beq b.dm 0=true ∧ Nat.beq c.dm 0=true := by
        have : (!(Nat.beq a.dm 0 && Nat.beq b.dm 0 && Nat.beq c.dm 0))=false := hact'
        simp only [Bool.not_eq_false',Bool.and_eq_true] at this
        exact ⟨this.1.1,this.1.2,this.2⟩
      have za : a.dm=0 := Nat.eq_of_beq_eq_true hz.1
      have zb : b.dm=0 := Nat.eq_of_beq_eq_true hz.2.1
      have zc : c.dm=0 := Nat.eq_of_beq_eq_true hz.2.2
      have d0 : ∀ (w : VRec) (d : Rat), w.dm=0 → DOk G w d → d=0 := by
        intro w d hw hd
        have h2 := hd.2
        rw [hw] at h2
        have : d*G.dD≤0 := by simpa using h2
        have h3 : d≤0 := by
          by_cases hn : 0<d
          · have : 0<d*G.dD := Rat.mul_pos hn hdDR
            grind
          · grind
        exact Rat.le_antisymm h3 hd.1
      have ea := d0 a da za hda
      have eb := d0 b db zb hdb
      have ec := d0 c dc zc hdc
      have hSR : (S:Rat)=(fp.detAbs:Rat)*v.dm := by rw [hS]; push_cast; rfl
      show _≤((laOf fp v).val:Rat)*da+((lbOf fp v).val:Rat)*db+((lcOf fp v).val:Rat)*dc-
        ((fp.det.val:Int):Rat)*dv
      rw [ea,eb,ec,hSR]
      have hneg : -((fp.det.val:Int):Rat)*dv=(((-fp.det.val):Int):Rat)*dv := by push_cast; grind
      grind
  -- the perturbation in Theorem A form
  let P : Rat := ((G.dh*S:Nat):Rat)/(power 768*G.dD)
  let pert : Rat := (G.dh:Rat)*((1/T/power 768)*eps)*Pi
  have h768 : 0<power 768 := power_pos 768
  have hW : 0<power 768*(G.dD:Rat) := Rat.mul_pos h768 hdDR
  have hP0 : 0≤P := by
    have : (0:Rat)≤((G.dh*S:Nat):Rat) := by exact_mod_cast Nat.zero_le _
    exact ConvexUnfolding.SectionG.RowChecker.div_nonneg_core _ _ hW this
  have hPB : P≤power 259*K := by
    apply ConvexUnfolding.SectionG.RowChecker.div_le_core _ _ _ _ hW
    rw [hM] at hRK
    grind
  have hpert : -(P*eps/T)≤pert := by
    have hq : 0≤(G.dh:Rat)*((1/T/power 768)*eps) := by
      have : 0≤1/T/power 768 := by
        have h1 : 0≤1/T := Rat.le_of_lt (ConvexUnfolding.SectionC.CircuitBounds.inverse_positive T hTp)
        exact ConvexUnfolding.SectionG.RowChecker.div_nonneg_core _ _ h768 h1
      exact Rat.mul_nonneg (Rat.le_of_lt hdhR) (Rat.mul_nonneg this heps0)
    have hm := Rat.mul_le_mul_of_nonneg_left hPi hq
    have hcastS : ((G.dh*S:Nat):Rat)=(G.dh:Rat)*(S:Rat) := by push_cast; rfl
    have hne1 : power 768≠0 := Rat.ne_of_gt h768
    have hne2 : (G.dD:Rat)≠0 := Rat.ne_of_gt hdDR
    have hne3 : T≠0 := Rat.ne_of_gt hTp
    have key : (G.dh:Rat)*((1/T/power 768)*eps)*(-((S:Rat)/G.dD))=-(P*eps/T) := by
      show _=-(((G.dh*S:Nat):Rat)/(power 768*G.dD)*eps/T)
      rw [hcastS]
      grind
    rw [key] at hm
    exact hm
  have hA := theoremA K T (rowCorr (geoRow fp v) t0 t1 t2 (1/T)) pert P eps (power 259)
    (1/power 260) hK hTp hcorr hpert hP0 hPB heps0 heps1 bBE
  have hpos : 0<rowCorr (geoRow fp v) t0 t1 t2 (1/T)+pert := by
    have := hA.1; have := hA.2; grind
  have hscale : 0<(G.dx:Rat)*G.dx*G.dh := Rat.mul_pos (Rat.mul_pos hdxR hdxR) hdhR
  have hid' : rowValue ⟨a.pt G (1/T) t0 t1 t2 eps da,b.pt G (1/T) t0 t1 t2 eps db,
      c.pt G (1/T) t0 t1 t2 eps dc⟩ (v.pt G (1/T) t0 t1 t2 eps dv).x (v.pt G (1/T) t0 t1 t2 eps dv).y
      (v.pt G (1/T) t0 t1 t2 eps dv).z*((G.dx:Rat)*G.dx*G.dh)=
      rowCorr (geoRow fp v) t0 t1 t2 (1/T)+pert := hid
  generalize rowValue _ _ _ _ = rv at hid' ⊢
  by_cases hn : 0<rv
  · exact hn
  · have h0 : rv≤0 := by grind
    have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hscale)
    grind

/-! ### Lifting to ranges of the facet table -/

theorem facetRows_sound (G : CGlob) (fp : FPre) (ia ib ic : Nat) :
    ∀ (vs : List VRec) (k : Nat), facetRows G fp ia ib ic k vs=true →
      ∀ j v, vs[j]?=some v → k+j≠ia → k+j≠ib → k+j≠ic → rowCheck G fp v=true := by
  intro vs
  induction vs with
  | nil => intro k _ j v hv; simp at hv
  | cons w ws ih =>
    intro k h j v hv h1 h2 h3
    unfold facetRows at h
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hv
      subst hv
      rcases h.1 with ((h|h)|h)|h
      · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      · exact h
    | succ j =>
      simp only [List.getElem?_cons_succ] at hv
      exact ih (k+1) h.2 j v hv (by omega) (by omega) (by omega)

/-- Range-level soundness: every facet of an accepted range has its three table
corners, and every other table vertex passes the row check. -/
theorem checkRange_sound (G : CGlob) (vt : List VRec) (ft : List (Nat×Nat×Nat)) (lo len : Nat)
    (h : checkRange G vt ft lo len=true) (i : Nat) (hi1 : lo≤i) (hi2 : i<lo+len)
    (t : Nat×Nat×Nat) (ht : ft[i]?=some t) :
    ∃ a b c, vt[t.1]?=some a ∧ vt[t.2.1]?=some b ∧ vt[t.2.2]?=some c ∧
      ∀ j v, vt[j]?=some v → j≠t.1 → j≠t.2.1 → j≠t.2.2 → rowCheck G (mkPre a b c) v=true := by
  have hmem : t∈(ft.drop lo).take len := by
    have : ((ft.drop lo).take len)[i-lo]?=some t := by
      rw [List.getElem?_take]
      have hlt : i-lo<len := by omega
      simp only [hlt,↓reduceIte,List.getElem?_drop]
      have : lo+(i-lo)=i := by omega
      rw [this]; exact ht
    exact List.mem_of_getElem? this
  have hf := List.all_eq_true.mp h t hmem
  unfold facetOK at hf
  cases ha : vt[t.1]? with
  | none => rw [ha] at hf; simp at hf
  | some a =>
    cases hb : vt[t.2.1]? with
    | none => rw [ha,hb] at hf; simp at hf
    | some b =>
      cases hc : vt[t.2.2]? with
      | none => rw [ha,hb,hc] at hf; simp at hf
      | some c =>
        rw [ha,hb,hc] at hf
        refine ⟨a,b,c,rfl,rfl,rfl,?_⟩
        intro j v hv h1 h2 h3
        exact facetRows_sound G _ _ _ _ vt 0 hf j v hv (by omega) (by omega) (by omega)

end ConvexUnfolding.SectionH.FixedSupport
