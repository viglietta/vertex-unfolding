import VertexDecision.OrientedSpherePlane
import VertexDecision.OrientedMountPrinted

noncomputable section
namespace VertexDecision.Direction
open Flare Branches
open scoped Classical

variable {V F : Type} {u : F → V → Prop} {a : V → V → Prop}

def Matches (D : Direction u a) (p : V → V3) (f : F) (t : FaceTriple) :=
  ∃ i j k, a i j ∧ u f i ∧ u f j ∧ u f k ∧ k ≠ i ∧ k ≠ j ∧ D.forward f i j ∧
    t.A = p i ∧ t.C = p j ∧ t.P = p k

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    {D : Direction u a} {f : F} {t : FaceTriple} {g : V3 → V2}

theorem Matches.nondegenerate (m : D.Matches p f t) (h : PolyhedralSphere s p u a) :
    t.nondegenerate (s f) := by
  obtain ⟨i,j,k,e,fi,fj,fk,ki,kj,_,ta,tc,tp⟩ := m
  obtain ⟨z,c⟩ := chart h f
  have pos := turn_ne h c.dist e fi fj fk ki kj
  refine ⟨ta.symm ▸ corner h fi,tc.symm ▸ corner h fj,tp.symm ▸ corner h fk,?_⟩
  have eq := FaceTriple.area (z (p i)) (z (p j)) (z (p k))
  have rev : front (z (p i)) (z (p j)) (z (p k)) =
      -Cell.turn (z (p i)) (z (p j)) (z (p k)) := by
    simp only [front,Cell.turn,Plane.det]
    ring
  rw [rev,neg_sq,c.dist _ _ (corner h fj) (corner h fi),
    c.dist _ _ (corner h fi) (corner h fk),c.dist _ _ (corner h fj) (corner h fk)] at eq
  rw [ta,tc,tp]
  exact (sq_pos_of_ne_zero pos).trans_eq eq

theorem Matches.agrees (m : D.Matches p f t) (h : PolyhedralSphere s p u a)
    (rigid : Rigid (s f) g) (positive : t.positive g) : D.Agrees p f g := by
  obtain ⟨i,j,k,e,fi,fj,fk,ki,kj,fw,ta,tc,tp⟩ := m
  have pos := FaceTriple.determinant.mp positive
  rw [ta,tc,tp] at pos
  exact agrees_of_pos h D rigid e fi fj fk ki kj fw pos

omit [Fintype V] [Fintype F] in
theorem Matches.positive (m : D.Matches p f t) (ok : D.Agrees p f g) : t.positive g := by
  obtain ⟨i,j,k,e,fi,fj,fk,ki,kj,fw,ta,tc,tp⟩ := m
  rw [FaceTriple.determinant,ta,tc,tp]
  exact (ok i j k e fi fj fk ki kj).mp fw

theorem select_triple (D : Direction u a) (h : PolyhedralSphere s p u a) (f : F) :
    ∃ t, D.Matches p f t ∧ t.nondegenerate (s f) := by
  obtain ⟨i,fi⟩ := h.occupied f
  obtain ⟨j,e,fj,_,_⟩ := third h fi i
  obtain ⟨k,_,fk,ki,kj⟩ := third h fi j
  have yes : ∃ t, D.Matches p f t := by
    by_cases rev : D.forward f i j
    · exact ⟨⟨p i,p j,p k⟩,i,j,k,e,fi,fj,fk,ki,kj,rev,rfl,rfl,rfl⟩
    have back := h.both _ _ e
    exact ⟨⟨p j,p i,p k⟩,j,i,k,back,fj,fi,fk,kj,ki,(D.reverse back fj fi).mpr rev,rfl,rfl,rfl⟩
  obtain ⟨t,m⟩ := yes
  exact ⟨t,m,m.nondegenerate h⟩

end VertexDecision.Direction

namespace VertexDecision.Cap.Outline
open Flare DiskMap DiskSection Branches
open scoped Classical

variable {V T P B U : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {b : Batch (UnitDisk P sel)} {pos : CoreV V P B sel → V3}
    {M q : ℝ} {rank : UnitDisk P sel → ℝ}

local notation "Core" => L.coreFace special sel order C count pos
local notation "At" => install sel pos b
local notation "Use" => L.shellUses special sel order b.sort C count
local notation "Adj" => L.shellEdge special sel order b.sort C count
local notation "Node" => SurfaceV V P B sel
local notation "Face" => IndexF U P sel

theorem panel_orders (h : b.Valid M q Core (rimPos sel pos) rank) (D : Direction Use Adj) :
    ∃ rev : UnitDisk P sel → Index → Bool,
    ∀ (core : CoreF U P sel → FaceTriple) (f : UnitDisk P sel × Panel) (j : Bool),
      D.Matches At (.inr f) (b.orders core rev (.inr f) j) := by
  let loc : UnitDisk P sel → Pt → Node := onDisk sel b.sort
  let rev := fun d i => if D.forward (.inr (d,side i)) (loc d (band i))
    (loc d (band (next i))) then false else true
  refine ⟨rev,?_⟩
  rintro core ⟨d,c,i⟩ j
  let X := loc d (band i)
  let Y := loc d (band (next i))
  let Z := loc d tip
  let v := if j then next i else i
  let Q := loc d (DiskMap.base (orig v))
  let S : Face := .inr (d,side i)
  let H : Face := .inr (d,cap i)
  have e : Adj X Y := .inr ⟨d,_,_,.inl (.ledge i),rfl,rfl⟩
  have e' : Adj Y X := .inr ⟨d,_,_,.inr (.ledge i),rfl,rfl⟩
  have onFace := L.shell_local special sel order b.sort C count d
  have sx : Use S X := (onFace (side i) (band i)).mpr (.inl rfl)
  have sy : Use S Y := (onFace (side i) (band (next i))).mpr (.inr rfl)
  have hx : Use H X := (onFace (cap i) (band i)).mpr (.inl rfl)
  have hy : Use H Y := (onFace (cap i) (band (next i))).mpr (.inr rfl)
  have sq : Use S Q := by
    apply (onFace (side i) (DiskMap.base (orig v))).mpr
    refine ⟨rfl,?_⟩
    cases j
    · exact .inl rfl
    · exact .inr rfl
  have hz : Use H Z := (onFace (cap i) tip).mpr rfl
  have qx : Q ≠ X := by simp [Q,X,loc,onDisk,DiskMap.base,band,Glue.place]
  have qy : Q ≠ Y := by simp [Q,Y,loc,onDisk,DiskMap.base,band,Glue.place]
  have zx : Z ≠ X := by simp [X,Z,loc,onDisk,band,tip,Glue.place]
  have zy : Z ≠ Y := by simp [Y,Z,loc,onDisk,band,tip,Glue.place]
  have low : b.low d i = At X := rfl
  have high : b.high d i = At Y := rfl
  have foot : (b.chart d).foot v = At Q := by
    rw [show At Q = b.pos d (DiskMap.base (orig v)) from install_local h d _,
      Chart.foot_eq]
    rfl
  have tipPos : b.W d = At Z := rfl
  have opposite := D.opposite (f:=H) (g:=S) (by simp [S,H,cap,side]) e hx hy sx sy
  by_cases f : D.forward S X Y
  · have flag : rev d i = false := ite_eq_left f
    cases c
    · refine ⟨X,Y,Q,e,sx,sy,sq,qx,qy,f,?_,?_,?_⟩
      · simp only [Batch.orders,flag]; exact low
      · simp only [Batch.orders,flag]; exact high
      exact foot
    · have back := (D.reverse e' hy hx).mpr (fun t => (opposite.mp t) f)
      refine ⟨Y,X,Z,e',hy,hx,hz,zy,zx,back,?_,?_,tipPos⟩
      · simp only [Batch.orders,flag]; exact high
      · simp only [Batch.orders,flag]; exact low
  · have flag : rev d i = true := ite_eq_right f
    cases c
    · have back := (D.reverse e' sy sx).mpr f
      refine ⟨Y,X,Q,e',sy,sx,sq,qy,qx,back,?_,?_,?_⟩
      · simp only [Batch.orders,flag]; exact high
      · simp only [Batch.orders,flag]; exact low
      exact foot
    · refine ⟨X,Y,Z,e,hx,hy,hz,zx,zy,opposite.mpr f,?_,?_,tipPos⟩
      · simp only [Batch.orders,flag]; exact low
      · simp only [Batch.orders,flag]; exact high

theorem matching_orders (h : b.Valid M q Core (rimPos sel pos) rank) (D : Direction Use Adj)
    (core : CoreF U P sel → FaceTriple)
    (ok : ∀ f, D.Matches At (.inl f) (core f)) :
    ∃ rev : UnitDisk P sel → Index → Bool, ∀ f j, D.Matches At f (b.orders core rev f j) := by
  obtain ⟨rev,panel⟩ := panel_orders h D
  refine ⟨rev,?_⟩
  rintro (f|f) j
  · exact ok f
  exact panel core f j

variable [Fintype (SurfaceV V P B sel)] [Fintype (IndexF U P sel)]

theorem oriented_growth (h : b.Valid M q Core (rimPos sel pos) rank) (D : Direction Use Adj)
    (sphere : PolyhedralSphere (b.faces Core) At Use Adj)
    (core : CoreF U P sel → FaceTriple)
    (ok : ∀ f, D.Matches At (.inl f) (core f)) :
    ∃ rev : UnitDisk P sel → Index → Bool,
      ∀ v : Development (b.faces Core), DirectedFaces v core rev → ∀ f, D.Agrees At f (v.place f) := by
  obtain ⟨rev,m⟩ := matching_orders h D core ok
  exact ⟨rev,fun v signs f => (m f false).agrees sphere (v.rigid f) (signs f false)⟩

end VertexDecision.Cap.Outline
