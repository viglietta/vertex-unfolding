import ValidGeometry
import ValidLinks
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

def star (t : Table) (x : t.Vertices) :=
  (∃ f, t.includes f x) ∧
  (∀ f, t.includes f x → ExactlyTwo fun y => edge t x y ∧ t.includes f y) ∧
  ∀ u v, linkNodes t.includes (edge t) x u → linkNodes t.includes (edge t) x v →
    ReflTransGen (linkEdges t.includes (edge t) x) u v

def rim (t : Table) (f : t.Faces) (x y : t.Vertices) :=
  t.includes f x → t.includes f y →
    ReflTransGen (fun a b => edge t a b ∧ t.includes f a ∧ t.includes f b) x y ∧
    (edge t x y → ∃ l : Form, l.atPt (position t x) = 0 ∧ l.atPt (position t y) = 0 ∧
      ∀ z, t.includes f z → z ≠ x → z ≠ y → 0 < l.atPt (position t z))

def panel (t : Table) (f : t.Faces) :=
  (∃ x, t.includes f x) ∧
  (∃ l : Form, (∀ p, face t f p → l.atPt p = 0) ∧ ∃ p, l.atPt p ≠ 0) ∧
  ∀ x y, rim t f x y

def junction (t : Table) (f g : t.Faces) (x y : t.Vertices) :=
  x ≠ y → t.includes f x → t.includes f y → t.includes g x → t.includes g y →
    (∀ z, t.includes f z → t.includes g z → z = x ∨ z = y) ∧
    (Across (face t f) (face t g) ∨ Across (face t g) (face t f))

def joint (t : Table) (f g : t.Faces) :=
  Supports t f g ∧ (f ≠ g → ∀ x y, junction t f g x y)

def survive (t : Table) (x y c d : t.Vertices) :=
  x ≠ c → x ≠ d → y ≠ c → y ≠ d →
    ReflTransGen (fun i j => edge t i j ∧ i ≠ c ∧ i ≠ d ∧ j ≠ c ∧ j ≠ d) x y

def network (t : Table) (x y : t.Vertices) :=
  (edge t x y → ExactlyTwo fun f => t.includes f x ∧ t.includes f y) ∧
  ReflTransGen (edge t) x y ∧ ∀ c d, survive t x y c d

def Checks (t : Table) :=
  Function.Injective (position t) ∧
  (∀ x, star t x) ∧ (∀ f, panel t f) ∧ (∀ f g, joint t f g) ∧ (∀ x y, network t x y) ∧
  2 * (Fintype.card t.Vertices + Fintype.card t.Faces) =
    Fintype.card {p : t.Vertices × t.Vertices // edge t p.1 p.2} + 4 ∧
  4 ≤ Fintype.card t.Vertices

theorem criterion (t : Table) : Checks t ↔ Sphere t := by
  constructor
  · rintro ⟨h,b,c,d,e,u,k⟩
    refine ⟨h,rfl,fun f => (c f).2.1,fun f => (c f).1,fun x => (b x).1,
      fun _ p => p.1 rfl,?_,fun x => (b x).2.1,?_,?_,proper t (fun f g => (d f g).1),
      ?_,?_,fun x y => (e x y).1,fun x => (b x).2.2,fun x y => (e x y).2.1,u,k,
      fun x y => (e x y).2.2⟩
    · rintro x y ⟨m,f,g,n,i,j,r,s⟩
      exact ⟨m.symm,f,g,n,j,i,s,r⟩
    · exact fun f x y i j => ((c f).2.2 x y i j).1
    · exact fun f x y p i j => ((c f).2.2 x y i j).2 p
    · intro f g x y n m i j r s
      exact ⟨⟨m,f,g,n,i,j,r,s⟩,((d f g).2 n x y m i j r s).1⟩
    exact fun f g x y n m i j r s => ((d f g).2 n x y m i j r s).2
  intro h
  refine ⟨h.distinct,fun x => ⟨h.surface x,h.twoSides x,h.links x⟩,
    fun f => ⟨h.occupied f,h.planar f,?_⟩,
    fun f g => ⟨supports t h f g,?_⟩,
    fun x y => ⟨h.closed x y,h.connected x y,h.threeConnected x y⟩,h.euler,h.size⟩
  · exact fun x y i j => ⟨h.boundary f x y i j,fun p => h.convex f x y p i j⟩
  exact fun n x y m i j r s =>
    ⟨(h.shared f g x y n m i j r s).2,h.nonflat f g x y n m i j r s⟩

end
end VertexMachine.Check
