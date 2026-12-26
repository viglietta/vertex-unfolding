import VertexDecision.AtlasTurns
import VertexDecision.FrontCost

noncomputable section
namespace VertexDecision.Trace.Build.Atlas
open Flare Cap Tilt Lock VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

attribute [local instance] Library.lab Library.test Library.rods

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "A" => printKit Q
local notation "U" => Skeleton.Panels (boards Q)
local notation "R" => Kit.Flag (printKit Q)

local notation "startPt" => westAnchor Q fixed_tiny
local notation "es" => order (armId Q)

def pair (x : R × R) := (key Q x.1,key Q x.2)

def source : Input M J where
  root := ident Q (startPt).1
  seed := key Q startPt
  roster := (panelList Q).data.map fun u => (ident Q u,label Q u)
  arcs := (pins (A).pins.graph (A).pins.pin es).map (rekey (ident Q) (pair Q))
  fuel := (es).length + 1

def path := pathInfo (A).pins startPt es
def panel (u : U) : Panel J :=
  let z := path Q u
  ⟨ident Q u,z.1,ident Q z.2.1,key Q z.2.2.1,key Q z.2.2.2⟩

def vertex (x : R) : Corner J :=
  let f := (boards Q).punched fixed_tiny (startPt).1 (fun u => (path Q u).2.2.1)
  ⟨ident Q x.1,key Q x,some (key Q ((A).turn x)),some (key Q ((A).turn.symm x)),f x⟩

local notation "S" => source Q
local notation "T" => Prod.fst (Scan.run (Input.root S) (Input.arcs S) (Input.fuel S))

theorem direction (u : U) :
    guide (S).root ((S).seed,(S).seed) T (ident Q u) =
      transfer (ident Q) (pair Q) (path Q u) := by
  exact guide_rekey (ident Q) (pair Q) (ident_inj Q) ((A).pins.owner startPt)
    (pins (A).pins.graph (A).pins.pin es) ((es).length+1) (startPt,startPt) u


theorem used (r : ℕ × M) :
    r ∈ (S).roster ↔ ∃ u : U, (ident Q u,label Q u) = r := by
  simp only [source,List.mem_map,(panelList Q).all,true_and]

theorem page_eq (u : U) : (page atlas S T (ident Q u,label Q u)).1.1 = panel Q u := by
  dsimp only [page]
  rw [direction]
  rfl

theorem corner_eq (x : R) :
    (corner atlas S (label Q x.1) (ident Q x.1)
      (guide (S).root ((S).seed,(S).seed) T (ident Q x.1)).2.2.1 (key Q x)).1 =
      vertex Q x := by
  rw [direction]
  dsimp only [corner,vertex,transfer,pair]
  rw [next_key,prior_key]
  exact congrArg (Corner.mk _ _ _ _) (chart_coord Q (startPt).1
    (fun u => (path Q u).2.2.1) x)

theorem panels (p : Panel J) :
    p ∈ (build atlas S).1.tree ↔ ∃ u : U, panel Q u = p := by
  rw [tree_mem]
  constructor
  · rintro ⟨r,h,e⟩
    obtain ⟨u,rfl⟩ := (used Q r).mp h
    exact ⟨u,(page_eq Q u).symm.trans e⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,(used Q _).mpr ⟨u,rfl⟩,page_eq Q u⟩

theorem vertices (p : Corner J) :
    p ∈ (build atlas S).1.localPos ↔ ∃ x : R, vertex Q x = p := by
  rw [point_mem]
  constructor
  · rintro ⟨r,h,j,t,e⟩
    obtain ⟨u,rfl⟩ := (used Q r).mp h
    obtain ⟨x,rfl,rfl⟩ := (token_at Q u j).mp t
    exact ⟨x,(corner_eq Q x).symm.trans e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(used Q _).mpr ⟨x.1,rfl⟩,_,(token_at Q x.1 _).mpr ⟨x,rfl,rfl⟩,corner_eq Q x⟩

theorem coordinate (x : R) (d : Constants) : (vertex Q x).xy = (coordinates Q d).1 x := rfl

end VertexDecision.Trace.Build.Atlas
