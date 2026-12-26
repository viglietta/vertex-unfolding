import VertexDecision.UniversalTrunkGrid
import VertexDecision.UniversalBody
import VertexDecision.UniversalSnap

noncomputable section
namespace VertexDecision.Universal.Trunk
open Trace Trace.Build
open VertexDecision.Array.Spine (Body)
open scoped Classical

abbrev Piece (L : ℕ) := GridPieces L ⊕ LatticeEdges L
abbrev Tie (L : ℕ) := LatticeEdges L × Bool
abbrev Feed (L : ℕ) := GridPieces L → Pt → Prop

set_option maxRecDepth 4096
variable {L : ℕ} {u : ℤ} {feed : Feed L}

def body : Piece L → Body L
  | .inl g => g.1
  | .inr e => e.1

def root (v : Body L) : Piece L := .inl (stem L v)
def place (g : GridPieces L) : Pt := g.2.val

def sides (feed : Feed L) (g : GridPieces L) (q : Pt) :=
  (tilesOf L designs (node g.1)).bond (place g) q ∨ feed g q

def corners (u : ℤ) (feed : Feed L) : Piece L → List XY
  | .inl g => tile u (place g) (sides feed g)
  | .inr e => link u (place (trunk e)) (place (crown e))

def tie (u : ℤ) : Tie L → Pin (Piece L)
  | (e,false) =>
    let x := post u (place (trunk e)) (place (crown e))
    ⟨.inl (trunk e),.inr e,x,x⟩
  | (e,true) =>
    let y := post u (place (crown e)) (place (trunk e))
    ⟨.inr e,.inl (crown e),y,y⟩

def board (u : ℤ) (L : ℕ) (feed : Feed L := fun _ _ => False) : Board (Piece L) where
  corners := corners u feed
  pins := (faces (Tie L)).map (tie u)
  welds := (faces (Tie L)).map fun t => ((tie u t).src,(tie u t).dst)

theorem walk_one (e : LatticeEdges L) : step (place (trunk e)) (place (crown e)) := by
  simp only [place,trunk,crown]
  exact (make L designs (node e.1)).2 e.2

theorem directions (feed : Feed L) (e : LatticeEdges L) :
    sides feed (trunk e) (place (crown e)) ∧ sides feed (crown e) (place (trunk e)) := by
  let k := joints L designs (node e.1)
  have h := (selected (k.left e.2) (k.right e.2)).mpr (k.edge e.2)
  simp only [sides,place,trunk,crown]
  exact ⟨.inl h,.inl ((tilesOf L designs (node e.1)).symm _ _ h)⟩

theorem marked (u : ℤ) (feed : Feed L) (p : Pin (Piece L))
    (h : p ∈ (board u L feed).pins) :
    p.left ∈ (board u L feed).corners p.src ∧ p.right ∈ (board u L feed).corners p.dst := by
  obtain ⟨⟨e,_|_⟩,_,rfl⟩ := List.mem_map.mp h
  · exact ⟨retained u (walk_one e) (directions feed e).1,.head _⟩
  exact ⟨.tail _ (.head _),retained u (back (walk_one e)) (directions feed e).2⟩

theorem size (u : ℤ) (feed : Feed L) (i : Piece L) :
    ((board u L feed).corners i).length ≤ 7 := by
  cases i with
  | inl g => exact arity _ _ _
  | inr e => exact show 6 ≤ 7 by decide

theorem tie_mem (u : ℤ) (feed : Feed L) (t : Tie L) :
    tie u t ∈ (board u L feed).pins ∧
    ((tie u t).src,(tie u t).dst) ∈ (board u L feed).welds := by
  have h : t ∈ faces (Tie L) := by simp [faces]
  exact ⟨List.mem_map_of_mem h,List.mem_map_of_mem h⟩

theorem seam (u : ℤ) (feed : Feed L) (t : Tie L) :
    (board u L feed).seam (tie u t).src (tie u t).dst := by
  obtain ⟨h,k⟩ := tie_mem u feed t
  refine ⟨⟨(tie u t).left,?_⟩,.inl k⟩
  rcases t with ⟨e,_|_⟩ <;> exact h

theorem total (u : ℤ) (feed : Feed L) :
    (board u L feed).pins.length = 2*Fintype.card (LatticeEdges L) ∧
    (board u L feed).welds.length = 2*Fintype.card (LatticeEdges L) := by
  simp only [board,faces,List.length_map,Finset.length_toList,Finset.card_univ,Tie,
    Fintype.card_prod,Fintype.card_bool,mul_comm,and_self]

theorem balance (u : ℤ) (feed : Feed L) :
    (board u L feed).pins.length + Fintype.card (Body L) = Fintype.card (Piece L) := by
  rw [(total u feed).1]
  rw [show Fintype.card (Piece L) = _ from Fintype.card_sum,← lattice_count L]
  omega

theorem capacity (L : ℕ) :
    Fintype.card (Piece L) ≤ (2*L*(L+1)+1)*2591999999 := by
  have c : Fintype.card (GridPieces L) ≤ (2*L*(L+1)+1)*(36000*36000) :=
    count_tiles L designs
  have b := lattice_count L
  rw [(VertexDecision.Array.Spine.counts L).1] at b
  rw [show Fintype.card (Piece L) = _ from Fintype.card_sum]
  omega

end VertexDecision.Universal.Trunk
