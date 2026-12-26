import VertexDecision.RecordLists
import VertexDecision.RoofSet

namespace VertexDecision.Scan
open Cap Cap.Outline Cap.Patch.Select
set_option synthInstance.maxSize 16384

variable {V T P B U : Type} {j : T} [DecidableEq T] [DecidableEq P]
    (l : RoofSet T P) (k : InputKey V T P) (sel : Nonroot j → Fin 3)
    (ord : Ordinary P sel → Bool)

def unitList := Listing.disks l.tiles l.labels (l.ordinary sel)
def edgeList := Listing.disks (l.tiles.filter (fun x => x ≠ j)) l.labels (l.ordinary sel)

def arrangeAt (c : Ordinary P sel) :=
  (k.roof c.val).order (ord c)

def network (G : Links T (Nonroot j)) :
    DiskSection.Alg.Network (UnitDisk P sel) (SurfaceE P sel) :=
  ⟨(unitList l sel).unique,(edgeList l sel).unique,
    net G (fun p => (k.wall (some p)).2)
      (fun i => (arrangeAt k sel ord i).a.2) (fun i => (arrangeAt k sel ord i).b.2),
    along (second k.special)⟩

theorem network_complete (G : Links T (Nonroot j)) : (network l k sel ord G).Complete :=
  ⟨(unitList l sel).all_unique,(edgeList l sel).all_unique,List.nodup_dedup _⟩

def patchCorners (x : Piece P sel) : List (Vertex V P sel) :=
  match x with
  | .inl a => (List.finRange 3).map (fun i =>
      Patch.corner (Patch.orig (k.roof (chosen sel a)) i))
  | .inr (r,y) => (Patch.cycle r).map (Patch.put (arrangeAt k sel ord y) y)

variable {k} {L : Outline V T P} {p : P} (h : k.Fits L p)

include h in
theorem network_graph (G : Links T (Nonroot j)) :
    (network l k sel ord G).G = L.structureGraph p G sel ord := by
  have e : arrangeAt k sel ord = L.arranged p sel ord := by
    funext c
    rw [arrangeAt,h.roof]
    rfl
  simp only [network,e,h.wall]
  rfl

include h in
theorem patchCorners_ok (f : Piece P sel) (x : Vertex V P sel) :
    x ∈ patchCorners k sel ord f ↔ L.holds p sel ord f x := by
  rcases f with a|⟨r,y⟩
  · rw [patchCorners,List.mem_map,h.roof]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,(Patch.orig_iff (L.roof p (chosen sel a)) false _).mp ⟨i,rfl⟩,rfl⟩
    · rintro ⟨v,r,rfl⟩
      obtain ⟨i,e⟩ := (Patch.orig_iff (L.roof p (chosen sel a)) false _).mpr r
      exact ⟨i,by simp,congrArg _ e⟩
  · rw [patchCorners,List.mem_map,arrangeAt,h.roof]
    rfl

end VertexDecision.Scan
