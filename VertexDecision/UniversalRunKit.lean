import VertexDecision.UniversalRunRim

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Cap Relation Lock.Plate
open VertexMachine.UniversalRun (receiver)
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} {L : ℚ}

theorem coords (L : ℚ) (m : ℕ) (p : Piece m) :
    Lock.Plate.corners (rim L m p) = cloud (vertices L m p) := by
  ext z
  rcases p with (_|_)|⟨j,i⟩ <;> simp [Lock.Plate.corners,rim,cloud,vertices]

theorem from_real : Function.Injective real2 := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [real2] using h

theorem existsAt (L : ℚ) (m : ℕ) (x : Tie m ⊕ Tie m) :
    real2 (endpoint L m x) ∈ Lock.Plate.corners (rim L m ((graph m).endAt x)) := by
  rw [coords]
  rcases x with a|a
  · exact ⟨_,outgoing_at L a,rfl⟩
  exact ⟨_,incoming_at L a,rfl⟩

def kit (big : (40000:ℚ) ≤ L) (m : ℕ) : Kit (Piece m) (Tie m) where
  graph := graph m
  tree := tree m
  list := rim L m
  ring := rich big m
  joint := fun x => real2 (endpoint L m x)
  mem := existsAt L m
  once := fun a b h e => once (by linarith : (0:ℚ) < L) a b h (from_real e)
  scale := fun _ => 1

theorem originIn (L : ℚ) (m : ℕ) (p : Piece m) :
    0 ∈ Lock.Plate.corners (rim L m p) := by
  rw [coords]
  refine ⟨(0,0),?_,by ext <;> simp [real2]⟩
  rcases p with (_|_)|⟨j,i⟩
  · exact List.mem_map.mpr ⟨2,List.mem_finRange _,rfl⟩
  · simp [vertices,receiver]
  exact origin _ _ _ _

theorem spans {s : List V2} (h : Perimeter s) (a : 0 ∈ Lock.Plate.corners s) :
    ∃ x ∈ Lock.Plate.corners s, ∃ y ∈ Lock.Plate.corners s, Lock.det x y ≠ 0 := by
  obtain ⟨x,_,hx,e⟩ := h.next_exists a
  obtain ⟨y,hy,p,q⟩ := h.rich 0 x
  have w := ((e y hy).resolve_left p).resolve_left q
  exact ⟨x,hx,y,hy,by simpa using w.ne'⟩

variable (big : (40000:ℚ) ≤ L)

def tag (big : (40000:ℚ) ≤ L) (m : ℕ) (p : Piece m) (z : V2) : (kit big m).Flag :=
  if h : z ∈ Lock.Plate.corners (rim L m p) then ⟨p,⟨z,h⟩⟩
  else ⟨p,⟨0,originIn _ _ _⟩⟩

def coord (big : (40000:ℚ) ≤ L) (m : ℕ) : (kit big m).Flag → V2 := fun x => x.2.val

theorem location (p : Piece m) (z : V2) (h : z ∈ Lock.Plate.corners (rim L m p)) :
    coord big m (tag big m p z) = z := by
  rw [tag,dite_eq_left h]
  rfl

def panel (big : (40000:ℚ) ≤ L) (m : ℕ) (p : Piece m) :
    World.Plate (kit big m).pins (coord big m) 1 where
  id := p
  corners := Lock.Plate.corners (rim L m p)
  loc := tag big m p
  owner := fun _ h => by rw [tag,dite_eq_left h]; rfl
  origin := originIn _ _ _
  axis := spans (rich big m p) (originIn _ _ _)
  metric := fun x hx y hy => by rw [location big p x hx,location big p y hy]; simp

theorem incident (x : Tie m ⊕ Tie m) :
    (panel big m ((graph m).endAt x)).loc (real2 (endpoint L m x)) =
      (kit big m).pins.pin x := by
  change tag big m _ _ = _
  rw [tag,dite_eq_left (existsAt L m x)]
  rfl

end VertexDecision.Universal.Stock
