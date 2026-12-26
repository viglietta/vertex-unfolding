import VertexDecision.UniversalAwningScale

noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}

open Ten.Opening
open Branches

variable {xs : List XY} {a : Decor.active k = true} {sense : Sheet u h Q → Bool} {S : Tile i}

def link (d : Fabric.Packet u xs) (flip : Bool) (L : ℚ) :=
  (fun z => z - d.start) '' Lock.Plate.corners (d.points flip L)

def joint (d : Fabric.Packet u xs) (flip : Bool) (L : ℝ) (x : XY) :=
  embed (d.axes flip x) (read u x) (Fabric.factor L)

theorem port (d : Fabric.Packet u xs) (flip : Bool) (big : 40000 ≤ L)
    (h : 0 < u) (z : x ∈ xs.take 2) :
    link d flip L = joint d flip L x '' Ten.Opening.center L := by
  have g (j : Fin 10) :
      joint d flip L x (Fabric.peg L j) = Fabric.shape d.edge flip L
        (if d.far x then Fin.rev j else j) - d.start := by
    have eq : joint d flip L x (Fabric.peg L j) + d.start =
        embed (d.axes flip x) (d.old x) (Fabric.factor L) (Fabric.peg L j) := by
      simp only [joint,Fabric.Packet.old,embed,atCorner,Lattice.read]; abel
    rw [eq_sub_iff_add_eq,eq,d.port_eq flip h big z]
    exact Fabric.shift _ _ _ (by exact_mod_cast big) j
  rw [link,Fabric.Packet.points,Fabric.coords d.edge flip big]
  ext t
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    let l := if d.far x then Fin.rev j else j
    refine ⟨_,Set.mem_range_self l,?_⟩
    change joint d flip L x (Fabric.peg L l) = _
    rw [g,show (if d.far x then Fin.rev l else l) = j by unfold l; cases d.far x <;> simp]
  rintro ⟨_,⟨j,rfl⟩,rfl⟩
  exact ⟨_,Set.mem_range_self _,(g j).symm⟩

theorem primary (p : Regular.paired i k x) (t : Decor.active k = true) :
    x ∈ ((route u h Q).board.corners k).take 2 := by
  apply Fabric.picked_slot t
  rw [Exclusive.slot_iff]
  rcases p with p|p
  · exact ⟨_,p,.inr rfl⟩
  exact ⟨_,p,.inl rfl⟩

theorem RoofAt.contact (r : RoofAt sense L i S) (big : 40000 ≤ L)
    (p : Regular.paired i k x) (t : Decor.active k = true) :
    convexHull ℝ (link ((Fabric.connectors h Q).part k t) (sense k) L) ∩
      convexHull ℝ (corners S) = {read u x} := by
  rw [port _ _ big h (primary p t)]
  exact exact_contact (by exact_mod_cast big) (r.localize p t)

theorem RoofAt.avoids (r : RoofAt sense L i S) (p : Regular.paired i k x)
    (t : Decor.active k = true) {d : ℕ} {a : ℕ → Turn} {δ : ℝ} (ok : Allowed d L a δ)
    (w j : Bool) (l : ℕ) (v : l ≤ d+2) :
    Disjoint (convexHull ℝ (chart sense L k t x '' copy d L a w j l)) (convexHull ℝ (corners S)) := by
  have e : Retreat.near δ Ten.Opening.straight := ⟨by norm_num [Ten.Opening.straight],by simpa [Ten.Opening.straight] using ok.pos⟩
  have g := (opened ok.big (r.localize p t) ok e).2 w j l v
  have tr : Ten.Opening.straight.act = id := by funext x; ext <;> simp [Turn.act,Ten.Opening.straight]
  simp only [tr,Set.image_id] at g
  unfold chart
  rw [restore (Fabric.factor_pos ok.big)] at g
  exact g

end VertexDecision.Universal.Awning

