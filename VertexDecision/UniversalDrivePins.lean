import VertexDecision.UniversalDriveEntry

noncomputable section
namespace VertexDecision.Universal.Drive
open Flare Trace Trace.Build UniversalWrite
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate)
open Brace (Job)
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}

open VertexDecision.Universal.Lattice (Address Parts StationPart blockAt LeadsOf endpiece)
open Wire (route Sheet)
open PhysicalCheck (wireStage)

variable {Y : Sheet u h Q → XY → V2}

structure Plugs (D : Design Q (rate u)) (Y : Sheet u h Q → XY → V2) : Prop where
  wire : ∀ p ∈ (Wire.frame u h Q).pins,
    Y (.inl p.dst) p.right = D.pos (Distance.owner p.dst) + read u p.right
  ports : ∀ l : LeadsOf u h Q, Y (.inr (endpiece l)) ((route u h Q).site l) =
    D.pos (Lattice.owner l) + read u ((route u h Q).site l)
  rack : ∀ (a : Job Q) (up : Bool) i, i ≠ Bar.Node.stem →
    Y (a.tile h up i) (a.pin u up i) = mark D a up i

theorem Plugs.bar (P : Plugs D Y) (a : Job Q) (k : Pin SocketBlock.Piece)
    (e : k ∈ (SocketBlock.board (a.mark u h) (a.pos u)).pins) :
    Stage.Joint (drive h D a k.dst) (drive h D a k.src) (Y (a.pack h k.dst) k.right) := by
  simp only [SocketBlock.board,List.mem_cons,List.mem_append,List.mem_map] at e
  rcases e with rfl|rfl|⟨i,g,rfl⟩|⟨i,g,rfl⟩
  · exact .same .fixed _
  · exact .same .fixed _
  · change Stage.Joint _ _ (Y (a.tile h false i) (a.pin u false i))
    rw [P.rack _ _ _ ((Bar.member _).mp g)]
    exact rack_joint h D a false i
  change Stage.Joint _ _ (Y (a.tile h true i) (a.pin u true i))
  rw [P.rack _ _ _ ((Bar.member _).mp g)]
  exact rack_joint h D a true i

theorem Plugs.each (P : Plugs D Y) (a : Address Q) (k : Pin (StationPart a))
    (e : k ∈ (blockAt u h a).data.pins) :
    Stage.Joint (task h D a k.dst) (task h D a k.src) (Y (.inr ⟨a,k.dst⟩) k.right) := by
  rcases a with ⟨⟨⟨z,i,b⟩,d,f,c⟩,w⟩
  change b = true at w
  subst b
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at c
  cases d with
  | hinge => exact .same .fixed _
  | check t => exact (List.not_mem_nil e).elim
  | bar long => exact P.bar ⟨z,i,long,f,c⟩ k e

theorem Plugs.all (P : Plugs D Y) (p : Pin (Sheet u h Q))
    (e : p ∈ (route u h Q).board.pins) :
    Stage.Joint (phaseAt h D p.dst) (phaseAt h D p.src) (Y p.dst p.right) := by
  rcases List.mem_append.mp e with e|e
  · rcases List.mem_append.mp e with e|e
    · obtain ⟨p,b,rfl⟩ := List.mem_map.mp e
      change Stage.Joint _ _ (Y (.inl p.dst) p.right)
      rw [P.wire _ b]
      exact PhysicalCheck.wire_joint h D p b
    obtain ⟨q,b,rfl⟩ := List.mem_map.mp e
    obtain ⟨a,_,b⟩ := List.mem_flatMap.mp b
    obtain ⟨p,g,rfl⟩ := List.mem_map.mp b
    exact P.each a p g
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp e
  change Stage.Joint _ _ (Y (.inr (endpiece l)) ((route u h Q).site l))
  rw [P.ports]
  exact incoming h D l

end VertexDecision.Universal.Drive
