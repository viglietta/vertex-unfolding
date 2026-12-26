import VertexDecision.UniversalSupplyRoom

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (unit rate Member)
open VertexDecision.Universal.Distance (shiftMotion shift_motion Attached)

variable {u : ℤ} {p : XY} {l r : V2}

theorem in_band (m : Room u l r) (j : Elbow u (head u p l) (foot u p r))
    (i : Member) (x : V2) (hx : x ∈ placed (mount j i) (Member.keep u p i)) :
    band (head u p l) (foot u p r) j.joint (unit u) i x := by
  obtain ⟨k,hk,rfl⟩ := hx
  have a := m.short
  have b := m.pos
  have c := abs_le.mp m.horizontal
  have d : |(foot u p r).1-(head u p l).1| ≤ unit u := by
    simpa [foot,head,Lattice.second,realPt] using
      m.horizontal.trans (show (Lattice.square u:ℝ)/100 ≤ unit u by linarith)
  have g := j.offset.trans a
  have z : realPt 0 = 0 := by simp [realPt]
  cases i with
  | first =>
    simp [Member.keep] at hk
    rcases hk with rfl|rfl <;> rw [mount]
    · rw [z,j.headPin]
      exact ⟨by simpa using b.le,j.below.le,le_rfl⟩
    rw [j.leftPin]
    exact ⟨g,le_rfl,j.below.le⟩
  | last =>
    simp [Member.keep] at hk
    rcases hk with rfl|rfl <;> rw [mount]
    · rw [z,j.rightPin]
      exact ⟨g,j.above.le,le_rfl⟩
    rw [j.lowPin]
    exact ⟨d,le_rfl,j.above.le⟩
  | top | low | upperKey | lowerKey =>
    simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hk
    rw [mount,translate]
    repeat' rcases hk with rfl|hk
    all_goals simp [band,head,foot,Lattice.hub,Lattice.second,realPt,abs_le,
      m.rim,m.half,m.key]
    all_goals repeat' apply And.intro
    all_goals first | exact_mod_cast m.rise | exact_mod_cast m.rear | linarith only [a,b,c]

theorem packed (m : Room u l r) (j : Elbow u (head u p l) (foot u p r)) :
    (Member.block u p).data.rigid (mount j) := by
  refine ⟨⟨matched j,?_⟩,fun _ k => (List.not_mem_nil k).elim⟩
  intro i k ne
  exact disjoint m.pos j.above j.below ne (in_band m j i) (in_band m j k)

open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address)
open VertexDecision.Universal.Distance (Service)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {h : 0 < u}

theorem service_hinge (hu : 10^9 ≤ u) (D : Design Q (rate u))
    (s : Address Q) (e : s.val.dev = .hinge) : Service D h s := by
  have live : s.val.port.slot.used (n+3*m) := s.val.use
  have a := s.val.assigned.trans (congrArg some e)
  rw [Distance.hinge_index s e] at a
  have b := (D.pinBay live a).1
  have t := room hu b
  obtain ⟨j⟩ := elbow t (Lattice.firstTip u s.val.port.slot)
  unfold Service Lattice.blockAt Lattice.StationPart
  rw [e]
  exact ⟨mount j,packed t j,mounted h j⟩

end VertexDecision.Universal.Supply
