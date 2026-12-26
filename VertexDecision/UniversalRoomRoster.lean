import VertexDecision.UniversalRoomLink

noncomputable section
namespace VertexDecision.Universal.Room
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate unit Member LeadsOf Address StationPart blockAt)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End Ten.Contact
open Travel (Profile Broad)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {z : Slot} {i : Fin 8} {t : Build.Test} {b up : Bool}
    {xs : List V2} {d s δ w : ℝ} {j : Member} {x y p v : V2} {T : Pose}
    {r : Device.Raw u} {large : 10^9 ≤ u} {big : 40000 ≤ L}

open VertexDecision.Universal.Lattice (endpiece)
open Fabric.Wide (atJob localPins)
variable {p₀ : Address Q} {a : Device.supported p₀}

abbrev Stocked (C : Device.Kit h L p₀) := ∀ j, Profile (C.data j).centered

structure Roster (C : Device.Kit h L p₀) (G : Stocked C) : Prop where
  ports : ∀ j : Lattice.Leads u h p₀,
    let i := Device.terminal h p₀ j
    OpenAt (G i) (seat (C.data i) ((route u h Q).site ⟨p₀,j⟩))
  internal : ∀ k ∈ localPins h p₀,
    let A := G k.src
    let B := G k.dst
    let x := seat (C.data k.src) k.left
    let y := seat (C.data k.dst) k.right
    (A.limit x ≤ B.width ∧ B.limit y ≤ A.width) ∧ B.can y

theorem hinge_roster (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) :
    ∃ G, Roster (Device.hingeKit h large big f e) G := by
  obtain ⟨T,t,tw,tc,_⟩ := tip_profile h large big z true
  obtain ⟨B,b,bw,bc,bk⟩ := tip_profile h large big z false
  obtain ⟨U,up⟩ := key_profile h large big z true
  obtain ⟨V,dn⟩ := key_profile h large big z false
  obtain ⟨A,aw,ac,ak⟩ := link_profile h large big z .first (.inl rfl)
  obtain ⟨C,cw,cc,ck⟩ := link_profile h large big z .last (.inr rfl)
  let G : ∀ j, Profile (Device.hinge h large big z j).centered
    | .top => T
    | .low => B
    | .upperKey => U
    | .lowerKey => V
    | .first => A
    | .last => C
  refine ⟨G,?_,?_⟩
  · intro j
    let i := Device.terminal h (Lattice.address f e) j
    have eq : (route u h Q).site ⟨Lattice.address f e,j⟩ =
        (Device.hinge h large big z i).root := by
      rw [Wire.site_eq,Wire.align]
      unfold i
      rcases j with j|j <;> change Fin 2 at j <;> fin_cases j <;> rfl
    change OpenAt (G i) (seat (Device.hinge h large big z i) _)
    rw [eq,seat,incoming]
    unfold i
    rcases j with j|j <;> change Fin 2 at j <;> fin_cases j
    · exact t
    · exact up
    · exact b
    exact dn
  intro k mk
  change Pin Member at k
  change k ∈ (Member.block u (Lattice.firstTip u z)).data.pins at mk
  simp only [Member.block,List.mem_cons,List.not_mem_nil,or_false] at mk
  have w : rate u^2/2 ≤ 36/25 := by linarith only [(Device.range large big).top]
  rcases mk with rfl|rfl|rfl
  · exact ⟨⟨tc.trans_le aw.ge,(ac _).trans_le (w.trans tw.ge)⟩,ak⟩
  · exact ⟨⟨(ac _).trans_le cw.ge,(cc _).trans_le aw.ge⟩,ck⟩
  exact ⟨⟨(cc _).trans_le (w.trans bw.ge),bc.trans_le cw.ge⟩,bk⟩

theorem check_roster (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) :
    ∃ G, Roster (Device.compareKit h large big f e) G := by
  choose G s using check_profile h large big z i t
  refine ⟨G,?_,fun _ v => (List.not_mem_nil v).elim⟩
  intro j
  let k := Device.terminal h (Lattice.address f e) j
  have eq : (route u h Q).site ⟨Lattice.address f e,j⟩ =
      (Device.comparison h large big z i t k).root := by
    rw [Wire.site_eq,Wire.align]
    unfold k
    rcases j with j|j <;> change Fin 1 at j <;> fin_cases j <;> rfl
  change OpenAt (G k) (seat (Device.comparison h large big z i t k) _)
  rw [eq,seat,incoming]
  exact s k

end VertexDecision.Universal.Room
