import VertexDecision.UniversalDistrictLinks

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Installed socket shift_view)
open Ten.Contact (tipPlate)
variable {mbr : Member} {Z : Member → Pose} {f : z.used (n+3*m)} {e : Build.code Q z 3 = some .hinge}
    {large : 10^9 ≤ u} {big : 40000 ≤ L}

def door (h : 0 < u) (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge)
    (up key : Bool) : LeadsOf u h Q :=
  let a := Lattice.address f e
  let w : Fin 2 := if key then 1 else 0
  ⟨a,if up then .inl w else .inr w⟩

theorem entrances (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge)
    (m : S.1 = Lattice.address f e) : ∃ up key, S = door h f e up key := by
  rcases S with ⟨a,v⟩
  change a = Lattice.address f e at m
  subst a
  rcases v with v|v <;> change Fin 2 at v <;> fin_cases v
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩
  · exact ⟨false,false,rfl⟩
  exact ⟨false,true,rfl⟩

theorem latch (h : 0 < u) (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge)
    (up key : Bool) : endpiece (door h f e up key) =
      ⟨Lattice.address f e,socket up key⟩ := by
  cases up <;> cases key <;> rfl

theorem socket_pos (h : 0 < u) (z : Slot) (up key : Bool) :
    read u (Wire.forkPin u z up key) = seat (focus z 3) up key := by
  have t : Lattice.LR u (Lattice.fortieths u 35) (7/8) := by
    convert Lattice.fortieths_ok u 35 using 1
    norm_num
  have a := (Lattice.eight_ok u).xy t
  have f := Lattice.focus_ok u z 3
  have p := Lattice.firstTip_ok h z
  have q := Lattice.second_ok h p
  have t := (Lattice.LR.zero u).xy (Lattice.reach_ok h)
  cases up <;> cases key <;> simp only [Wire.forkPin,seat,ite_true,ite_false,
    Bool.false_eq_true,(f.sub a).read_eq h,(f.add a).read_eq h,(p.add t).read_eq h,
    (q.sub t).read_eq h]
  all_goals ext <;> simp [Trace.firstTip,Slide.N,Universal.second] <;> ring

theorem door_pin (h : 0 < u) (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge)
    (up key : Bool) : cable (door h f e up key) = seat (focus z 3) up key := by
  have g : (Wire.onTap (door h f e up key)).dev = .hinge := by cases up <;> cases key <;> rfl
  rw [cable,Wire.site_eq,Wire.fork_end _ g,← socket_pos h]
  cases up <;> cases key <;> rfl

theorem hinge_shape (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) (j : Member)
    (a : Decor.active (u:=u) (h:=h) (.inr ⟨Lattice.address f e,j⟩) = false) :
    Awning.corners ((Beam.panel h Q large big).rest (.inr ⟨Lattice.address f e,j⟩) a) =
      PhysicalHinge.marks (1/L) u z j := by
  rw [selected h large big _ (.inl rfl)]
  exact Device.hinge_marks h large big f e j

theorem at_door (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge)
    (v : Installed (1/L) u z (D.pos z.left) (D.pos z.right) Z) (up key : Bool) :
    Awning.placed D large big (door h f e up key) = live (1/L) u z Z (socket up key) := by
  obtain ⟨_,g⟩ := v.poses
  rw [live,g.side,show (PhysicalHinge.shift (if up then D.pos z.left else D.pos z.right)).view =
      (fun x => x + if up then D.pos z.left else D.pos z.right) by
        funext x; rw [shift_view,add_comm]]
  have m := congrArg (fun s : Set V2 => (fun x => x + if up then D.pos z.left else D.pos z.right) '' s)
    (hinge_shape h large big f e (socket up key) (Device.passive (.inl rfl) h _))
  cases up <;> cases key <;> exact m

end VertexDecision.Universal.District
