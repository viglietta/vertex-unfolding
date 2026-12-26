import VertexDecision.UniversalFabricPacket
import VertexDecision.UniversalDecorWired

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open SocketBlock (Piece)
open Bar (Node)

def enlarge (u : ℤ) (p : XY) : XY := (u^4*p.1,u^4*p.2)

theorem stretch (u : ℤ) (p q : Pt) :
    (Trunk.link 1 p q).map (enlarge u) = Trunk.link u p q := by
  simp only [Trunk.link,Trunk.frame,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ext <;>
    simp [enlarge,Trunk.post,Trunk.middle,Lattice.grid,Lattice.along,Lattice.fortieths,
      Lattice.factor,Bar.scale] <;> ring

theorem picked {u : ℤ} {p q : Pt} {x : XY} (h : x ∈ (Trunk.link u p q).take 2) :
    ∃ far, x = control u p q far := by
  simp only [Trunk.link,List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

def course (up : Bool) (i : Bar.Node) : Pt :=
  match i with
  | .arm b j =>
    if j.val < 6 then (if b then -1 else 1,0)
    else if j.val < 14 then (0,if up then -1 else 1)
    else (if b then 1 else -1,0)
  | _ => (0,if up then -1 else 1)

theorem course_step (up : Bool) (i : Bar.Node) : step 0 (course up i) := by
  cases i with
  | arm b j =>
    rw [course]
    split_ifs <;> decide
  | _ => cases up <;> decide

def originAt (up : Bool) (i : Bar.Node) :=
  Bar.point (Bar.scale 1) 0 (SocketBlock.post up i) - Trunk.post 1 0 (course up i)

def localAt (up : Bool) (i : Bar.Node) (x : XY) :=
  Bar.point (Bar.scale 1) 0 x - originAt up i

def inside (up : Bool) (i : Bar.Node) : Prop :=
  let xs := (SocketBlock.corners up i).map (localAt up i)
  let ys := Trunk.link 1 0 (course up i)
  xs.take 2 ⊆ ys.take 2 ∧ xs ⊆ ys

instance (up : Bool) (i : Bar.Node) : Decidable (inside up i) := by
  unfold inside
  infer_instance

set_option maxHeartbeats 2500000 in
theorem fits (up : Bool) (i : Bar.Node) (h : Decor.short i = true) : inside up i := by
  cases i with
  | stem | fork => contradiction
  | inlet => cases up <;> decide
  | arm b j =>
    fin_cases j
    all_goals try contradiction
    all_goals cases up <;> cases b <;> decide

theorem transport (up : Bool) (i : Bar.Node) (u : ℤ) (z x : XY) :
    Bar.point (Bar.scale (u^4)) z x =
      z + enlarge u (originAt up i) + enlarge u (localAt up i x) := by
  ext <;> simp [enlarge,localAt,Bar.point,Bar.scale] <;> ring

def socket (up : Bool) (i : Bar.Node) (h : Decor.short i = true) (u : ℤ) (z : XY) :
    Packet u ((SocketBlock.corners up i).map (Bar.point (Bar.scale (u^4)) z)) where
  p := 0
  q := course up i
  edge := course_step up i
  move := z + enlarge u (originAt up i)
  primary := by
    rw [← List.map_take]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have e : enlarge u (localAt up i x) ∈ (Trunk.link u 0 (course up i)).take 2 := by
      rw [← stretch,← List.map_take]
      apply List.mem_map_of_mem
      apply (fits up i h).1
      rw [← List.map_take]
      exact List.mem_map_of_mem hx
    obtain ⟨far,eq⟩ := picked e
    exact ⟨far,by rw [transport up i,eq]⟩
  all := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    refine ⟨enlarge u (localAt up i x),?_,transport up i u z x⟩
    rw [← stretch]
    exact List.mem_map_of_mem ((fits up i h).2 (List.mem_map_of_mem hx))

end VertexDecision.Universal.Fabric

