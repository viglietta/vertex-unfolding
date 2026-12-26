import VertexDecision.StripSupports
import VertexDecision.DiskKit

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell DiskSection Branches

variable {C : Frame} {d ε α h r η : ℝ} {S : V3 → Prop} {F : Strip}

def atEnd (C : Frame) (d α h r : ℝ) (b : Bool) := C.position d (slotPoint b b α h r)

structure Safe (C : Frame) (d α h r ε : ℝ) : Prop where
  hd : 0 < d
  nd : d ≤ 1
  pos : 0 < ε
  near : ε ≤ 1/16
  speed : sq2 C.speed < ε^2
  regular : C.Regular ε α
  small : Small α h r
  bit : 4*h < |C.span.1|

structure Copy (C : Frame) (d : ℝ) (F : Strip) (g : V3 → V2) : Prop where
  width : F.width ≤ C.length
  take : ∀ x, g (C.position d x) = F.map x
  distance : ∀ x y, sq2 (F.map x-F.map y) = sq3 (C.position d x-C.position d y)

theorem Safe.copy (a : Safe C d α h r ε) :
    ∃ F g, Copy C d F g ∧ F.Stable α h r ε := by
  have sep : C.span.1 ≠ 0 := abs_pos.mp ((by linarith [a.small.rise] : 0 < 4*h).trans a.bit)
  obtain ⟨F,l,w,s,g,chart,t⟩ := C.place_in_plane a.hd a.nd sep a.speed a.pos (by linarith [a.near])
  exact ⟨F,g,⟨w,chart,t⟩,a.small,s,
    (mul_le_mul_of_nonneg_left w a.small.rate.le).trans_lt a.regular.2,a.bit.trans_le l⟩

variable {g : V3 → V2}

theorem Copy.metric (k : Copy C d F g) (u : ∀ x, S x → x ∈ Set.range (C.position d))
    (x y : V3) (a : S x) (b : S y) : sq2 (g x-g y) = sq3 (x-y) := by
  obtain ⟨v,rfl⟩ := u _ a
  obtain ⟨w,rfl⟩ := u _ b
  rw [k.take,k.take,k.distance]

theorem Safe.ordinary (a : Safe C d α h r ε) (t : 32*ε ≤ η) (k : FiniteFace S)
    (m : ∀ b, S (atEnd C d α h r b))
    (u : ∀ x, S x → ∃ v, Profile α h r v ∧ C.position d v = x) :
    CopyAt η S (atEnd C d α h r false) (atEnd C d α h r true) := by
  obtain ⟨F,g,c,z⟩ := a.copy
  let β := 8*ε
  have l : 0 < β := mul_pos (by norm_num) a.pos
  have q : β ≤ 1/2 := by unfold β; linarith [a.near]
  have found (b : Bool) :
      Support (g '' {x | S x}) (g (atEnd C d α h r b)) (Strip.axis b β) := by
    refine ⟨Set.mem_image_of_mem _ (m b),?_,?_⟩
    · intro e
      have j := congrArg Prod.snd e
      change -β = 0 at j
      linarith
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨v,p,rfl⟩ := u x hx
      rw [atEnd,c.take,c.take]
      exact z.support b le_rfl (by linarith) p
  have range (x : V3) (e : S x) : x ∈ Set.range (C.position d) := by
    obtain ⟨v,_,rfl⟩ := u _ e
    exact ⟨v,rfl⟩
  refine ⟨k,m _,m _,g,c.metric range,_,_,found false,found true,?_,?_⟩
  · norm_num [Strip.axis,polarity,dot2]
    nlinarith
  · have t' : 4*β ≤ η := by unfold β; linarith
    have a' : 1/2 ≤ 1-β^2 := by nlinarith
    have p := mul_le_mul t' a' (by norm_num) (by linarith)
    norm_num [Strip.axis,polarity,det,dot2,abs_le]
    constructor <;> linarith

end VertexDecision.Cap.WallLine
