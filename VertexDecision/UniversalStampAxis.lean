import VertexDecision.UniversalStampOrder

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {u : ℤ} {xs : List XY} {p q : Pt} {L : ℚ}

def dir (x : ℤ) := if x < 0 then (-1 : ℤ) else if -x < 0 then 1 else 0

def aim (xs : List XY) : Pt :=
  let a := xs.tail.headD 0 - xs.headD 0
  (dir a.1,dir a.2)

def outline (xs : List XY) (s : Bool) (L : ℚ) := rim 0 (aim xs) s L

def socket (xs : List XY) (s : Bool) (L : ℚ) (x : XY) (b : Option Bool) :=
  pin 0 (aim xs) s L (decide (x = xs.tail.headD 0),b)

theorem component {r : ℤ} (hu : 0 < u) (lo : -1 ≤ r) (hi : r ≤ 1) :
    dir (5000000000000000000*u^4*r) = r := by
  have h : 0 < 5000000000000000000*u^4 := by positivity
  have c : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases c with rfl|rfl|rfl <;> simp [dir,h,h.not_gt]

theorem delta (p q : Pt) (u : ℤ) :
    Trunk.post u q p - Trunk.post u p q =
      Lattice.along (5000000000000000000*u^4) (q-p) := by
  ext <;> simp [Trunk.post,Trunk.middle,Lattice.grid,Lattice.along,Lattice.fortieths,
    Lattice.factor,Bar.scale] <;> ring

variable {d : Packet u xs}

theorem ends (a : Ordered d) : xs.headD 0 = d.move + Trunk.post u d.p d.q ∧
    xs.tail.headD 0 = d.move + Trunk.post u d.q d.p := by
  let f (l : List XY) := (l.headD 0,l.tail.headD 0)
  have k (z : List XY) : f z = f (z.take 2) := by
    rcases z with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  exact Prod.mk.inj ((k xs).trans (congrArg f a))

theorem axis (hu : 0 < u) (a : Ordered d) : aim xs = d.q - d.p := by
  have h := d.edge
  simp only [step,abs_eq_max_neg] at h
  unfold aim
  rw [(ends a).1,(ends a).2,add_sub_add_left_eq_sub,delta]
  apply Prod.ext <;> simp only [Lattice.along,Prod.fst_sub,Prod.snd_sub] <;>
    apply component hu <;> omega

theorem coord_eq (hu : 0 < u) (a : Ordered d) (s : Bool) :
    coord 0 (aim xs) s L = coord d.p d.q s L := by
  funext p
  simp only [coord,axis hu a,sub_zero]

theorem outline_eq (hu : 0 < u) (a : Ordered d) (s : Bool) (L : ℚ) :
    (outline xs s L).map real2 = d.points s L := by
  simp only [outline,Packet.points,rim,coord_eq hu a s]

theorem socket_eq (hu : 0 < u) (a : Ordered d) (s : Bool) (L : ℚ) (x : XY) (b : Option Bool) :
    socket xs s L x b = pin d.p d.q s L (d.far x,b) := by
  unfold socket
  rw [(ends a).2]
  simp only [Fabric.pin,Function.comp_apply,spot,coord_eq hu a s]
  rfl

theorem old_eq (hu : 0 < u) (a : Ordered d) (s : Bool) (big : (40000:ℚ) ≤ L)
    {x : XY} (h : x ∈ xs.take 2) : real2 (socket xs s L x none) = d.old x := by
  rw [socket_eq hu a,d.corner s big hu h]

theorem side_eq (hu : 0 < u) (a : Ordered d) (s : Bool) (L : ℚ) (x : XY) (j : Bool) :
    real2 (socket xs s L x (some j)) = d.side s L x j := by
  rw [socket_eq hu a]
  rfl

end VertexDecision.Universal.Stamp
