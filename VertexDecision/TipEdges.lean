import VertexDecision.ExactRow

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

def ca : Arrow := (.inl 2,.inl 0)
def au : Arrow := (.inl 0,.inr (1,0))
def xz : Arrow := (.inr (0,1),.inr (2,1))
def ab : Arrow := (.inl 0,.inl 1)
def ua : Arrow := (.inr (1,0),.inl 0)
def uv : Arrow := (.inr (1,1),.inr (3,1))
def vy : Arrow := (.inr (3,2),.inr (4,0))
def xu : Arrow := (.inr (0,0),.inr (1,2))
def xyEdge : Arrow := (.inr (0,2),.inr (4,2))
def yz : Arrow := (.inr (4,1),.inr (2,2))
def zx : Arrow := (.inr (2,1),.inr (0,1))

structure Parallel (v : Socket → V3) (ε : ℝ) : Prop where
  first : Nearly ε (vector v ca) (vector v xz) ∨ Nearly ε (vector v au) (vector v xz)
  second : Nearly ε (vector v ab) (vector v ua)
  middle : Nearly ε (vector v uv) (vector v vy) ∨ Nearly ε (vector v xu) (vector v uv)
  last : Nearly ε (vector v zx) (vector v yz) ∨ Nearly ε (vector v yz) (vector v xyEdge)

def Carries (v : Socket → V3) (ε : ℝ) (m : Row) :=
  ∃ a b, CopyAt ε (cells v m) (v (port m false a)) (v (port m true b))

variable {v : Socket → V3} {ε : ℝ}

theorem Parallel.carries (k : Parallel v ε) (b : Certified v) (p : 0 < ε)
    (h : Carries v ε 2) (m : Row) : Carries v ε m := by
  rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with rfl|rfl|rfl|rfl|rfl
  · rcases k.first with x|x
    · exact ⟨false,true,b.copy p (by decide) (by decide) (by decide) (by decide) x⟩
    exact ⟨false,true,b.copy p (by decide) (by decide) (by decide) (by decide) x⟩
  · exact ⟨false,false,b.copy p (by decide) (by decide) (by decide) (by decide) k.second⟩
  · exact h
  · rcases k.middle with x|x
    · exact ⟨true,true,b.copy p (by decide) (by decide) (by decide) (by decide) x⟩
    exact ⟨false,false,b.copy p (by decide) (by decide) (by decide) (by decide) x⟩
  rcases k.last with x|x
  · exact ⟨false,true,b.copy p (by decide) (by decide) (by decide) (by decide) x⟩
  exact ⟨true,false,b.copy p (by decide) (by decide) (by decide) (by decide) x⟩

theorem Frame.rows (f : Frame) (t : Cuts) (r : Rates) (d : ℝ)
    (s : Frame.Short r d) (b : Certified (f.tip t r d)) (p : 0 < ε)
    (k : Parallel (f.tip t r d) ε) :
    ∃ which : Row → Bool → Bool, ∀ m, CopyAt ε (cells (f.tip t r d) m)
      (f.tip t r d (port m false (which m false))) (f.tip t r d (port m true (which m true))) := by
  have all := k.carries b p ⟨false,false,f.exact_row t r d s b p.le⟩
  unfold Carries at all
  choose a c h using all
  exact ⟨fun m i => if i then c m else a m,h⟩

variable {I : Type} {F : Filter I} {V : I → Socket → V3}
open Filter _root_.Topology

theorem Nearly.persist {x y : V3} {X Y : I → V3} (k : Nearly ε x y)
    (p : Tendsto X F (𝓝 x)) (q : Tendsto Y F (𝓝 y)) :
    ∀ᶠ i in F, Nearly ε (X i) (Y i) := by
  have c : Continuous (fun z : V3 × V3 => dot3 z.1 z.2) := by unfold dot3;fun_prop
  have h := (c.continuousAt (x := (x,y))).tendsto.comp (p.prodMk_nhds q)
  have j := (c.continuousAt (x := (x,x))).tendsto.comp (p.prodMk_nhds p)
  have l := (c.continuousAt (x := (y,y))).tendsto.comp (q.prodMk_nhds q)
  exact (h.eventually (gt_mem_nhds k.1)).and
    ((j.mul l).eventually_lt ((h.pow 2).const_mul (1+ε^2)) k.2)

theorem Parallel.persist (k : Parallel v ε) (t : ∀ i, Tendsto (fun j => V j i) F (𝓝 (v i))) :
    ∀ᶠ i in F, Parallel (V i) ε := by
  have turn (a b : Arrow) (h : Nearly ε (vector v a) (vector v b)) :
      ∀ᶠ i in F, Nearly ε (vector (V i) a) (vector (V i) b) :=
    h.persist ((t _).sub (t _)) ((t _).sub (t _))
  have pair (a b c d : Arrow)
      (h : Nearly ε (vector v a) (vector v b) ∨ Nearly ε (vector v c) (vector v d)) :
      ∀ᶠ i in F, Nearly ε (vector (V i) a) (vector (V i) b) ∨
        Nearly ε (vector (V i) c) (vector (V i) d) := by
    rcases h with p|p
    · exact (turn _ _ p).mono fun _ z => .inl z
    exact (turn _ _ p).mono fun _ z => .inr z
  filter_upwards [pair _ _ _ _ k.first,turn _ _ k.second,
    pair _ _ _ _ k.middle,pair _ _ _ _ k.last] with i a b c d
  exact ⟨a,b,c,d⟩


end VertexDecision.Cap.Patch
