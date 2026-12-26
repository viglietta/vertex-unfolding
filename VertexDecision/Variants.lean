import VertexDecision.ContactOptionsStrict
import VertexDecision.OrderRays

noncomputable section
namespace VertexDecision.Variants
open Flare StrictTree ContactOptions Relation

structure Policy where
  faceUp : Bool
  surface : Bool
  fan : Bool
  planar : Bool
  points : Bool
  tree : Bool
deriving DecidableEq

def Policy.key (p : Policy) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (p.faceUp,p.surface,p.fan,p.planar,p.points,p.tree)

def allChoices : Policy ≃ Bool × Bool × Bool × Bool × Bool × Bool where
  toFun := Policy.key
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Policy := Fintype.ofEquiv _ allChoices.symm

theorem policy_count : Fintype.card Policy = 64 := by
  rw [Fintype.card_congr allChoices]
  norm_num

def Policy.canonical (p : Policy) : Policy :=
  if p.tree then {p with fan := false, planar := false} else p

def strongest : Policy := ⟨true,true,true,true,true,true⟩
def weakest : Policy := ⟨false,false,false,false,false,false⟩

structure Frame (F V : Type) where
  triple : F → V × V × V
  nextTo : F → V → V × V
  around : V → F → ℕ

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2}
  {j : V → F → F → Prop} {data : Frame F V}

def Up (data : Frame F V) (z : F → V → V2) : Prop :=
  ∀ f, let (a,b,c) := data.triple f
       0 < Plane.det (z f b - z f a) (z f c - z f a)

structure Groups (u : F → V → Prop) (z : F → V → V2) (j : V → F → F → Prop) : Prop where
  reflexive : ∀ v f, u f v → j v f f
  symmetric : ∀ v f g, j v f g → j v g f
  transitive : ∀ v f g k, j v f g → j v g k → j v f k
  matchAt : ∀ v f g, j v f g → Link u z f g v
  connected : ∀ f g, ReflTransGen (fun a b => ∃ v, j v a b) f g

def OnSurface (data : Frame F V) (j : V → F → F → Prop) : Prop :=
  ∀ v, SectorOrder.Nonalternating (data.around v) (j v)

def ray (data : Frame F V) (z : F → V → V2) (v : V) (f : F) : V2 :=
  let (s,t) := data.nextTo f v
  (z f s - z f v) + (z f t - z f v)

def Fan (data : Frame F V) (z : F → V → V2) (j : V → F → F → Prop) : Prop :=
  ∀ v a b c, data.around v a < data.around v b → data.around v b < data.around v c →
    j v a b → j v a c → SectorOrder.CCW (ray data z v a) (ray data z v b) (ray data z v c)

def InPlane (data : Frame F V) (z : F → V → V2) (j : V → F → F → Prop) : Prop :=
  ∀ v w a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    j v a c → j w b d → z a v = z b w →
    SectorOrder.CCW (ray data z v a) (ray data z w b) (ray data z v c) →
    SectorOrder.CCW (ray data z v a) (ray data z v c) (ray data z w d) →
    v = w ∧ j v a b

def LocalRules (p : Policy) (data : Frame F V) (u : F → V → Prop)
    (z : F → V → V2) : Prop :=
  ∃ j, Groups u z j ∧ (p.faceUp = true → Up data z) ∧
    (p.surface = true → OnSurface data j) ∧ (p.fan = true → Fan data z j) ∧
    (p.planar = true → InPlane data z j)

def Accept (p : Policy) (data : Frame F V) (u : F → V → Prop)
    (z : F → V → V2) : Prop :=
  LocalRules p data u z ∧ Rules p.points p.tree u z

private theorem inside {v : V} {i : F} (h : u i v) : z i v ∈ shape u z i :=
  subset_convexHull ℝ _ ⟨_,h,rfl⟩

theorem tree_order {T : StrictTree.Tree F} (h : Full u z T)
    (g : Groups u z j) (data : Frame F V) : Fan data z j ∧ InPlane data z j := by
  constructor
  · intro v a b c ab bc i k
    obtain ⟨ha,hb,eb⟩ := g.matchAt v a b i
    obtain ⟨_,hc,ec⟩ := g.matchAt v a c k
    have trip := no_three h (inside (z:=z) ha)
      (eb.symm ▸ inside hb : z a v ∈ shape u z b)
      (ec.symm ▸ inside hc : z a v ∈ shape u z c)
    rcases trip with e|e|e
    · exact (ab.ne (congrArg (data.around v) e)).elim
    · exact (bc.ne (congrArg (data.around v) e)).elim
    exact ((ab.trans bc).ne (congrArg (data.around v) e.symm)).elim
  intro v w a b c d ab ac _ bc _ _ i k eb _ _
  obtain ⟨ha,hc,ec⟩ := g.matchAt v a c i
  obtain ⟨hb,_,_⟩ := g.matchAt w b d k
  have trip := no_three h (inside (z:=z) ha)
    (eb.symm ▸ inside hb : z a v ∈ shape u z b)
    (ec.symm ▸ inside hc : z a v ∈ shape u z c)
  exact (trip.elim ab (fun r => r.elim bc (fun e => ac e.symm))).elim

theorem normalize (p : Policy) :
    Accept p.canonical data u z ↔ Accept p data u z := by
  unfold Policy.canonical
  split
  · rename_i ht
    constructor
    · rintro ⟨⟨j,g,x,y,_⟩,r⟩
      obtain ⟨T,h⟩ := r.2 ht
      have a := tree_order h g data
      exact ⟨⟨j,g,x,y,fun _ => a.1,fun _ => a.2⟩,r⟩
    rintro ⟨⟨j,g,x,y,_⟩,r⟩
    exact ⟨⟨j,g,x,y,by simp,by simp⟩,r⟩
  exact Iff.rfl

theorem strongest_all {T : StrictTree.Tree F} (strict : Exact u z T)
    (g : Groups u z j) (a : Up data z) (b : OnSurface data j) (p : Policy) :
    Accept p data u z := by
  have both := (strict_iff (u:=u) (z:=z)).mpr ⟨T,strict⟩
  obtain ⟨S,h⟩ := both.2 rfl
  have c := tree_order h g data
  exact ⟨⟨j,g,fun _ => a,fun _ => b,fun _ => c.1,fun _ => c.2⟩,
    fun _ => both.1 rfl,fun _ => ⟨S,h⟩⟩

theorem connected {p : Policy} (h : Accept p data u z) : Connected u z := by
  obtain ⟨⟨j,g,_⟩,_⟩ := h
  have sub : (fun a b => ∃ v, j v a b) ≤ contact u z := by
    rintro a b ⟨v,t⟩
    exact ⟨v,g.matchAt v a b t⟩
  exact fun a b => ReflTransGen.mono sub _ _ (g.connected a b)

end VertexDecision.Variants
