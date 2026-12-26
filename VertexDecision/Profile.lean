import VertexDecision.CostDepth
import VertexDecision.RimBank

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare
open scoped Classical

structure Profile where
  a : ℝ
  b : ℝ
  c : ℝ
  mixed : Bool

namespace Profile
variable (f : Profile) (p : Pattern)

def spread := f.a ≠ f.c ∨ f.b ≠ f.c
def d := blend (blend f.a f.b p.side) f.c p.toward
def u := blend (f.d p) f.a p.cuts.u
def v := blend (f.d p) f.b p.cuts.v
def w := if f.mixed then f.d p else blend (f.d p) f.c p.cuts.w
def z := if f.mixed then f.d p else blend (f.w p) f.c p.cuts.z
def x := blend (f.w p) (f.u p) p.cuts.x
def y := blend (f.w p) (f.v p) p.cuts.y
def mark : Row → ℝ
  | 0 => f.x p
  | 1 => f.u p
  | 2 => f.z p
  | 3 => f.v p
  | 4 => f.y p

theorem side_cost (e : f.spread) :
    ∃ q : Depth, SmallRat 3 q.val ∧ blend f.a f.b q ≠ f.c := by
  by_cases ne : f.a = f.b
  · refine ⟨testDepth (0 : Fin 1),(testDepth_cost _).mono (by decide),?_⟩
    have eq (p) : blend f.a f.b p = f.a := by rw [ne];unfold blend;ring
    rw [eq]
    rcases e with h|h
    · exact h
    exact ne.symm ▸ h
  simpa using blend_cost ne (Set.finite_singleton f.c)

theorem side_exists (e : f.spread) :
    ∃ q : Depth, ScalarQ q.val ∧ blend f.a f.b q ≠ f.c := by
  obtain ⟨q,c,h⟩ := f.side_cost e
  exact ⟨q,c.toRat,h⟩

def Exact (p : Pattern) :=
    ScalarQ p.side.val ∧ ScalarQ p.toward.val ∧ ScalarQ p.cuts.u.val ∧
    ScalarQ p.cuts.v.val ∧ ScalarQ p.cuts.w.val ∧ ScalarQ p.cuts.x.val ∧
    ScalarQ p.cuts.y.val ∧ ScalarQ p.cuts.z.val


structure Cost (n : ℕ) (p : Pattern) : Prop where
  side : SmallRat n p.side.val
  toward : SmallRat n p.toward.val
  u : SmallRat n p.cuts.u.val
  v : SmallRat n p.cuts.v.val
  w : SmallRat n p.cuts.w.val
  x : SmallRat n p.cuts.x.val
  y : SmallRat n p.cuts.y.val
  z : SmallRat n p.cuts.z.val

theorem Cost.mono {n m : ℕ} {p : Pattern} (c : Cost n p) (b : n ≤ m) : Cost m p :=
  ⟨c.side.mono b,c.toward.mono b,c.u.mono b,c.v.mono b,c.w.mono b,
    c.x.mono b,c.y.mono b,c.z.mono b⟩

theorem Cost.exact {n : ℕ} {p : Pattern} (c : Cost n p) : Exact p :=
  ⟨c.side.toRat,c.toward.toRat,c.u.toRat,c.v.toRat,c.w.toRat,c.x.toRat,c.y.toRat,c.z.toRat⟩

set_option maxHeartbeats 600000 in
theorem choose_cost (e : f.spread) {S : Set ℝ} (finite : S.Finite) :
    ∃ p, Cost (S.ncard+6) p ∧ p.rates = (fun _ _ => 1) ∧ f.d p ∉ S ∧ Function.Injective (f.mark p) ∧ (∀ m, f.mark p m ∉ S) := by
  let T : Set ℝ := insert f.a (insert f.b (insert f.c S))
  have fin : T.Finite := ((finite.insert _).insert _).insert _
  obtain ⟨s,qs,ne⟩ := f.side_cost e
  obtain ⟨t,qt,df⟩ := blend_cost ne fin
  let D := blend (blend f.a f.b s) f.c t
  have dc : D ≠ f.c := fun e => df (.inr (.inr (.inl e)))
  have da : D ≠ f.a := fun e => df (.inl e)
  have db : D ≠ f.b := fun e => df (.inr (.inl e))
  have dead : D ∉ S := fun m => df (.inr (.inr (.inr m)))
  obtain ⟨w,qw,wf⟩ := blend_cost dc (fin.insert D)
  let W := if f.mixed then D else blend D f.c w
  have wc : W ≠ f.c := by
    unfold W
    split
    · exact dc
    exact (blend_ne dc _).2
  obtain ⟨z,qz,zf⟩ := blend_cost wc (((finite.insert D).insert W))
  let Z := if f.mixed then D else blend W f.c z
  have ze : Z ∉ S := by
    unfold Z
    split
    · exact dead
    exact fun m => zf (.inr (.inr m))
  obtain ⟨u,qu,uf⟩ := blend_cost da ((finite.insert Z).insert W)
  let U := blend D f.a u
  have uw : W ≠ U := fun e => uf (.inl e.symm)
  obtain ⟨v,qv,vf⟩ := blend_cost db (((finite.insert Z).insert U).insert W)
  let V := blend D f.b v
  have vw : W ≠ V := fun e => vf (.inl e.symm)
  obtain ⟨x,qx,xf⟩ := blend_cost uw (((finite.insert Z).insert U).insert V)
  let X := blend W U x
  obtain ⟨y,qy,yf⟩ := blend_cost vw ((((finite.insert Z).insert U).insert V).insert X)
  let Y := blend W V y
  let p : Pattern := ⟨s,t,⟨u,v,w,x,y,z⟩,fun _ _ => 1⟩
  have e1 : U ≠ Z ∧ U ∉ S := ⟨fun e => uf (.inr (.inl e)),fun m => uf (.inr (.inr m))⟩
  have e2 : V ≠ U ∧ V ≠ Z ∧ V ∉ S := by
    change V ∉ insert W (insert U (insert Z S)) at vf
    simp only [Set.mem_insert_iff,not_or] at vf
    exact vf.2
  have e3 : X ≠ V ∧ X ≠ U ∧ X ≠ Z ∧ X ∉ S := by
    change X ∉ insert V (insert U (insert Z S)) at xf
    simpa only [Set.mem_insert_iff,not_or] using xf
  have e4 : Y ≠ X ∧ Y ≠ V ∧ Y ≠ U ∧ Y ≠ Z ∧ Y ∉ S := by
    change Y ∉ insert X (insert V (insert U (insert Z S))) at yf
    simpa only [Set.mem_insert_iff,not_or] using yf
  let all : Row → ℝ := fun i => if i = 0 then X else if i = 1 then U else if i = 2 then Z else if i = 3 then V else Y
  have eq : f.mark p = all := by
    funext m
    rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with
      rfl|rfl|rfl|rfl|rfl <;> rfl
  have cost : Cost (S.ncard+6) p :=
    ⟨qs.mono (by omega),qt.mono (three_extra S _ _ _),qu.mono (two_extra S _ _),
      qv.mono (three_extra S _ _ _),qw.mono (four_extra S _ _ _ _),
      qx.mono (three_extra S _ _ _),qy.mono (four_extra S _ _ _ _),qz.mono (two_extra S _ _)⟩
  refine ⟨p,cost,rfl,dead,?_,?_⟩
  · rw [eq]
    intro i j
    have cases := (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4)
    rcases cases i with rfl|rfl|rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl|rfl|rfl <;>
      simp [all] <;> grind
  · intro m
    rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with
      rfl|rfl|rfl|rfl|rfl
    · exact e3.2.2.2
    · exact e1.2
    · exact ze
    · exact e2.2.2
    · exact e4.2.2.2.2

theorem choose (e : f.spread) {S : Set ℝ} (finite : S.Finite) :
    ∃ p, Exact p ∧ p.rates = (fun _ _ => 1) ∧ f.d p ∉ S ∧ Function.Injective (f.mark p) ∧ (∀ m, f.mark p m ∉ S) := by
  obtain ⟨p,q,u⟩ := f.choose_cost e finite
  exact ⟨p,q.exact,u⟩

end Profile
end VertexDecision.Cap.Patch
