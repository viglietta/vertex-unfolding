import VertexDecision.Profile
import VertexDecision.Trial

namespace VertexDecision.Cap.Patch.Select
open DiskSection.Alg

structure Cut where
  n : ℕ
  i : Fin n

def Cut.q (t : Cut) : ℚ := (t.i.val+1:ℚ)/(t.n+1)

noncomputable def Cut.depth (t : Cut) : Depth := testDepth t.i

theorem Cut.cast (t : Cut) : (t.q:ℝ) = t.depth.val := by simp [q,depth,testDepth]

def lerp (a b : ℚ) (t : Cut) : ℚ := (1-t.q)*a+t.q*b

theorem lerp_cast (a b : ℚ) (t : Cut) :
    (lerp a b t:ℝ) = blend a b t.depth := by simp [lerp,blend,Cut.cast]

def fresh (a b : ℚ) (xs : List ℚ) : Cut :=
  ⟨xs.length+1,DiskSection.Alg.first (fun i => decide (lerp a b ⟨_,i⟩ ∉ xs))⟩

theorem fresh_cost (a b : ℚ) (xs : List ℚ) :
    SmallRat (xs.length+2) (fresh a b xs).depth.val :=
  testDepth_cost (fresh a b xs).i

theorem fresh_clear {a b : ℚ} (e : a ≠ b) (xs : List ℚ) :
    lerp a b (fresh a b xs) ∉ xs := by
  let u (i : Fin (xs.length+1)) := lerp a b ⟨_,i⟩
  let g (i : Fin (xs.length+1)) := decide (u i ∉ xs)
  have ok : ∃ i, g i = true := by
    by_contra! bad
    have mem (i) : u i ∈ xs := by simpa [g] using bad i
    choose f hf using fun i => List.mem_iff_get.mp (mem i)
    have inj : Function.Injective f := by
      intro i j t
      have eq := (hf i).symm.trans ((congrArg xs.get t).trans (hf j))
      have q := congrArg Rat.cast (α := ℚ) (β := ℝ) eq
      simp only [u,lerp_cast] at q
      exact testDepth_injective (blend_inj (by exact_mod_cast e) q)
    have no := Fintype.card_le_of_injective f inj
    simp at no
  exact of_decide_eq_true (hit g ok)

structure Input where
  a : ℚ
  b : ℚ
  c : ℚ
  mixed : Bool

structure Script where
  side : Cut
  toward : Cut
  u : Cut
  v : Cut
  w : Cut
  x : Cut
  y : Cut
  z : Cut

noncomputable def Input.read (f : Input) : Profile := ⟨f.a,f.b,f.c,f.mixed⟩
noncomputable def Script.read (p : Script) : Pattern :=
  ⟨p.side.depth,p.toward.depth,
    ⟨p.u.depth,p.v.depth,p.w.depth,p.x.depth,p.y.depth,p.z.depth⟩,fun _ _ => 1⟩

namespace Input
variable (f : Input) (p : Script)
def spread := f.a ≠ f.c ∨ f.b ≠ f.c
def d := lerp (lerp f.a f.b p.side) f.c p.toward
def u := lerp (f.d p) f.a p.u
def v := lerp (f.d p) f.b p.v
def w := if f.mixed then f.d p else lerp (f.d p) f.c p.w
def z := if f.mixed then f.d p else lerp (f.w p) f.c p.z
def x := lerp (f.w p) (f.u p) p.x
def y := lerp (f.w p) (f.v p) p.y
def mark : Row → ℚ
  | 0 => f.x p
  | 1 => f.u p
  | 2 => f.z p
  | 3 => f.v p
  | 4 => f.y p

theorem spread_iff : f.read.spread ↔ f.spread := by simp [spread,Profile.spread,read]

theorem d_cast : (f.d p:ℝ) = f.read.d p.read := by
  simp only [d,lerp_cast]; rfl

theorem mark_cast (m : Row) : (f.mark p m:ℝ) = f.read.mark p.read m := by
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) m with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [mark,x,y,z,u,v,w,d,apply_ite Rat.cast,lerp_cast]
    rfl

end Input
end VertexDecision.Cap.Patch.Select
