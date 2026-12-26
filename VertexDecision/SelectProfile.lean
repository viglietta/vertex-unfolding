import VertexDecision.SelectCut

namespace VertexDecision.Cap.Patch.Select.Input

variable (f : Input) (S : List ℚ)

def sideCut := fresh f.a f.b [f.c]

theorem side_clear (e : f.spread) : lerp f.a f.b f.sideCut ≠ f.c := by
  by_cases p : f.a = f.b
  · have k : lerp f.a f.b f.sideCut = f.a := by rw [p];unfold lerp;ring
    rw [k]
    exact e.elim id (fun y => p.symm ▸ y)
  simpa [sideCut] using fresh_clear p [f.c]

def run : Script :=
  let s := f.sideCut
  let t := fresh (lerp f.a f.b s) f.c (f.a::f.b::f.c::S)
  let D := lerp (lerp f.a f.b s) f.c t
  let w := fresh D f.c (D::f.a::f.b::f.c::S)
  let W := if f.mixed then D else lerp D f.c w
  let z := fresh W f.c (W::D::S)
  let Z := if f.mixed then D else lerp W f.c z
  let u := fresh D f.a (W::Z::S)
  let U := lerp D f.a u
  let v := fresh D f.b (W::U::Z::S)
  let V := lerp D f.b v
  let x := fresh W U (V::U::Z::S)
  let X := lerp W U x
  let y := fresh W V (X::V::U::Z::S)
  ⟨s,t,u,v,w,x,y,z⟩

theorem run_cost : Profile.Cost (S.length+6) (f.run S).read := by
  let p := f.run S
  let D := f.d p
  let W := f.w p
  let Z := f.z p
  let U := f.u p
  let V := f.v p
  let X := f.x p
  refine ⟨(fresh_cost f.a f.b [f.c]).mono (by simp),
    (fresh_cost (lerp f.a f.b f.sideCut) f.c (f.a::f.b::f.c::S)).mono (by simp),
    (fresh_cost D f.a (W::Z::S)).mono (by simp),
    (fresh_cost D f.b (W::U::Z::S)).mono (by simp),
    fresh_cost D f.c (D::f.a::f.b::f.c::S),
    (fresh_cost W U (V::U::Z::S)).mono (by simp),
    fresh_cost W V (X::V::U::Z::S),
    (fresh_cost W f.c (W::D::S)).mono (by simp)⟩

theorem run_order (e : f.spread) :
    let p := f.run S
    f.d p ∉ S ∧ f.u p ∉ f.z p :: S ∧ f.v p ∉ f.u p :: f.z p :: S ∧
    f.x p ∉ f.v p :: f.u p :: f.z p :: S ∧ f.y p ∉ f.x p :: f.v p :: f.u p :: f.z p :: S ∧
    f.z p ∉ S := by
  intro p
  have a : f.d p ∉ f.a::f.b::f.c::S := fresh_clear (f.side_clear e) _
  simp only [List.mem_cons,not_or] at a
  have dc := a.2.2.1
  have wc : f.w p ≠ f.c := by
    unfold w
    split
    · exact dc
    exact fun k => fresh_clear dc (f.d p::f.a::f.b::f.c::S)
      (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr
      (.inr (List.mem_cons.mpr (.inl k))))))))
  have z : f.z p ∉ S := by
    unfold z
    split
    · exact a.2.2.2
    exact fun k => fresh_clear wc (f.w p::f.d p::S)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k))
  have b : f.u p ∉ f.w p::f.z p::S := fresh_clear a.1 _
  have c : f.v p ∉ f.w p::f.u p::f.z p::S := fresh_clear a.2.1 _
  rw [List.mem_cons,not_or] at b c
  exact ⟨a.2.2.2,b.2,c.2,fresh_clear (Ne.symm b.1) _,fresh_clear (Ne.symm c.1) _,z⟩

theorem run_correct (e : f.spread) :
    let p := f.run S
    f.d p ∉ S ∧ Function.Injective (f.mark p) ∧ ∀ m, f.mark p m ∉ S := by
  intro p
  have u := f.run_order S e
  change f.d p ∉ S ∧ f.u p ∉ f.z p :: S ∧ f.v p ∉ f.u p :: f.z p :: S ∧
    f.x p ∉ f.v p :: f.u p :: f.z p :: S ∧ f.y p ∉ f.x p :: f.v p :: f.u p :: f.z p :: S ∧
    f.z p ∉ S at u
  simp only [List.mem_cons,not_or] at u
  have cases := (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4)
  refine ⟨u.1,?_,?_⟩
  · intro i j
    rcases cases i with rfl|rfl|rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl|rfl|rfl <;>
      simp only [mark] <;> grind
  intro m
  rcases cases m with rfl|rfl|rfl|rfl|rfl <;> simp only [mark] <;> grind

end VertexDecision.Cap.Patch.Select.Input
