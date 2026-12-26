import VertexDecision.UniversalSupplyCheck

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (unit rate Member)
open VertexDecision.Universal.Distance (shiftMotion)

variable {d : ℝ} {x y : V2} {u : ℤ}

theorem swing (hd : 0 < d) (k : sq2 x = 2*d^2) (p : V2) :
    ∃ m : Motion, m.go 0 = p ∧ m.go (d,-d) = p+x := by
  let a := (x.1-x.2)/(2*d)
  let b := (x.1+x.2)/(2*d)
  have t : a*a+b*b = 1 := by
    unfold a b
    simp only [sq2,dot2] at k
    field_simp
    nlinarith
  have h : Slide.Axes (a,b) (-b,a) := by
    constructor <;> simp only [sq2,dot2] <;> linarith
  refine ⟨⟨p,_,_,h⟩,by simp [Motion.go_zero],?_⟩
  ext <;> simp [Motion.go,Lock.Plate.world,Lock.place,a,b] <;> field_simp <;> ring

structure Elbow (u : ℤ) (p q : V2) where
  joint : V2
  first : Motion
  last : Motion
  headPin : first.go 0 = p
  leftPin : first.go (realPt (Member.diag u)) = joint
  rightPin : last.go 0 = joint
  lowPin : last.go (realPt (Member.diag u)) = q
  above : q.2 < joint.2
  below : joint.2 < p.2
  offset : |joint.1-p.1| ≤ 2*(Lattice.square u:ℝ)

theorem bent {p q : V2} (hd : 0 < (Lattice.square u:ℝ))
    (hx : |q.1-p.1| ≤ (Lattice.square u:ℝ)/100)
    (hy : |q.2-p.2+2*(Lattice.square u:ℝ)| ≤ (Lattice.square u:ℝ)/100) :
    Nonempty (Elbow u p q) := by
  obtain ⟨b,f,g,l,r⟩ := Slide.bend_exists (p:=q-p) hd hx hy
  obtain ⟨a,w,k⟩ := swing hd f p
  obtain ⟨c,v,t⟩ := swing hd g (p+b)
  have eq : realPt (Member.diag u) = ((Lattice.square u:ℝ),-(Lattice.square u:ℝ)) := by
    simp [realPt,Member.diag]
  refine ⟨⟨p+b,a,c,w,eq ▸ k,v,?_,?_,?_,?_⟩⟩
  · rw [eq,t]
    abel
  all_goals simp only [Prod.fst_add,Prod.snd_add,abs_le] at l r hx hy ⊢
  all_goals first | constructor <;> linarith | linarith

theorem translate (u : ℤ) (r : V2) (p : XY) :
    (shiftMotion u r).go (realPt p) = realPt p + unit u • r := by
  simp [shiftMotion,Motion.go,Lock.Plate.world,Lock.place,Lock.E,Lock.N,add_comm]

end VertexDecision.Universal.Supply
