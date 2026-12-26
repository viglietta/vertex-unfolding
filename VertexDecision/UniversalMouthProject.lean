import VertexDecision.UniversalMouthGrid

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples Box lead)
open VertexDecision.Universal.Wire (atPort)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {p q : Pt} {x : V2}

def cut (v c : V2) (d : ℝ) (S : Set V2) := ∀ x ∈ S, d ≤ dot2 v (x-c)

def beyond (a : Pole) (c : V2) (S : Set V2) : RodKind → Prop
  | .compare => cut a.unit c (23/8) S
  | .bar => cut a.unit c (487/8) S
  | .hinge => cut a.unit c (23/8) S ∨
      (cut a.unit c (7/8) S ∧ cut (east a).unit c 6 S)

theorem axial (a : Pole) (x y : V2) :
    |dot2 a.unit x - dot2 a.unit y| ≤ dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  cases a <;> simp [Pole.unit,Lock.E,Lock.N,dot2] <;>
    grind

theorem project (w : Port) (p q : Pt) :
    let c := realPt (atPort w p + atPort w q) - focus w.slot w.num
    dot2 (poleAt w).unit c = ((p+q).2:ℝ) ∧
    dot2 (east (poleAt w)).unit c = ((p+q).1:ℝ) := by
  rw [← Port.site w]
  unfold atPort
  cases poleAt w <;>
    simp [east,Pole.unit,Pole.ray,dot2,Lock.E,Lock.N,realPt,center] <;>
    constructor <;> ring

theorem bound {a : Pole} {c v : V2} {b : ℤ} {d : ℝ} {S : Set V2}
    (s : Box v (b/8) S) {k : ℤ}
    (e : dot2 a.unit (v-c) = k) {r : ℤ} (w : r ≤ 8*k-b) (f : d = r/8) :
    cut a.unit c d S := by
  have i : (r:ℝ) ≤ 8*(k:ℝ)-b := by exact_mod_cast w
  intro x hx
  have l := (abs_le.mp ((axial a x v).trans (s x hx))).1
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at e l ⊢
  linarith only [i,l,e,f]

theorem zone {w : Port} {b : ℤ} {r : RodKind} {S : Set V2}
    (a : Box (realPt (atPort w p + atPort w q)) (b/8) S) (g : guard r (p+q) b) :
    beyond (poleAt w) (focus w.slot w.num) S r := by
  obtain ⟨v,t⟩ := project w p q
  cases r <;> simp only [guard,beyond] at g ⊢
  · exact bound a v g (by norm_num)
  · rcases g with l|⟨l,k⟩
    · exact .inl (bound a v l (by norm_num))
    exact .inr ⟨bound a v l (by norm_num),bound a t k (by norm_num)⟩
  exact bound a v g (by norm_num)

end VertexDecision.Universal.Mouth
