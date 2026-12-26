import VertexDecision.GridSweep

namespace VertexDecision.Cap.Patch.GridSweep
open Flare Flare.Sections

variable {I J : Type} {n : ℕ}

abbrev Point := ℚ × ℚ × ℚ

structure Triangle where
  a : Point
  b : Point
  c : Point

structure Data (I J : Type) (n : ℕ) where
  base : I → Triangle
  top : I → Fin n → Point
  panel : J → Triangle

def Triangle.test (g : Triangle) (p : Point) : Bool :=
  let u := g.b-g.a
  let v := g.c-g.a
  let x := u.2.1*v.2.2-u.2.2*v.2.1
  let y := u.2.2*v.1-u.1*v.2.2
  let z := u.1*v.2.1-u.2.1*v.1
  decide (x*p.1+y*p.2.1+z*p.2.2-(x*g.a.1+y*g.a.2.1+z*g.a.2.2) ≠ 0)

def Triangle.facet (g : Triangle) (p : Point) : Fin 3 → Triangle
  | 0 => ⟨g.c,p,g.a⟩
  | 1 => ⟨p,g.a,g.b⟩
  | 2 => ⟨g.b,g.c,p⟩

def Data.score (g : Data I J n) : Score I J n := fun a i r e =>
  let t := match e with
    | .inl (k,j) => (g.base j).facet (g.top j (a j)) k
    | .inr j => g.panel j
  t.test (g.top i r)

noncomputable def xyz (p : Point) : V3 := ((p.1:ℝ),(p.2.1:ℝ),(p.2.2:ℝ))
noncomputable def Triangle.face (t : Triangle) : Form := plane (xyz t.a) (xyz t.b) (xyz t.c)

theorem Triangle.test_iff (g : Triangle) (p : Point) :
    g.test p = true ↔ g.face.atPt (xyz p) ≠ 0 := by
  simp only [test,decide_eq_true_eq,face,plane,Form.atPt,xyz,Prod.fst_sub,Prod.snd_sub]
  rw [← sub_eq_add_neg]
  norm_cast

structure Data.Legal (g : Data I J n) (f : I → Fin n → Frame) (L : J → Form) : Prop where
  first : ∀ i r, xyz (g.base i).a = (f i r).A
  second : ∀ i r, xyz (g.base i).b = (f i r).B
  third : ∀ i r, xyz (g.base i).c = (f i r).C
  apex : ∀ i r, xyz (g.top i r) = (f i r).D
  fixed : ∀ j, (g.panel j).face = L j

theorem Data.Legal.correct {g : Data I J n} {f : I → Fin n → Frame} {L : J → Form}
    (m : g.Legal f L) : Correct f L g.score := by
  rintro a i r (⟨k,j⟩|j)
  · change ((g.base j).facet (g.top j (a j)) k).test (g.top i r) = true ↔
      ((f j (a j)).ridge k).atPt (f i r).D ≠ 0
    rw [Triangle.test_iff,m.apex]
    rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl|rfl|rfl
    · simp only [Triangle.face,Triangle.facet,m.apex,m.first j (a j),m.third j (a j),
        Frame.ridge,Frame.beta,coord,ratio_eval,div_ne_zero_iff]
      exact ⟨fun t => ⟨t,(f j (a j)).offB⟩,And.left⟩
    · simp only [Triangle.face,Triangle.facet,m.apex,m.first j (a j),m.second j (a j),
        Frame.ridge,Frame.gamma,coord,ratio_eval,div_ne_zero_iff]
      exact ⟨fun t => ⟨t,(f j (a j)).offC⟩,And.left⟩
    simp only [Triangle.face,Triangle.facet,m.apex,m.second j (a j),m.third j (a j),
      Frame.ridge,Frame.alpha,coord,ratio_eval,div_ne_zero_iff]
    exact ⟨fun t => ⟨t,(f j (a j)).offA⟩,And.left⟩
  change (g.panel j).test (g.top i r) = true ↔ (L j).atPt (f i r).D ≠ 0
  rw [Triangle.test_iff,m.apex,m.fixed]

end VertexDecision.Cap.Patch.GridSweep
