import VertexDecision.UniversalMouthProject

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples Box lead sheetArea Routed SameRegion)
open VertexDecision.Universal.Wire (atPort way orig goal)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {p q : Pt} {s : ℝ} {D : Design Q s} {M : Wire.Sheet u h Q → Motion}

theorem raw (e : Wire.Extra u h Q) :
    let t := (lead e).1
    beyond (poleAt t.port) (focus t.port.slot t.port.num)
      (samples u (Wire.parts u h e)) t.kind := by
  rcases e with ⟨t,_|_⟩|l
  · apply zone (w:=t.1.port) _ (path t.1.kind t.1.left t.2).2
    simp only [Int.cast_one]
    exact link_box h (Wire.edge t)
  · apply zone (w:=t.1.port) _ (path t.1.kind t.1.left t.2).1
    have f (p : Pt) : realPt (p+p) = center p := by
      ext <;> simp [realPt,center] <;> ring
    rw [f,show ((8:ℤ):ℝ)/8 = 1 by norm_num]
    exact Distance.tile_box h _ _
  apply zone (w:=(Wire.onTap l).port) _
    (joint (Wire.onTap l).kind (Wire.onTap l).left (Wire.key l))
  simp only [Int.cast_one]
  exact link_box h (Wire.finish l)

theorem move {v c y : V2} {d : ℝ} {S : Set V2} {f : Motion}
    (a : cut v c d S) (e : ∀ x, f.go x = x+y) :
    cut v (c+y) d (f.go '' S) := by
  rintro _ ⟨x,m,rfl⟩
  rw [e,add_sub_add_right_eq_sub]
  exact a x m

theorem sent (r : Routed D M) (e : Wire.Extra u h Q) :
    let t := (lead e).1
    beyond (poleAt t.port) (focus t.port.slot t.port.num + D.pos t.port.owns)
      (sheetArea M (.inl (.inr e))) t.kind := by
  have k := r.frame (.inr e)
  have a := raw e
  dsimp only at a ⊢
  cases eq : (lead e).1.kind <;> rw [eq] at a
  · exact move a k
  · exact Or.imp (fun v => move v k) (fun w => ⟨move w.1 k,move w.2 k⟩) a
  exact move a k

end VertexDecision.Universal.Mouth
