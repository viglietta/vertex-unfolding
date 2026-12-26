import VertexDecision.UniversalDistanceGlue
import VertexDecision.ChecksReady

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate)
open Ten.Contact (transverseAxis)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s : ℝ}
    {z : Slot} {i : Fin 8} {t : Build.Test}

theorem axial (a : Build.code Q z i = some (.check t)) : V z i = inward z i := by
  have v (j : Pole) : realPt (j.ray 1) = j.unit := by
    cases j <;> simp [realPt,Pole.ray,Pole.unit,Lock.E,Lock.N]
  have b := congrArg realPt (Wire.normal a true)
  rw [v,pole_out,ite_eq_left rfl,Lattice.neg_real,Lattice.side_ok] at b
  rw [V,firstPort,b,neg_neg]

theorem slant (a : Build.code Q z i = some (.check .slant)) :
    z.swap = false ∧ i.val ≤ 1 := by
  cases z <;> simp only [Build.code,Slot.swap,testPin,pair] at a ⊢
  all_goals repeat' first | contradiction | split at a | simp at a |
    (solve | exact ⟨trivial,by omega⟩)

theorem slope (a : Build.code Q z i = some (.check t)) :
    t.skew • U z i = Ten.Contact.incline i t • transverseAxis z i := by
  by_cases eq : t = .slant
  · subst t
    obtain ⟨v,k⟩ := slant a
    obtain ⟨l,_,r,_⟩ := axes_at z
    have w : i = 0 ∨ i = 1 := by omega
    rcases w with rfl|rfl <;>
      simp [l,r,Ten.Contact.incline,transverseAxis,Lock.Plate.tangentFrame,Trace.transverse,v,Slide.N]
  have h : t.skew = 0 := by cases t <;> first | rfl | contradiction
  simp [Ten.Contact.incline,h]

theorem gap (D : Design Q s) (live : z.used (n+3*m)) (a : Build.code Q z i = some (.check t)) :
    let w := inward z i - Ten.Contact.incline i t • transverseAxis z i
    let p := focus z i
    dot2 w (p + D.pos z.left) ≤
      dot2 w (p-t.rise (s^4) • inward z i + D.pos z.right) := by
  have h := D.pass live a
  rw [Design.Pass,axial a,slope a] at h
  dsimp only
  simp only [dot2,Design.diff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at h ⊢
  linarith only [h]

end VertexDecision.Universal.Supply
