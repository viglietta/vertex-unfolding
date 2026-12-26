import VertexDecision.LinearTransfer
import VertexDecision.TwinVector
import VertexDecision.LowerSafe
import VertexDecision.Altitude

noncomputable section
namespace VertexDecision
open Flare Plane
open scoped Classical

variable {s : Seeds} {n N : ℕ} {a b c x a' b' c' x' : V2}

theorem Twin2.turn (p : Twin2 s n a a') (q : Twin2 s n b b') (u : Twin2 s n c c') :
    Twin s (8*n+5) (Cell.turn a b c) (Cell.turn a' b' c') := by
  have d := q.sub p
  have e := u.sub p
  exact ((d.1.mul e.2).sub (d.2.mul e.1)).mono (by omega)

theorem Twin2.faces (p : Twin2 s n a a') (q : Twin2 s n b b') (u : Twin2 s n x x')
    (h : Agrees s N) (e : 8*n+5 ≤ N) (f : Cell.Faces a b x) : Cell.Faces a' b' x' :=
  ⟨((u.turn p q).pos h e).mp f.1,
    (((q.sub p).dot (u.sub p)).pos h (by omega)).mp f.2.1,
    (((p.sub q).dot (u.sub q)).pos h (by omega)).mp f.2.2⟩

theorem Twin2.balanced (p : Twin2 s n a a') (q : Twin2 s n b b')
    (r : Twin2 s n c c') (u : Twin2 s n x x') (h : Agrees s N) (e : 8*n+5 ≤ N)
    (f : Cell.Balanced a b c x) : Cell.Balanced a' b' c' x' :=
  ⟨p.faces q u h e f.1,q.faces r u h e f.2.1,r.faces p u h e f.2.2⟩

namespace Slice

variable {V : Type} {Y Z : V → V2} {S T : Set V}

private def unitSign : S ⊕ T → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
private def signedPoint (Y : V → V2) : S ⊕ T → V2 :=
  Sum.elim (fun i => Y i.val) (fun i => -Y i.val)

private theorem witness : Strict Y S T ↔ ∃ x y z : ℝ, ∀ i : S ⊕ T,
    0 < (signedPoint Y i).1*x+(signedPoint Y i).2*y+unitSign i*z+(0:ℝ) := by
  constructor
  · rintro ⟨n,c,p,q⟩
    refine ⟨n.1,n.2,c,?_⟩
    rintro (i|i)
    · have e := p i.val i.property
      simp only [dot2] at e
      simp [signedPoint,unitSign]
      linarith
    have e := q i.val i.property
    simp only [dot2] at e
    simp [signedPoint,unitSign]
    linarith
  rintro ⟨x,y,z,e⟩
  refine ⟨(x,y),z,fun i hi => ?_,fun i hi => ?_⟩
  · have k := e (.inl ⟨i,hi⟩)
    simp [signedPoint,unitSign] at k
    simp [dot2]
    linarith
  have k := e (.inr ⟨i,hi⟩)
  simp [signedPoint,unitSign] at k
  simp [dot2]
  linarith

theorem Strict.twin [Finite V] (f : Strict Y S T) (p : ∀ i, Twin2 s n (Y i) (Z i))
    (h : Agrees s N) (e : 1000*(n+1) ≤ N) : Strict Z S T := by
  have point (i : S ⊕ T) : Twin2 s n (signedPoint Y i) (signedPoint Z i) := by
    cases i with
    | inl j => exact p j.val
    | inr j => exact (p j.val).neg
  have coeff (i : S ⊕ T) : Twin s n (unitSign i) (unitSign i) := by
    cases i with
    | inl j => exact (Twin.one n).neg
    | inr j => exact Twin.one n
  apply witness.mpr
  exact linear3 (fun _ => true) (fun i => (point i).1) (fun i => (point i).2)
    coeff (fun _ => Twin.zero n) (h.mono e) (witness.mp f)

end Slice
end VertexDecision
