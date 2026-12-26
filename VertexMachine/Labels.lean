import VertexMachine.Surface
import VertexMachine.Formula
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h : (x : A) → Fin (f x)}

def label (f v : ℕ) (s : Names (Fin f) (Fin v)) : ℕ := (VertexDecision.number f v s).val

abbrev rule (f v : A → ℕ) (x : A) := label (f x) (v x)

theorem matchIx (p : Ix w i) (q : Ix w j) : Bit w (fun x => decide (i x = j x)) := by
  apply Fast.change (eqNat p q)
  intro x
  simp [Fin.ext_iff]

theorem inside {l : (x : A) → List (Fin (v x))} (s : Indices w l) (p : Ix w i) :
    Bit w (fun x => decide (i x ∈ l x)) := by
  have d := Rows.any s (d:=fun x k => decide (i x = k))
    (fun j z e t => matchIx (i:=fun b => i (j b)) (j:=z) (p.via j e) t)
  apply d.change
  intro x
  congr 1
  rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
  simp

theorem common {l k : (x : A) → List (Fin (v x))} (s : Indices w l) (t : Indices w k) :
    Indices w (fun x => (l x).filter fun z => decide (z ∈ k x)) :=
  Rows.filter s (d:=fun x z => decide (z ∈ k x))
    (fun j i e p => inside (i:=i) (Rows.via t j e) p)

theorem faceVars (s : Access w a) :
    Len w fun x => f x * (v x * 2) := s.faces.mul (s.verts.mul (Len.const 2))

theorem allVars (s : Access w a) :
    Len w fun x => labels (f x) (v x) :=
  (faceVars s).add (s.faces.add (s.faces.mul (s.faces.mul (Len.const 3))))

theorem xyT (s : Access w a) (p : Ix w g) (q : Ix w i) (b : Bool) :
    ExprTime w (rule f v) fun x => .var (.inl (g x,i x,b)) := by
  apply varT
  exact ((Len.const (finTwoEquiv.symm b).val).add ((Len.const 2).mul q)).add
    ((s.verts.mul (Len.const 2)).mul p)

theorem rankT (s : Access w a) (p : Ix w g) :
    ExprTime w (rule f v) fun x => rnk (g x) := by
  unfold rnk
  apply varT
  exact (faceVars s).add p

theorem lineT (s : Access w a) (p : Ix w g) (q : Ix w h) (b : Fin 3) :
    ExprTime w (rule f v) fun x => .var (.inr (.inr (g x,h x,b))) := by
  apply varT
  exact (faceVars s).add (s.faces.add (((Len.const b.val).add ((Len.const 3).mul q)).add
    ((s.faces.mul (Len.const 3)).mul p)))

theorem rigidT (s : Access w a) (p : Ix w g) (q : Ix w i) (d : Ix w j) :
    ClauseTime w (rule f v) fun x => rigid (a x).coord (g x) (i x) (j x) := by
  have delta (b : Bool) := subT (xyT s p q b) (xyT s p d b)
  exact eqT (addT (mulT (delta false) (delta false)) (mulT (delta true) (delta true)))
    (intT ((s.atPoint q).dist (s.atPoint d)))

theorem rayT (s : Access w a) (p : Ix w g) (q : Ix w h) {e : (x : A) → Fin (f x)}
    (r : Ix w e) (d : Ix w i) :
    ExprTime w (rule f v) fun x => dot (nrm (g x) (h x)) (xy (e x) (i x)) :=
  addT (mulT (lineT s p q 0) (xyT s r d false)) (mulT (lineT s p q 1) (xyT s r d true))

end
end VertexMachine
