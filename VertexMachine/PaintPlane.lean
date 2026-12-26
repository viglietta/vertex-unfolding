import VertexMachine.PaintInterface
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision Cap Cap.Patch Cap.Patch.Select
namespace VertexMachine.Paint
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
open Board (sum prod Small)
open Param (XY constant)
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}
  {V T P I J : A → Type}
  {v : ∀ x, V x → Word} {t : ∀ x, T x → Word} {p : ∀ x, P x → Word}
  {e : ∀ x, I x → Word} {f : ∀ x, J x → Word}
  {q : ∀ x, Recipe (V x) (T x) (P x) (I x) (m x)} {h : ∀ x, Header (V x) (T x) (P x)}

variable {a b g : A → Select.Point} {z y : A → ℚ} {s : A → Bool}

theorem xyIn (h : Fast w (fun x => xy (a x))) : XY w a := ⟨left h,right h⟩
theorem xyOut (h : XY w a) : Fast w (fun x => xy (a x)) := h.x.pair h.y

theorem addXY (h : XY w a) (l : XY w b) : XY w (fun x => a x + b x) :=
  ⟨addQ h.x l.x,addQ h.y l.y⟩
theorem subXY (h : XY w a) (l : XY w b) : XY w (fun x => a x - b x) :=
  ⟨subQ h.x l.x,subQ h.y l.y⟩
theorem smulXY (h : Qval w z) (l : XY w a) : XY w (fun x => z x • a x) :=
  ⟨mulQ h l.x,mulQ h l.y⟩
theorem dotT (h : XY w a) (l : XY w b) : Qval w (fun x => dot (a x) (b x)) :=
  addQ (mulQ h.x l.x) (mulQ h.y l.y)
theorem distT (h : XY w a) (l : XY w b) : Qval w (fun x => Select.dist (a x) (b x)) :=
  dotT (subXY l h) (subXY l h)

theorem branchQ (r : Bit w s) (h : Qval w z) (l : Qval w y) :
    Qval w (fun x => if s x then z x else y x) := by
  apply (r.branch h l).change
  intro x; dsimp only; split <;> rfl

theorem leXY (p : Qval w z) (q : Qval w y) (h : XY w a) (l : XY w b) :
    XY w (fun x => if z x ≤ y x then a x else b x) := by
  apply xyIn
  apply ((Param.less q p).branch (xyOut l) (xyOut h)).change
  intro x
  by_cases he : z x ≤ y x <;> simp [he,← not_le]

theorem absQ (h : Qval w z) : Qval w (fun x => |z x|) :=
  (Param.maxQ h (Param.negQ h)).change fun _ => congrArg ratWord abs_eq_max_neg.symm

theorem centerT (h : XY w a) (l : XY w b) (r : XY w g) :
    XY w (fun x => Select.center (a x) (b x) (g x)) :=
  smulXY (constant (2:ℚ)⁻¹) (addXY r (addXY h (smulXY
    (divQ (dotT (subXY l h) (subXY r h)) (distT h l)) (subXY l h))))

theorem balancedT (h : XY w a) (l : XY w b) (r : XY w g) :
    XY w (fun x => balanced (a x) (b x) (g x)) :=
  leXY (distT h r) (distT h l)
    (leXY (distT l r) (distT h l) (centerT h l r) (centerT l r h))
    (leXY (distT l r) (distT h r) (centerT r h l) (centerT l r h))

theorem chooseCenterT (u : Len w n) (v : Len w m) {i : ∀ x, Fin (m x)}
    (l : Ix w i) (aa : XY w a) (bb : XY w b) (cc : XY w g) :
    XY w (fun x => chooseCenter (n x) (i x) (a x) (b x) (g x)) := by
  have k := Len.times 24 (u.add (Len.const 1))
  have r := Param.inverseQ (Param.twoQ (Len.times 2 ((Len.times 8 k).add (Len.const 5))))
  have t := divQ (addQ (Param.castQ l) (constant 1)) (addQ (Param.castQ v) (constant 1))
  have d := balancedT aa bb cc
  exact ⟨addQ d.x (mulQ t r),d.y⟩

theorem wallAtT {r : A → ℚ} (aa : XY w a) (bb : XY w b) (cc : XY w g)
    (u : Qval w z) (d : Qval w y) (k : Qval w r) :
    Fast w (fun x => wall (wallAt (a x) (b x) (g x) (z x) (y x) (r x))) := by
  have l := subXY bb aa
  have p := subXY cc aa
  have t := divQ (subQ (mulQ l.x p.y) (mulQ l.y p.x)) (mulQ (dotT l l) (subQ u d))
  exact (xyOut aa).pair ((xyOut l).pair (((mulQ t (Param.negQ l.y)).pair (mulQ t l.x)).pair k))

theorem fitT {a : A → Select.Wall} (p : Fast w (fun x => wall (a x))) (b i : Bool)
    (u : Qval w z) (r : Qval w y) :
    XY w (fun x => ((a x).fit b i (z x) (y x)).1) ∧
    Qval w (fun x => ((a x).fit b i (z x) (y x)).2) := by
  have j := xyIn (left p)
  have v := xyIn (left (right p))
  have s := xyIn (left (right (right p)))
  have f := mulQ (right (right (right p))) u
  let t (x : A) := let h := (a x).rate*z x
                   if b then 1-(if i then h else h+h^2) else (if i then h+h^2 else h)
  have g : Qval w t := by
    have e := addQ f (Param.powQ f 2)
    cases b <;> cases i
    · exact f
    · exact e
    · exact subQ (constant 1) e
    · exact subQ (constant 1) f
  have d := mulQ (Param.negQ u) (addQ (constant 1) (mulQ (mulQ r g) (subQ (constant 1) g)))
  exact ⟨addXY (addXY j (smulXY g v)) (smulXY d s),d⟩

end
end VertexMachine.Paint
