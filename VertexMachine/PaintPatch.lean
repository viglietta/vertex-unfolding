import VertexMachine.PaintBatch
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
variable {a b y : A → Space} {s : A → Bool} {z : A → ℚ}
  {g d0 : A → GridSweep.Triangle} {pa : A → PatchUnit} {o : ∀ x, I x → Bool}
  {i : ∀ x, I x} {N : A → ℕ} {k : ∀ x, Fin (N x)}

structure TriT (w : A → Word) (g : A → GridSweep.Triangle) : Prop where
  a : QXYZ w (fun x => (g x).a)
  b : QXYZ w (fun x => (g x).b)
  c : QXYZ w (fun x => (g x).c)

structure PatchT (w : A → Word) (a : A → PatchUnit) : Prop where
  base : TriT w (fun x => (a x).base)
  script : ScriptT w (fun x => (a x).script)
  z : Qval w (fun x => (a x).z)
  mixed : Bit w (fun x => (a x).mixed)
  r : Qval w (fun x => (a x).r)

theorem branch3 (e : Bit w s) (h : QXYZ w a) (l : QXYZ w b) :
    QXYZ w (fun x => if s x then a x else b x) := by
  apply Print.fromCode
  apply (e.branch (Print.toCode h) (Print.toCode l)).change
  intro x
  split <;> rfl

theorem averageT (h : QXYZ w a) (l : QXYZ w b) (r : Qval w z) :
    QXYZ w (fun x => average (a x) (b x) (z x)) := by
  have f := subQ (constant 1) r
  exact ⟨addQ (mulQ f h.x) (mulQ r l.x), addQ (mulQ f h.y) (mulQ r l.y),
    addQ (mulQ f h.z) (mulQ r l.z)⟩

theorem triangleT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n)
    {z : ∀ x, Cap.Triangle (V x) (T x) (P x)} (c : Fast w fun x => tri (v x) (t x) (p x) (z x)) :
    TriT w (fun x => (h x).triangle (q x) (n x) (z x)) := by
  have y := locationT a b r
  exact ⟨Print.fromCode (y.get (liftHigh (v:=v) (left c))),
    Print.fromCode (y.get (liftHigh (v:=v) (left (right c)))),
    Print.fromCode (y.get (right (right c)))⟩

theorem baseT (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h) (r : Len w n)
    (l : Lookup w e (fun x i => [o x i])) (d : Fast w fun x => e x (i x)) :
    TriT w (fun x => (h x).base (q x) (n x) (o x) (i x)) := by
  have y := triangleT a b r (a.triangle.get d)
  have c := l.get d
  have j := branch3 c y.b y.a
  have k := branch3 c y.a y.b
  constructor
  · apply Print.fromCode; apply (Print.toCode j).change
    intro x; simp only [Header.base]; split <;> rfl
  · apply Print.fromCode; apply (Print.toCode k).change
    intro x; simp only [Header.base]; split <;> rfl
  · apply Print.fromCode; apply (Print.toCode y.c).change
    intro x; simp only [Header.base]; split <;> rfl

theorem patchT [∀ x, DecidableEq (I x)] (a : RecipeTime w v t p e q) (b : HeaderTime w v t p h)
    (r : Len w n) (l : Lookup w e (fun x i => [o x i])) (d : Fast w fun x => e x (i x))
    (z : Len w N) (u : Ix w k) :
    PatchT w (fun x => (h x).patch (q x) (n x) (o x) (i x) (k x)) := by
  have leftBit : Bit w (fun x => ((q x).tri (i x)).c.isLeft) := by
    apply (bneg (right (right (a.triangle.get d))).sign).change
    intro x; dsimp only; cases ((q x).tri (i x)).c <;> rfl
  have y := mulQ b.rate (addQ (Param.castQ u) (constant 1))
  have x := addQ (topT b) (divQ y (addQ (Param.castQ z) (constant 1)))
  exact ⟨baseT a b r l d,(scriptsT a r l).get d,x,leftBit,b.rate⟩

theorem apexT (h : PatchT w pa) : QXYZ w (fun x => (pa x).apex) := by
  have a := averageT h.base.a h.base.b (cutQ (left h.script))
  have b := averageT a h.base.c (cutQ (left (right h.script)))
  exact ⟨b.x,b.y,h.z⟩

theorem rawT (h : PatchT w pa) (j : Knot) : QXYZ w (fun x => (pa x).raw j) := by
  have a := apexT h
  have l := averageT a h.base.a (cutQ (left (right (right h.script))))
  have r := averageT a h.base.b (cutQ (left (right (right (right h.script)))))
  have v := right (right (right (right h.script)))
  have d := averageT a h.base.c (branchQ h.mixed h.r (cutQ (left v)))
  cases j with
  | inl i =>
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h.base.a
    · exact h.base.b
    · exact h.base.c
  | inr i =>
    rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with rfl|rfl|rfl|rfl|rfl
    · exact averageT d l (cutQ (left (right v)))
    · exact l
    · exact averageT d h.base.c (branchQ h.mixed h.r (cutQ (right (right (right v)))))
    · exact r
    · exact averageT d r (cutQ (left (right (right v))))

theorem clipT (h : PatchT w pa) (d : Qval w z) (j : Row) (l : Fin 3) :
    QXYZ w (fun x => (pa x).clip (z x) j l) := by
  have f : Qval w (fun x => if (pa x).mixed ∧ j=2 ∧ l=0 then (pa x).r else 1) := by
    by_cases e : j=2 ∧ l=0
    · simpa [e] using branchQ h.mixed h.r (constant 1)
    · simpa [e] using (constant (w:=w) 1)
  exact averageT (rawT h (.inr j)) (rawT h (ray j l)) (mulQ f d)

end
end VertexMachine.Paint
