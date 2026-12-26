import VertexMachine.PrintRows
import VertexMachine.Parameters
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
open DiskMap
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}

private theorem findCode_spec {X : Type} (l : List X) (p : X → Bool) (out : Option X → Word) :
    (if (rep (l.filter p).length).headD false then
      firstWord (encodeList ((l.filter p).map fun i => out (some i))) else out none) =
    out (l.find? p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a
    · simpa only [List.filter_cons,List.find?,e,Bool.false_eq_true,ite_false] using ih
    · simp [List.find?,e,rep,List.replicate_succ,encodeList]

theorem findCode {X : A → Type} {l : ∀ x, List (X x)} {c : ∀ x, X x → Word}
    (xs : Rows w l c) {p : ∀ x, X x → Bool} {out : ∀ x, Option (X x) → Word}
    (ok : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Bit v (fun x => p (j x) (i x)))
    (none : Fast w (fun x => out x Option.none))
    (yes : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Fast v (fun x => out (j x) (some (i x)))) :
    Fast w (fun x => out x ((l x).find? (p x))) := by
  have r := Rows.transform (Rows.filter xs ok) (d:=fun x i => out x (some i)) yes
  have test := (Rows.size r).sign
  refine (test.branch (r.call firstWord_polyTime) none).change fun x => ?_
  exact findCode_spec (l x) (p x) (out x)

theorem chooseCode {X : A → Type} {l : ∀ x, List (X x)} {c : ∀ x, X x → Word}
    {z : ∀ x, X x} (xs : Rows w l c) (d : Fast w (fun x => c x (z x)))
    {p : ∀ x, X x → Bool}
    (ok : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Bit v (fun x => p (j x) (i x))) :
    Fast w (fun x => c x (Alg.choose (z x) (l x) (p x))) :=
  findCode xs (out:=fun x i => c x (i.getD (z x))) ok d (fun _ _ _ p => p)

theorem allSmall {D : Type} (l : List D) {p : A → D → Bool} (s : ∀ i, Bit w (fun x => p x i)) :
    Bit w (fun x => l.all (p x)) := by
  induction l with
  | nil => exact Fast.const [true]
  | cons a l ih => exact band (s a) ih

theorem firstSmall {n : ℕ} {p : A → Fin (n+1) → Bool} (s : ∀ i, Bit w (fun x => p x i)) :
    Small w (fun x => Alg.first (p x)) := by
  unfold Alg.first
  generalize List.finRange (n+1) = l
  induction l with
  | nil => exact Small.const _
  | cons a l ih =>
    refine (Small.branch (s a) (Small.const a) ih).change fun x => ?_
    cases e : p x a <;> simp [Alg.choose,List.find?,e]

theorem ratInj : Function.Injective ratWord := by
  intro a b e
  have h := ratWord_represents a
  rw [e] at h
  have q := ratWord_represents b
  generalize ratWord b = y at h q
  obtain ⟨s,n,d,rfl,_,rfl⟩ := h
  obtain ⟨s',n',d',he,_,rfl⟩ := q
  obtain ⟨e1,e2⟩ := Source.pair_inj he
  obtain ⟨e3,e4⟩ := Source.pair_inj e2
  have e5 : s = s' := by simpa using e1
  subst e5; subst e3; subst e4; rfl

def xyz (p : Alg.P) := prod ratWord (prod ratWord ratWord) p

theorem xyzInj : Function.Injective xyz :=
  Source.prod_inj ratInj (Source.prod_inj ratInj ratInj)

theorem toCode {p : A → Alg.P} (h : QXYZ w p) :
    Fast w fun x => xyz (p x) := h.x.pair (h.y.pair h.z)

theorem fromCode {p : A → Alg.P} (h : Fast w (fun x => xyz (p x))) :
    QXYZ w p := by
  unfold xyz prod at h
  exact ⟨left h,left (right h),right (right h)⟩

theorem chooseXYZ {D : Type} {i : A → D} (s : Small w i) {p : D → A → Alg.P}
    (h : ∀ k, QXYZ w (p k)) : QXYZ w fun x => p (i x) x :=
  fromCode (s (fun k x => xyz (p k x)) (fun k => toCode (h k)))

theorem neZero {a : A → Alg.Q} (h : Qval w fun x => (a x).val) :
    Bit w (fun x => (a x).nz) := by
  refine (bneg (h.eq (constant 0))).change fun x => ?_
  simp [Alg.Q.nz,ratInj.eq_iff]

abbrev Vals (w : A → Word) (p : A → Alg.T) := QXYZ w (fun x => Alg.output (p x))
abbrev V (w : A → Word) (p : A → Alg.Q) := Qval w (fun x => (p x).val)

theorem orient {a b c : A → Alg.T} (s : Vals w a) (t : Vals w b) (u : Vals w c) :
    V w fun x => Alg.orient (a x) (b x) (c x) :=
  subQ (mulQ (subQ t.x s.x) (subQ u.y s.y)) (mulQ (subQ t.y s.y) (subQ u.x s.x))

theorem rise {a b c : A → Alg.T} (s : Vals w a) (t : Vals w b) (u : Vals w c) :
    V w fun x => Alg.rise (a x) (b x) (c x) :=
  subQ (mulQ (subQ t.x s.x) (subQ u.z s.z)) (mulQ (subQ t.z s.z) (subQ u.x s.x))
end Print

end
end VertexMachine
