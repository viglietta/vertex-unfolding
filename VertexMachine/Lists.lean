import VertexMachine.Words
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {n : A → ℕ} {u : B → Word}

abbrev Rows (w : A → Word) {X : A → Type} (l : (x : A) → List (X x))
    (c : (x : A) → X x → Word) := Fast w (fun x => encodeList ((l x).map (c x)))

def key {k : ℕ} (a : Fin k) := rep a.val

abbrev Indices (w : A → Word) {k : A → ℕ} (l : (x : A) → List (Fin (k x))) :=
  Rows w l (fun _ => key)

theorem enum (h : Len w n) : Indices w (fun x => List.finRange (n x)) := by
  refine (h.call rangeW_polyTime).change fun x => ?_
  rw [rangeW_spec,← enum_eq,List.map_map]
  rfl

variable {X : A → Type} {l : (x : A) → List (X x)} {c : (x : A) → X x → Word}

theorem Rows.via (h : Rows w l c) (j : B → A) (v : Fast u (fun x => w (j x))) :
    Rows u (fun x => l (j x)) (fun x => c (j x)) := Fast.via h j v

theorem Rows.transform (h : Rows w l c) {d : (x : A) → X x → Word}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Fast v (fun x => d (j x) (i x))) : Rows w l d := by
  let input : (Σ x, X x) → Word := fun t => pairWords (w t.1) (c t.1 t.2)
  have q := s (v:=input) Sigma.fst Sigma.snd (left (Fast.self input)) (right (Fast.self input))
  obtain ⟨g,p,e⟩ := q
  refine (((Fast.self w).pair h).call (mapWith_polyTime _ p)).change fun x => ?_
  rw [mapWith_spec,List.map_map]
  exact congrArg encodeList (congrArg (List.map · (l x)) (funext fun a => e ⟨x,a⟩))

theorem Rows.collect (h : Rows w l c) :
    Fast w (fun x => (l x).flatMap (c x)) :=
  (h.call combine_time).change fun _ => (combine_ok _).trans List.flatMap_def.symm

theorem Rows.size (h : Rows w l c) : Len w fun x => (l x).length := by
  have k := Rows.transform h (d:=fun _ _ => [true]) (fun _ _ _ _ => Fast.const _)
  apply Fast.change (Rows.collect k)
  intro x
  dsimp only
  induction l x with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,ih,List.length_cons,rep,rep,List.replicate_succ];rfl

open SectionF.RegisteredIteration

theorem Rows.pick (h : Rows w l c) (i : (x : A) → Fin (l x).length)
    (j : Len w (fun x => (i x).val)) : Fast w fun x => c x ((l x).get (i x)) := by
  have shrink : Shrink secondWord := by
    refine ⟨secondWord_polyTime,fun v => ?_⟩
    cases he : Complexity.StackPair.decodePair v with
    | none => rw [(projections_malformed v he).2]; simp
    | some t =>
      obtain ⟨a,b⟩ := t
      have eq := (Complexity.StackPair.decodePair_eq_some_iff v a b).mp he
      subst v
      rw [secondWord_pair]; simp [pairWords];omega
  apply Fast.change ((h.iter shrink j).call firstWord_polyTime)
  intro x
  suffices eq : ∀ (ys : List (X x)) (k : Fin ys.length),
      firstWord (iter secondWord k.val (encodeList (ys.map (c x)))) = c x (ys.get k) from
    eq _ _
  intro ys
  induction ys with
  | nil => intro k; exact Fin.elim0 k
  | cons a ys ih =>
    intro k
    cases k using Fin.cases with
    | zero => simp [encodeList]
    | succ k => simp [encodeList,iter_succ,ih]

theorem Rows.filter (h : Rows w l c) {d : (x : A) → X x → Bool}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Bit v (fun x => d (j x) (i x))) :
    Rows w (fun x => (l x).filter (d x)) c := by
  have z := Rows.transform h (d:=fun x a => if d x a then pairWords (c x a) [] else [])
    (fun j i r p => (s j i r p).branch (p.pair (Fast.const [])) (Fast.const []))
  refine (Rows.collect z).change fun x => ?_
  dsimp only
  induction l x with
  | nil => rfl
  | cons a l ih =>
    cases eq : d x a <;> simp only [List.flatMap_cons,eq,Bool.false_eq_true,ite_false,ite_true,List.filter_cons, List.nil_append,ih,List.map_cons,encodeList]; simp [pairWords,List.append_assoc]

theorem Rows.any (h : Rows w l c) {d : (x : A) → X x → Bool}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Bit v (fun x => d (j x) (i x))) :
    Bit w (fun x => (l x).any (d x)) := by
  have k := Rows.size (Rows.filter h s)
  refine (k.sign).change fun x => ?_
  simp only [rep]
  induction l x with
  | nil => rfl
  | cons a l ih =>
    cases eq : d x a <;> simp [eq,List.replicate_succ] at * <;> assumption

end
end VertexMachine
