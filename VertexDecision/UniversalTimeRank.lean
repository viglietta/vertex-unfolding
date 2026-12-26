import VertexDecision.UniversalTimeSearch

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR FrameRecover Scan

namespace VertexMachine.Universal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false


set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X : A → VertexMachine.Good}
  {i j : ∀ x, (X x).val.Vertices} {g h : ∀ x, (X x).val.Faces}

attribute [local instance] included side


abbrev initialAt (x : VertexMachine.Good) (v : x.val.Vertices) :=
  (FIdx x).pick (fun f => x.val.includes f v)

abbrev move (x : VertexMachine.Good) (v : x.val.Vertices) :=
  FrameRecover.rotate (FIdx x) x.val.includes (neighbors x) v

abbrev nextFrame (x : VertexMachine.Good) :=
  FrameRecover.assemble (FIdx x) (VIdx x) x.val.includes (neighbors x)

theorem startT (e : Fast w (fun x => original (X x))) (p : Ix w g) :
    Ix w fun x => ((nextFrame (X x)).triple (g x)).1 := by
  refine Print.chooseCode (enum (access.via X e).verts) (z:=fun x => (VIdx (X x)).first)
    (p:=fun x v => decide ((X x).val.includes (g x) v)) (Fast.const []) ?_
  intro B u t i h k
  exact includeT (X:=X ∘ t) (e.via t h) (extend p t h) (i:=i) k

theorem initialT (e : Fast w (fun x => original (X x))) (k : Ix w i) :
    Ix w fun x => initialAt (X x) (i x) := by
  refine Print.chooseCode (enum (access.via X e).faces) (z:=fun x => (FIdx (X x)).first)
    (p:=fun x g => decide ((X x).val.includes g (i x))) (Fast.const []) ?_
  intro B u t g h p
  exact includeT (X:=X ∘ t) (e.via t h) (g:=g) p (extend k t h)

theorem moveT (e : Fast w (fun x => original (X x))) (p : Ix w g) (k : Ix w i) :
    Ix w fun x => move (X x) (i x) (g x) := by
  let query x (f : (X x).val.Faces) :=
    decide (g x ≠ f ∧ (X x).val.includes f (i x) ∧
      (X x).val.includes f (neighbors (X x) (g x) (i x)).2)
  have pick : Ix w fun x =>
      ((List.finRange (X x).val.rows.length).find? (query x)).getD (FIdx (X x)).first := by
    refine Print.chooseCode (enum (access.via X e).faces) (z:=fun x => (FIdx (X x)).first)
      (p:=query) (Fast.const []) ?_
    intro B u t f o r
    have ej := e.via t o
    have kj := extend k t o
    have pj := extend p t o
    have drift := (portsT (X:=X ∘ t) ej pj kj).2
    have fj : Ix u f := r
    exact bothTests (diffIx pj fj) (bothTests (includeT (X:=X ∘ t) ej fj kj)
      (includeT (X:=X ∘ t) ej fj drift))
  refine ((includeT e p k).branch pick p).change fun x => ?_
  simp only [move,FrameRecover.rotate,decide_eq_true_eq]
  split <;> rfl

theorem rangeT {n : A → ℕ} (e : Len w n) :
    Rows w (fun x => List.range (n x)) (fun _ => rep) := by
  have c : ∀ m, (List.finRange m).map Fin.val = List.range m := by
    intro m
    apply List.ext_getElem
    · simp
    · intro i _ _
      rw [List.getElem_map,List.getElem_finRange,List.getElem_range]
      rfl
  refine (enum e).change fun x => ?_
  dsimp only
  rw [← c,List.map_map]
  rfl

theorem orbitT (e : Fast w (fun x => original (X x))) (k : Ix w i) {n : A → ℕ}
    (l : Len w n) :
    Ix w fun x => (move (X x) (i x))^[n x] (initialAt (X x) (i x)) := by
  let state x j := (move (X x) (i x))^[j] (initialAt (X x) (i x))
  refine iterateFor (value:=fun x j => key (state x j)) l (access.via X e).faces
    (initialT e k) ?_ ?_
  · intro x j _
    simp only [rep,key,List.length_replicate]
    exact (state x (j+1)).isLt.le
  intro B u t m _ o r
  have p : Ix u (fun x => state (t x) (m x)) := r
  exact (moveT (X:=X ∘ t) (e.via t o) p (extend k t o)).change fun x => by
    dsimp only [key,state,Function.comp_apply]
    rw [Function.iterate_succ_apply']

theorem rankT (e : Fast w (fun x => original (X x))) (p : Ix w g) (k : Ix w i) :
    Len w fun x => (nextFrame (X x)).around (i x) (g x) := by
  have count : Len w (fun x => (FIdx (X x)).entries.length) :=
    changeNat (access.via X e).faces (fun x => List.length_finRange.symm)
  refine Print.chooseCode (rangeT count) (z:=fun x => (FIdx (X x)).entries.length)
    (p:=fun x n => decide ((move (X x) (i x))^[n] (initialAt (X x) (i x)) = g x)) count ?_
  intro B u t n o r
  exact matchIx (orbitT (X:=X ∘ t) (e.via t o) (extend k t o) (n:=n) r) (extend p t o)

theorem frameT : FastFrame original nextFrame where
  start _ _ e p := startT e p
  ports _ _ _ e p k := portsT e p k
  rank _ _ _ e p k := rankT e p k
  match_start _ _ := rfl

end
end VertexMachine.Universal

