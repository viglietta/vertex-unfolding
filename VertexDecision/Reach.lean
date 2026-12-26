import VertexDecision.WallShared

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation Patch
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)

theorem raw_up (f : UpperV V P sel → Prop)
    (closed : ∀ x y, L.allEdges special sel order chart x y → f x → f y)
    (bottom : ∀ x : V, f (retain sel (.inl x))) :
    ∀ x : Corner V T P, f (retain sel x) := by
  have via {i : Raw T P} {x y : Corner V T P} (e : L.D special i x y)
      (a : f (retain sel x)) : f (retain sel y) :=
    closed _ _ (.inl ⟨_,_,.inl ⟨_,_,⟨i,.inl e⟩,rfl,rfl⟩,rfl,rfl⟩) a
  have via' {i : Raw T P} {x y : Corner V T P} (e : L.D special i y x)
      (a : f (retain sel x)) : f (retain sel y) :=
    closed _ _ (.inl ⟨_,_,.inl ⟨_,_,⟨i,.inr e⟩,rfl,rfl⟩,rfl,rfl⟩) a
  have hub (s : Side T) : f (retain sel (H s)) := via' (L.Dbegin special s) (bottom _)
  have slot (b : Bool) (p : P) (k : Fin 3) : f (upperSlot sel b p k) := by
    rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl|rfl|rfl
    · exact via' (L.DslotEntry special b p) (hub _)
    · exact via' (i := atSlot 1 b p) (y := S b p 1) (x := H (L.wall (host special b p)))
        (.inr (.inl ⟨rfl,rfl⟩)) (hub _)
    · exact via (L.DslotExit special b p) (hub _)
  rintro (v|⟨k,(t|p)|p⟩)
  · exact bottom _
  · exact hub (k,t)
  · exact slot false p k
  · exact slot true p k

theorem clipped_up (f : UpperV V P sel → Prop)
    (closed : ∀ x y, L.allEdges special sel order chart x y → f x → f y)
    (bottom : ∀ x : V, f (retain sel (.inl x))) :
    ∀ x : Vertex V P sel, f (.inl x) := by
  have raw := L.raw_up special sel order chart f closed bottom
  have mark (c : Ordinary P sel) (m : Row) (j : Fin 3) :
      f (.inl (.inr (j,Patch.tag m c))) := by
    let g (p : Socket) := f (.inl (L.stamp special sel order c p))
    have orig' (a : Fin 3) : g (.inl a) := raw (orig (L.arranged special sel order c) a)
    have step (k : Row) {x y : Socket} (e : Patch.step k x y) (p : g x) : g y :=
      closed _ _ (.inl ⟨_,_,.inr ⟨k,c,x,y,e,rfl,rfl⟩,rfl,rfl⟩) p
    have rim (v : Row) (i l : Fin 3) (p : g (.inr (v,i))) : g (.inr (v,l)) := by
      by_cases ne : i = l
      · rw [← ne]; exact p
      obtain ⟨k,e⟩ := (mark_edge v i l ne).2
      exact step k e p
    have u : g (.inr (1,0)) := step 0 (by decide) (orig' 0)
    have v : g (.inr (3,0)) := step 1 (by decide) (orig' 1)
    have z : g (.inr (2,0)) := step 2 (by decide) (orig' 2)
    have x : g (.inr (0,0)) := step 0 (by decide) (rim 1 0 2 u)
    have y : g (.inr (4,0)) := step 2 (by decide) (rim 3 0 2 v)
    rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) m
      with rfl|rfl|rfl|rfl|rfl
    · exact rim _ _ j x
    · exact rim _ _ j u
    · exact rim _ _ j z
    · exact rim _ _ j v
    · exact rim _ _ j y
  rintro (b|⟨j,(o|(i|i|i))|(i|i)⟩)
  · exact bottom _
  · exact raw (.inr (j,o))
  · exact mark i 0 j
  · exact mark i 1 j
  · exact mark i 2 j
  · exact mark i 3 j
  · exact mark i 4 j

theorem covered_up (f : UpperV V P sel → Prop)
    (closed : ∀ x y, L.allEdges special sel order chart x y → f x → f y)
    (bottom : ∀ x : V, f (retain sel (.inl x))) :
    ∀ x, f x := by
  have lower := L.clipped_up special sel order chart f closed bottom
  have belt (d : UnitDisk P sel) (i : DiskSection.Index) : f (.inr (d,some i)) :=
    closed _ _ (.inr ⟨d,_,_,.inl (.spoke i),rfl,rfl⟩) (lower _)
  rintro (v|⟨d,_|i⟩)
  · exact lower v
  · exact closed _ _ (.inr ⟨d,_,_,.inr (.peak 0),rfl,rfl⟩) (belt d _)
  · exact belt d i

variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

theorem connected
    (allLow : Function.Surjective (L.base ∘ L.wall)) (allFloor : Function.Surjective C.floor) :
    let A := L.deck special sel order chart count C
    ∀ x y, ReflTransGen (Walls.edge A C) x y := by
  let A := L.deck special sel order chart count C
  let E := Walls.edge A C
  let root : Walls.Vertex (UpperV V P sel) B := .inl (A.ridge none)
  let seen := ReflTransGen E root
  have onFloor (w : Option P) (p : seen (.inl (A.ridge w))) : seen (.inr (C.floor w)) :=
    p.tail ⟨w,rfl,rfl⟩
  have alongWall (w : Option P) (p : seen (.inl (A.ridge w))) :
      seen (.inl (A.ridge (L.succ w))) := by
    have base := onFloor w p
    have dest : seen (.inr (C.floor (L.perm w))) := by
      by_cases ne : C.floor w = C.floor (L.perm w)
      · rw [← ne]; exact base
      · exact base.tail ⟨ne,w,.inl rfl,.inr rfl⟩
    exact dest.tail ⟨L.perm w,rfl,rfl⟩
  have exposed (w : Option P) : seen (.inl (A.ridge w)) := by
    induction L.cycle none w with
    | refl => exact .refl
    | tail _ e ih =>
      rw [← e]
      exact alongWall _ ih
  have all (x : Walls.Vertex (UpperV V P sel) B) : seen x := by
    cases x with
    | inl z =>
      apply L.covered_up special sel order chart (fun y => seen (.inl y)) _ _ z
      · exact fun _ _ e p => p.tail e
      · intro x
        obtain ⟨w,rfl⟩ := allLow x
        exact exposed w
    | inr b =>
      obtain ⟨w,rfl⟩ := allFloor b
      exact onFloor w (exposed w)
  dsimp only
  intro a b
  have rev : ReflTransGen E a root := by
    induction all a with
    | refl => exact .refl
    | tail _ e ih => exact ReflTransGen.head (Walls.both A C _ _ e) ih
  exact rev.trans (all b)

end VertexDecision.Cap.Outline
