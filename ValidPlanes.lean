import ValidInput
import ValidSeparate
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}
   {a : A → Table} {i j k : ∀ x, (a x).Vertices} {f g : ∀ x, (a x).Faces}

def Supports (t : Table) (f g : t.Faces) :=
  ∃ l : Form, (∀ x, t.includes f x → 0 ≤ l.atPt (position t x) ∧
    (¬t.includes g x → 0 < l.atPt (position t x))) ∧
    (∀ x, t.includes g x → l.atPt (position t x) ≤ 0)

theorem supports (t : Table) (s : Sphere t) (f g : t.Faces) : Supports t f g := by
  by_cases eq : f = g
  · subst g
    exact ⟨⟨0,0,0,0⟩,fun p hp => by simp [Form.atPt,hp],fun p _ => by simp [Form.atPt]⟩
  obtain ⟨l,u,v⟩ := s.separates eq
  refine ⟨l,fun x hx => ⟨(u _ hx).1,fun e => lt_of_le_of_ne (u _ hx).1 ?_⟩,v⟩
  exact fun k => e ((u _ hx).2 k.symm)

theorem separated (t : Table) (f g : t.Faces) (h : Supports t f g) :
    Separated (face t f) (face t g) := by
  obtain ⟨l,u,v⟩ := h
  refine ⟨l,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨(u x hx).1,fun e => ⟨x,?_,rfl⟩⟩
    exact Classical.byContradiction fun z => ((u x hx).2 z).ne' e
  rintro _ ⟨x,hx,rfl⟩
  exact v x hx

theorem proper (t : Table) (s : ∀ f g, Supports t f g) (f g : t.Faces) (p : V3) :
    Hull (face t f) p ∧ Hull (face t g) p ↔ Hull (fun q => face t f q ∧ face t g q) p :=
  ⟨fun h => common_hull (separated t f g (s f g)) (fun _ a b => ⟨a,b⟩) h.1 h.2,
   fun h => ⟨Hull.mono (fun _ e => e.1) h,Hull.mono (fun _ e => e.2) h⟩⟩

def away (s : V3 → Prop) (p : ETR.Point) :=
  ∃ l : Form, (∀ q, s q → l.atPt q = 0) ∧ l.atPt (spatial p) ≠ 0

theorem plane_iff (s : V3 → Prop) :
    (∃ l : Form, (∀ p, s p → l.atPt p = 0) ∧ ∃ p, l.atPt p ≠ 0) ↔
      away s (0,0,0) ∨ away s (1,0,0) ∨ away s (0,1,0) ∨ away s (0,0,1) := by
  constructor
  · rintro ⟨l,h,p,n⟩
    by_cases m : l.atPt (spatial (0,0,0)) = 0
    · by_cases b : l.atPt (spatial (1,0,0)) = 0
      · by_cases c : l.atPt (spatial (0,1,0)) = 0
        · refine .inr (.inr (.inr ⟨l,h,fun d => n ?_⟩))
          simp [Form.atPt,spatial] at m b c d
          simp [m] at b c d
          simp [Form.atPt,b,c,d,m]
        exact .inr (.inr (.inl ⟨l,h,c⟩))
      exact .inr (.inl ⟨l,h,b⟩)
    exact .inl ⟨l,h,m⟩
  rintro (⟨l,h,e⟩ | ⟨l,h,e⟩ | ⟨l,h,e⟩ | ⟨l,h,e⟩) <;> exact ⟨l,h,_,e⟩

theorem System.negative {p : A → ETR.Point} (h : XYZ w p) :
    System w fun x f => f.atPt (spatial (p x)) < 0 :=
  (System.single h (-1) True).iff fun x f => by simp [Between]; exact le_of_lt

end
end VertexMachine.Check
