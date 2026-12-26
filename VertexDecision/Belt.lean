import VertexDecision.CornerPins
import VertexDecision.Walls

noncomputable section
namespace VertexDecision.Cap.Plates
open Relation Walls
open scoped Classical
variable {U K B R : Type} (A : Plates U K B R)

abbrev Belt (R : Type) := R × Fin 4

theorem phases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
  (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) k

def march : Belt R ≃ Belt R where
  toFun
    | (x,0) => (x,1)
    | (x,1) => (x,2)
    | (x,2) => (x,3)
    | (x,3) => (A.hop x,0)
  invFun
    | (x,0) => (A.hop.symm x,3)
    | (x,1) => (x,0)
    | (x,2) => (x,1)
    | (x,3) => (x,2)
  left_inv := by
    rintro ⟨x,i⟩
    rcases phases i with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (A.hop.symm_apply_apply x) rfl
  right_inv := by
    rintro ⟨x,i⟩
    rcases phases i with rfl|rfl|rfl|rfl
    · exact Prod.ext (A.hop.apply_symm_apply x) rfl
    · rfl
    · rfl
    · rfl

def ground (w : Belt R) := if w.2 = 0 then A.point w.1 else A.point (A.along w.1)

theorem phase (w : Belt R) : side A.march A.ground w ↔ w.2 = 0 := by
  rcases w with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl
  · exact ⟨fun _ => rfl,fun _ => (A.side_ne x).symm⟩
  · exact ⟨fun h => (h rfl).elim,fun h => (show False from (by decide : (1:Fin 4) ≠ 0) h).elim⟩
  · exact ⟨fun h => (h rfl).elim,fun h => ((by decide : (2:Fin 4) ≠ 0) h).elim⟩
  · exact ⟨fun h => (h (A.hop_point x).symm).elim,fun h => ((by decide : (3:Fin 4) ≠ 0) h).elim⟩

theorem four (x : R) : A.march (A.march (A.march (A.march (x,0)))) = (A.hop x,0) :=
  rfl

theorem belt_cycle [Fintype R] (w v : Belt R) : Cyclic A.march w v := by
  rcases w with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  have move (a : Belt R) : Cyclic A.march a (A.march a) := .single rfl
  have before : Cyclic A.march (x,i) (A.hop x,0) := by
    rcases phases i with rfl|rfl|rfl|rfl
    · exact (((move (x,0)).tail rfl).tail rfl).tail rfl
    · exact ((move (x,1)).tail rfl).tail rfl
    · exact (move (x,2)).tail rfl
    · exact move (x,3)
  have after : Cyclic A.march (y,0) (y,j) := by
    rcases phases j with rfl|rfl|rfl|rfl
    · exact .refl
    · exact move (y,0)
    · exact (move (y,0)).tail rfl
    · exact ((move (y,0)).tail rfl).tail rfl
  refine (before.trans ?_).trans after
  clear before after
  induction A.global (A.hop x) y with
  | refl => exact .refl
  | @tail a b _ e ih =>
    subst b
    exact (((ih.tail rfl).tail rfl).tail rfl).tail rfl

theorem two {a b : B} {w : Belt R} (ne : a ≠ b)
    (p : feet A.march A.ground w a) (q : feet A.march A.ground w b) :
    w.2 = 0 ∧ ((a = A.point w.1 ∧ b = A.point (A.along w.1)) ∨
      (a = A.point (A.along w.1) ∧ b = A.point w.1)) := by
  have h : w.2 = 0 := by
    rw [← A.phase]
    unfold feet at p q
    unfold side
    grind
  rcases w with ⟨x,i⟩
  change i = 0 at h
  subst i
  refine ⟨rfl,?_⟩
  change a = A.point x ∨ a = A.point (A.along x) at p
  change b = A.point x ∨ b = A.point (A.along x) at q
  grind

def base : Base A.march B U where
  floor := A.ground
  plate := A.uses
  distinct w v a b ne p q g h := by
    obtain ⟨u,pu⟩ := A.two ne p q
    obtain ⟨t,pt⟩ := A.two ne g h
    exact Prod.ext (A.same_side _ _ (by grind)) (u.trans t.symm)
  supported w h := by
    rcases w with ⟨x,i⟩
    have e : i = 0 := (A.phase _).mp h
    subst i
    exact A.support_side x
  short w := by
    rcases w with ⟨x,i⟩
    simp only [A.phase]
    rcases phases i with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl rfl)
  transitions w h := by
    rcases w with ⟨x,i⟩
    have e : i = 0 := (A.phase _).mp h
    subst i
    exact ⟨rfl,rfl,(A.hop_point _).symm⟩
  contact u v a ne p q := by
    obtain ⟨x,rfl,rfl⟩ := p
    obtain ⟨y,rfl,h⟩ := q
    let z := A.along.symm x
    have l : A.along z = x := A.along.apply_symm_apply x
    have hop : A.hop z = y := by
      change A.swap (A.along z) = y
      rw [l]
      exact A.flip (fun e => ne (congrArg _ e)) h.symm
    refine ⟨(z,0),?_⟩
    dsimp only
    rw [A.four,hop]
    refine ⟨(A.phase _).mpr rfl,(A.phase _).mpr rfl,congrArg A.point l,
      .inl ⟨?_,A.next_use y⟩⟩
    exact ⟨z,(A.stays z).symm.trans (congrArg A.owner l),rfl⟩
  proper := A.proper

end VertexDecision.Cap.Plates
