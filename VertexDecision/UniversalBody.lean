import VertexDecision.UniversalTether
import VertexDecision.Scene
import VertexDecision.Reframe

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Lock Lock.Plate Relation

variable {F : Type} {D : Board F} {M : F → Motion} {d : ℝ} {i j : F}

def Board.seam (D : Board F) (i j : F) :=
  (∃ p, (⟨i,j,p,p⟩ : Pin F) ∈ D.pins) ∧ ((i,j) ∈ D.welds ∨ (j,i) ∈ D.welds)

def Board.joined (D : Board F) := EqvGen D.seam

theorem Board.rigid.joined (h : D.rigid M) (e : D.joined i j) : M i = M j := by
  induction e with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b
  | rel a b z =>
    obtain ⟨⟨p,hp⟩,w⟩ := z
    have q := h.1.1 _ hp
    change (M a).go (realPt p) = (M b).go (realPt p) at q
    have g : (M a).u = (M b).u ∧ (M a).v = (M b).v := by
      rcases w with w|w
      · exact h.2 _ w
      exact ⟨(h.2 _ w).1.symm,(h.2 _ w).2.symm⟩
    rw [Motion.go,Motion.go,world,world,g.1,g.2] at q
    have e := add_right_cancel q
    generalize M a = x, M b = y at g e ⊢
    cases x
    cases y
    obtain ⟨u,v⟩ := g
    simp only at u v e
    congr

def Board.mark (D : Board F) (d : ℝ) (i : F) (x : V2) :=
  ∃ p ∈ D.corners i, realPt p = d • x

def Board.pinAt (D : Board F) (d : ℝ) (i j : F) (x y : V2) :=
  ∃ p q, (⟨i,j,p,q⟩ : Pin F) ∈ D.pins ∧ realPt p = d • x ∧ realPt q = d • y

def sample (D : Board F) (d : ℝ) (M : F → Motion) (i : F) (c : V2) : Set V2 :=
  (fun z => (M i).go z - c) '' {x | D.mark d i x}

structure Study (D : Board F) (d : ℝ) (M : F → Motion) : Prop where
  same : ∀ {i j}, D.joined i j → M i = M j
  pins : ∀ {i j x y}, D.pinAt d i j x y → (M i).go x = (M j).go y
  separate : ∀ {i j}, i ≠ j → ∀ c, Apart (sample D d M i c) (sample D d M j c)

def reduce (d : ℝ) (m : Motion) : Motion := ⟨d⁻¹ • m.shift,m.u,m.v,m.basis⟩

theorem reduce_go (hd : 0 < d) (m : Motion) (z : V2) :
    (reduce d m).go z = zoom d⁻¹ (m.go (d • z)) := by
  rw [Motion.go_eq,Motion.go_eq,Motion.vec_smul,zoom,smul_add,inv_smul_smul₀ hd.ne']
  rfl

def scaledM (d : ℝ) (M : F → Motion) (i : F) := reduce d (M i)

theorem Board.rigid.reframe (h : D.rigid M) (b : Motion) :
    D.rigid (fun i => b.rel (M i)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    simp only [Motion.relative,h.1.1 p hp]
  · intro i j ne
    have e (a : F) : placed (b.rel (M a)) (D.corners a) = b.back '' placed (M a) (D.corners a) := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,⟨p,hp,rfl⟩,(Motion.relative _ _ _).symm⟩
      rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,Motion.relative _ _ _⟩
    rw [e,e]
    exact (separation_iff _ _).mpr (localAt_apart b.basis ((separation_iff _ _).mp (h.1.2 i j ne)))
  intro w hw
  obtain ⟨u,v⟩ := h.2 w hw
  simp only [Motion.rel,u,v,and_self]

theorem Board.rigid.study (h : D.rigid M) (hd : 0 < d) (root : F) :
    ∃ T, D.rigid T ∧ Study D d (scaledM d T) ∧ ∀ x, (scaledM d T root).go x = x := by
  let b := M root
  let N (i : F) := reduce d (b.rel (M i))
  have go (i : F) (x : V2) :
      (N i).go x = zoom d⁻¹ (b.back ((M i).go (d • x))) := by
    unfold N
    rw [reduce_go hd,Motion.relative]
  suffices k : Study D d N ∧ ∀ x, (N root).go x = x from ⟨_,h.reframe b,k⟩
  refine ⟨⟨fun e => congrArg (fun t => reduce d (b.rel t)) (h.joined e),?_,?_⟩,?_⟩
  · rintro i j x y ⟨p,q,hp,l,r⟩
    rw [go,go,← l,← r]
    exact congrArg (fun z => zoom d⁻¹ (b.back z)) (h.1.1 _ hp)
  · intro i j ne c
    have eq (a : F) : sample D d N a c =
        localAt E Lock.N c '' (zoom d⁻¹ '' (b.back '' placed (M a) (D.corners a))) := by
      have step (z : V2) : localAt E Lock.N c z = z - c := by
        apply Prod.ext <;> simp [localAt,E,Lock.N,dot2]
      ext z
      constructor
      · rintro ⟨x,⟨p,hp,e⟩,rfl⟩
        exact ⟨_,⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩,by simp only [step,e,go]⟩
      · rintro ⟨_,⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        exact ⟨d⁻¹ • realPt p,⟨p,hp,(smul_inv_smul₀ hd.ne' _).symm⟩,
          by simp only [step,go,smul_inv_smul₀ hd.ne']⟩
    rw [eq,eq]
    exact localAt_apart axes_std (zoom_apart (inv_pos.mpr hd)
      (localAt_apart b.basis ((separation_iff _ _).mp (h.1.2 i j ne))))
  · intro x
    rw [go,show M root = b from rfl,Motion.invert,zoom,inv_smul_smul₀ hd.ne']

theorem Study.read (h : Study D d M) (link : D.joined i j) (c : V2)
    {x : V2} (m : D.mark d i x) : (M j).go x - c ∈ sample D d M i c :=
  ⟨x,m,by rw [h.same link]⟩

end VertexDecision.Universal
