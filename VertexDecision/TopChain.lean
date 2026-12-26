import VertexDecision.FullRoof

noncomputable section
namespace VertexDecision.Cap.Outline
open Relation Patch
open scoped Classical

variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)

inductive Tick : Option P → UpperV V P sel → UpperV V P sel → Prop
  | enter (b : Bool) (p : P) (h : ¬(b = true ∧ p ≠ special)) :
      Tick (host special b p) (L.ridge sel (host special b p)) (upperSlot sel b p 0)
  | gap (b : Bool) (p : P) :
      Tick (host special b p) (upperSlot sel b p 0) (upperSlot sel b p 2)
  | bridge (p : P) (h : p ≠ special) :
      Tick (some p) (upperSlot sel false p 2) (upperSlot sel true p 0)
  | exit (w : Option P) :
      Tick w (upperSlot sel (last special w).1 (last special w).2 2)
        (L.ridge sel (L.succ w))

theorem tick_live {w : Option P} {x y : UpperV V P sel}
    (q : L.Tick special sel w x y) :
    L.top special sel w x ∧ L.top special sel w y ∧
      L.allEdges special sel order chart x y := by
  cases q with
  | enter b p h =>
    exact ⟨.inl rfl,.inr (.inr ⟨b,p,0,rfl,by decide,rfl⟩),
      .inl ⟨_,_,(L.ready_border special sel order (.left b p h)).1,rfl,rfl⟩⟩
  | gap b p =>
    let d : UnitDisk P sel := along (if b then second p else first p)
    refine ⟨.inr (.inr ⟨b,p,0,rfl,by decide,rfl⟩),.inr (.inr ⟨b,p,2,rfl,by decide,rfl⟩),
      .inr ⟨d,_,_,.inl (.boundary _ _
        ((chart d).symm.injective.ne (by decide : (0:Fin 3) ≠ 2))),?_,?_⟩⟩ <;>
        simp only [DiskMap.base,Glue.place,mount,Equiv.apply_symm_apply] <;> rfl
  | bridge p h =>
    exact ⟨.inr (.inr ⟨false,p,2,by simp [host],by decide,rfl⟩),
      .inr (.inr ⟨true,p,0,by simp [host,h],by decide,rfl⟩),
      .inl ⟨_,_,(L.ready_border special sel order (.bridge p h)).1,rfl,rfl⟩⟩
  | exit w =>
    refine ⟨.inr (.inr ⟨_,_,2,host_last special w,by decide,rfl⟩),.inr (.inl rfl),?_⟩
    rw [← L.ridge_end]
    exact .inl ⟨_,_,(L.ready_border special sel order (.right w)).1,rfl,rfl⟩

theorem tick_border {x y : Corner V T P}
    (h : L.Border special x y) (a : outer x) (b : outer y) :
    ∃ w, L.Tick special sel w (retain sel x) (retain sel y) := by
  cases h with
  | opening s => simp [outer] at a
  | first c p => simp [outer] at b
  | second c p => simp [outer] at a
  | left c p h => exact ⟨_,.enter c p h⟩
  | right w =>
    rw [L.ridge_end]
    exact ⟨_,.exit w⟩
  | bridge p h => exact ⟨_,.bridge p h⟩

theorem tick_gap {d : UnitDisk P sel} {i j : Fin 3} (h : gap sel d i j) :
    let x : UpperV V P sel := .inl (.inr (i,d))
    let y : UpperV V P sel := .inl (.inr (j,d))
    ∃ w, L.Tick special sel w x y ∨ L.Tick special sel w y x := by
  rcases h with ⟨⟨p,rfl|rfl⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,.inl (.gap false p)⟩
  · exact ⟨_,.inr (.gap false p)⟩
  · exact ⟨_,.inl (.gap true p)⟩
  · exact ⟨_,.inr (.gap true p)⟩

theorem tick_exists {w : Option P} {x y : UpperV V P sel}
    (a : L.top special sel w x) (b : L.top special sel w y)
    (e : L.allEdges special sel order chart x y) :
    ∃ i, L.Tick special sel i x y ∨ L.Tick special sel i y x := by
  obtain ⟨x,u,rfl⟩ := L.top_outer special sel a
  obtain ⟨y,v,rfl⟩ := L.top_outer special sel b
  have ne : x ≠ y := fun eq => L.upper_simple special sel order chart _ (eq ▸ e)
  have both : ∃ f, Glue.onBoth (L.allUses special sel order chart)
      (retain sel x) (retain sel y) f := by
    rcases L.all_counts special sel order chart e with p|⟨f,g,_,h⟩
    · exact p.exists
    · exact ⟨f,(h _).mpr (.inl rfl)⟩
  obtain ⟨f|⟨d,g⟩,m,n⟩ := both
  · rcases (L.face_edges special (source sel f) _ _).mpr
        ⟨ne,L.project special sel order m,L.project special sel order n⟩ with h|h
    · obtain ⟨i,k⟩ := L.tick_border special sel (L.outer_pair special sel h u v).1 u v
      exact ⟨i,.inl k⟩
    · obtain ⟨i,k⟩ := L.tick_border special sel (L.outer_pair special sel h v u).1 v u
      exact ⟨i,.inr k⟩
  · obtain ⟨i,j,p,q,_,h⟩ := L.shared_disk_gap special sel order chart u v ne m n
    unfold retain
    rw [p,q]
    exact L.tick_gap special sel h

variable {B U : Type} [Fintype P] (C : Walls.Base L.perm B U)

include C in
theorem tick_rule {w : Option P} {x y : UpperV V P sel}
    (a : L.top special sel w x) (b : L.top special sel w y)
    (e : L.allEdges special sel order chart x y) :
    L.Tick special sel w x y ∨ L.Tick special sel w y x := by
  have same {u : Option P} {i j} (p : L.top special sel w i) (q : L.top special sel w j)
      (t : L.Tick special sel u i j) : w = u := by
    obtain ⟨m,n,h⟩ := L.tick_live special sel order chart t
    exact L.unique_top special sel C (fun e => L.upper_simple special sel order chart _ (e ▸ h)) p q m n
  obtain ⟨u,t|t⟩ := L.tick_exists special sel order chart a b e
  · exact .inl ((same a b t).symm ▸ t)
  · exact .inr ((same b a t).symm ▸ t)

end VertexDecision.Cap.Outline
