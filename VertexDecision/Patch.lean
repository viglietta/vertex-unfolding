import VertexDecision.Panels

noncomputable section
namespace VertexDecision.Cap


abbrev Row := Fin 5
abbrev Socket := Fin 3 ⊕ Row × Fin 3

namespace Patch

def cycle : Row → List Socket
  | 0 => [.inl 0,.inr (1,0),.inr (1,2),.inr (0,0),.inr (0,1),.inr (2,1),.inr (2,0),.inl 2]
  | 1 => [.inl 0,.inl 1,.inr (3,0),.inr (3,1),.inr (1,1),.inr (1,0)]
  | 2 => [.inl 1,.inl 2,.inr (2,0),.inr (2,2),.inr (4,1),.inr (4,0),.inr (3,2),.inr (3,0)]
  | 3 => [.inr (1,2),.inr (1,1),.inr (3,1),.inr (3,2),.inr (4,0),.inr (4,2),.inr (0,2),.inr (0,0)]
  | 4 => [.inr (0,1),.inr (0,2),.inr (4,2),.inr (4,1),.inr (2,2),.inr (2,1)]

def port (i : Row) (right which : Bool) : Socket :=
  match i,right with
  | 0,false | 1,false => .inl 0
  | 2,false => .inl 1
  | 0,true => .inr (0,if which then 1 else 0)
  | 1,true => .inr (1,if which then 1 else 0)
  | 2,true => .inr (2,if which then 2 else 0)
  | 3,false => .inr (1,if which then 1 else 2)
  | 3,true => .inr (3,if which then 2 else 1)
  | 4,false => .inr (2,if which then 2 else 1)
  | 4,true => .inr (4,if which then 1 else 2)

theorem cycle_simple : ∀ k, (cycle k).Nodup ∧ 6 ≤ (cycle k).length ∧ (cycle k).length ≤ 8 := by
  decide

theorem port_mem : ∀ k b w, port k b w ∈ cycle k := by decide

theorem different : ∀ k w v, port k false w ≠ port k true v := by decide

def darts {α : Type} (c : List α) : List (α × α) :=
  c.zip (c.drop 1 ++ c.take 1)

def rim (i : Row) : List Socket :=
  if i = 1 ∨ i = 2 ∨ i = 4 then [.inr (i,0),.inr (i,2),.inr (i,1)]
  else [.inr (i,0),.inr (i,1),.inr (i,2)]

def perimeter : List (Socket × Socket) :=
  darts [.inl 0,.inl 1,.inl 2] ++ [0,1,2,3,4].flatMap (fun k => darts (rim k))

def seams : List (Socket × Socket) :=
  [(.inl 0,.inr (1,0)),(.inl 1,.inr (3,0)),(.inl 2,.inr (2,0)),
   (.inr (1,2),.inr (0,0)),(.inr (0,1),.inr (2,1)),(.inr (3,1),.inr (1,1)),
   (.inr (2,2),.inr (4,1)),(.inr (4,0),.inr (3,2)),(.inr (4,2),.inr (0,2))]

def allDarts := [0,1,2,3,4].flatMap (fun k => darts (cycle k))
def template := perimeter ++ seams ++ seams.map Prod.swap

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem tessellation :
    allDarts.Nodup ∧ template.Nodup ∧ (∀ e ∈ allDarts, e ∈ template) ∧
    (∀ e ∈ template, e ∈ allDarts) ∧
    ∀ e ∈ perimeter, e.swap ∉ allDarts := by
  have p : allDarts.Nodup ∧ template.Nodup ∧
      (allDarts.all (fun e => decide (e ∈ template))) = true ∧
      (template.all (fun e => decide (e ∈ allDarts))) = true ∧
      (perimeter.all (fun e => decide (e.swap ∉ allDarts))) = true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using p

def tag {C D P : Type} (i : Row) (j : C) : Disk D P C :=
  match i with
  | 0 => xMark j
  | 1 => uMark j
  | 2 => zMark j
  | 3 => vMark j
  | 4 => yMark j

variable {V T P C : Type}

theorem tag_disjoint (i : Row) (j : C) (k : Old T P) : tag i j ≠ along k := by
  have cases' := (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i
  rcases cases' with rfl|rfl|rfl|rfl|rfl <;> simp [tag,along,xMark,uMark,zMark,vMark,yMark]

def read : Disk T P C → Old T P ⊕ Row × C
  | .inl (.inl d) => .inl d
  | .inl (.inr (.inl c)) => .inr (0,c)
  | .inl (.inr (.inr (.inl c))) => .inr (1,c)
  | .inl (.inr (.inr (.inr c))) => .inr (2,c)
  | .inr (.inl c) => .inr (3,c)
  | .inr (.inr c) => .inr (4,c)

theorem read_tag (i : Row) (j : C) : read (T := T) (P := P) (tag i j) = .inr (i,j) := by
  have cases' := (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i
  rcases cases' with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem tag_inj {i k : Row} {j l : C}
    (eq : tag (P := P) (D := T) i j = tag k l) : i = k ∧ j = l := by
  have e := congrArg read eq
  simpa [read_tag] using e

abbrev Point (V T P C : Type) := V ⊕ (Fin 3 × Disk T P C)

def corner : Corner V T P → Point V T P C
  | .inl v => .inl v
  | .inr h => .inr (h.1,along h.2)

theorem corner_injective : Function.Injective (corner : Corner V T P → Point V T P C) := by
  rintro (v|⟨i,h⟩) (w|⟨k,q⟩) e <;> simp [corner,along] at e ⊢ <;> exact e

def orig (τ : Triangle V T P) : Fin 3 → Corner V T P
  | 0 => .inr τ.a
  | 1 => .inr τ.b
  | 2 => τ.c

def put (τ : Triangle V T P) (j : C) : Socket → Point V T P C
  | .inl k => corner (orig τ k)
  | .inr (i,k) => .inr (k,tag i j)

theorem orig_injective {τ : Triangle V T P} (h : τ.Proper) : Function.Injective (orig τ) := by
  have all := (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2)
  intro i k e
  rcases all i with rfl|rfl|rfl <;> rcases all k with rfl|rfl|rfl <;>
    simp [orig,h.1,h.2.1,h.2.2,h.1.symm,h.2.1.symm,h.2.2.symm] at e ⊢

theorem put_injective {τ : Triangle V T P} (h : τ.Proper) (j : C) :
    Function.Injective (put τ j) := by
  have ne (k : Fin 3) (i : Row) (l : Fin 3) : put τ j (.inr (i,l)) ≠ put τ j (.inl k) := by
    simp only [put]
    cases orig τ k with
    | inl _ => simp [corner]
    | inr a => simp [corner,tag_disjoint]
  rintro (k | ⟨i,k⟩) (l | ⟨m,l⟩) eq
  · exact congrArg Sum.inl (orig_injective h (corner_injective eq))
  · exact (ne k m l eq.symm).elim
  · exact (ne l i k eq).elim
  · change (Sum.inr (k,tag i j) : Point V T P C) = Sum.inr (l,tag m j) at eq
    have e := Prod.mk.inj (Sum.inr.inj eq)
    exact congrArg Sum.inr (Prod.ext (tag_inj e.2).1 e.1)

end Patch
end VertexDecision.Cap
