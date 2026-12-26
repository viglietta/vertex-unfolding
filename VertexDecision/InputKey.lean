import VertexDecision.RoofInput

namespace VertexDecision.Cap.Patch.Select

structure InputKey (V T P : Type) where
  base : Side T → V
  mate : Side T → Side T
  wall : Option P → Side T
  special : P
  walls : List (Option P)

namespace InputKey

variable {V T P : Type} (k : InputKey V T P) [DecidableEq T] [DecidableEq P]

structure Fits (L : Outline V T P) (p : P) : Prop where
  base : ∀ i, k.base i = L.base i
  mate : ∀ i, k.mate i = L.mate i
  wall : ∀ i, k.wall i = L.wall i
  special : k.special = p
  all : ∀ i, i ∈ k.walls

def key (b : Bool) (p : P) :=
  k.wall (if b = true ∧ p = k.special then none else some p)

def shaft (b : Bool) (p : P) :=
  k.base (if b then turn (k.key b p) else k.key b p)

def exit (w : Option P) : Triangle V T P :=
  let z : Bool × P := match w with
    | none => (true,k.special)
    | some p => (decide (p ≠ k.special),p)
  ⟨hub (k.wall w),slot z.1 z.2 2,.inl (k.base (turn (k.wall w)))⟩

def joint (s : Side T) : Triangle V T P :=
  match k.walls.find? (fun w => decide (k.wall w = s)) with
  | some w => k.exit w
  | none => ⟨hub s,hub (k.mate s),.inl (k.base s)⟩

def notch (i : Fin 3) (b : Bool) (p : P) : Triangle V T P :=
  let s := k.key b p
  match i with
  | 0 => if b = true ∧ p ≠ k.special then ⟨slot false p 2,slot true p 0,.inr (hub s)⟩
    else ⟨hub s,slot b p 0,.inl (k.base s)⟩
  | 1 => ⟨slot b p 0,slot b p 1,.inr (hub s)⟩
  | 2 => ⟨slot b p 1,slot b p 2,.inr (hub s)⟩

def roof : Raw T P → Triangle V T P
  | .inl s => ⟨hub (prev s),hub s,.inl (k.base s)⟩
  | .inr (.inl s) => k.joint s
  | .inr (.inr (i,b,p)) => k.notch i b p

def fixed {j : T} (sel : Nonroot j → Fin 3) (i : Join j P) := k.roof (chosen sel i)

def recipe {j : T} (sel : Nonroot j → Fin 3) {n : ℕ}
    (low : V → Point) (rank : T → Fin n) (tiles : List T)
    (corners : List V) (steps : List (Ordinary P sel)) :
    Recipe V T P (Ordinary P sel) n :=
  ⟨low,rank,k.base,k.shaft,fun i => k.roof i.val,tiles,corners,steps⟩

variable {k} {L : Outline V T P} {p : P} (f : k.Fits L p)
include f

omit [DecidableEq T] in
theorem Fits.key (b : Bool) (q : P) :
    k.key b q = L.wall (Outline.host p b q) := by
  by_cases h : b = true ∧ q = p <;> simp [InputKey.key,f.wall,f.special,Outline.host,h]

omit [DecidableEq T] in
theorem Fits.exit (w : Option P) : k.exit w = L.exitFan p w := by
  cases w <;> simp [InputKey.exit,Outline.exitFan,Outline.last,f.special,f.wall,f.base]

theorem Fits.roof (a : Raw T P) : k.roof a = L.roof p a := by
  rcases a with s|s|⟨i,b,q⟩
  · simp only [InputKey.roof,Outline.roof,Outline.sector,f.base]
  · rw [InputKey.roof,InputKey.joint]
    cases e : k.walls.find? (fun w => decide (k.wall w = s)) with
    | some w =>
      have h : L.wall w = s := (f.wall w).symm.trans (by simpa using List.find?_some e)
      subst s
      rw [L.roof_wall]
      exact f.exit w
    | none =>
      have h : L.mate s ≠ s := by
        intro t
        obtain ⟨w,hw⟩ := (L.fixed s).mp t
        exact List.find?_eq_none.mp e w (f.all w) (decide_eq_true ((f.wall w).trans hw))
      simp only [L.roof_flip p h, Outline.flip,f.base,f.mate]
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    simp [InputKey.roof,InputKey.notch,Outline.roof,Outline.notch,Outline.entryFan,
      f.special,f.key,f.base]

end InputKey
end VertexDecision.Cap.Patch.Select
