import Bridge.Root

namespace Bridge.Column

open ConvexUnfolding.SectionI.H1Cert
open Bridge.Root

abbrev Triangle := Nat × Nat × Nat

def corner (f : Triangle) (u : Nat) : Prop :=
  u = f.1 ∨ u = f.2.1 ∨ u = f.2.2

def insert (T : Triangle → Prop) (n : Nat) (f : Triangle) : Triangle → Prop :=
  fun g => (T g ∧ g ≠ f) ∨ g = (f.1, f.2.1, n) ∨
    g = (f.2.1, f.2.2, n) ∨ g = (f.2.2, f.1, n)

variable {T : Triangle → Prop} {n a b c : Nat}

theorem stack_insert (old : Stacked corner n T) (face : T (a,b,c))
    (ha : a < n) (hb : b < n) (hc : c < n)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (large : 3 ≤ n) :
    Stacked corner (n+1) (insert T n (a,b,c)) := by
  apply Stacked.add (f := (a,b,c)) (a := (a,b,n)) (b := (b,c,n)) (c := (c,a,n))
    (i := a) (j := b) (k := c) old
  intro good
  refine ⟨fun _ => Iff.rfl, ?_, ?_, ?_, fun _ => Iff.rfl, ha, hb, hc,
    ab, bc, ca, large, face, good⟩
  all_goals intro u; simp only [corner]; omega

structure Disk where
  next : Nat
  last : Nat
  faces : Triangle → Prop

def Good (d : Disk) : Prop :=
  Stacked corner d.next d.faces ∧ 3 ≤ d.last ∧ d.last < d.next ∧
    d.faces (0,1,d.last)

def first : Disk :=
  ⟨4, 3, insert (fun g => g = (0,1,2)) 3 (0,1,2)⟩

theorem first_good : Good first := by
  have seed : Stacked corner 3 (fun g => g = (0,1,2)) :=
    .base (0,1,2) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  exact ⟨stack_insert seed (a := 0) (b := 1) (c := 2) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, .inr (.inl rfl)⟩

def link (d : Disk) (split : Bool) : Disk :=
  let z := d.next
  let T' := insert d.faces z (0,1,d.last)
  if split then
    ⟨z+2, z, insert T' (z+1) (d.last,0,z)⟩
  else
    ⟨z+1, z, T'⟩

theorem link_good {d : Disk} (h : Good d) (split : Bool) : Good (link d split) := by
  obtain ⟨old, lo, hi, terminal⟩ := h
  have plain := stack_insert old terminal (by omega) (by omega) hi
    (by omega) (by omega) (by omega) (by omega)
  have bottom : insert d.faces d.next (0,1,d.last) (0,1,d.next) :=
    .inr (.inl rfl)
  cases split with
  | false =>
    exact ⟨plain, by change 3 ≤ d.next; omega, Nat.lt_succ_self _, bottom⟩
  | true =>
    have upper : insert d.faces d.next (0,1,d.last) (d.last,0,d.next) :=
      .inr (.inr (.inr rfl))
    have splitFace := stack_insert plain upper (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have ne : (0,1,d.next) ≠ (d.last,0,d.next) := by simp
    exact ⟨splitFace, by change 3 ≤ d.next; omega, by change d.next < d.next+2; omega,
      .inl ⟨bottom, ne⟩⟩

def build (flags : List Bool) : Disk := flags.foldl link first

theorem built (flags : List Bool) : Good (build flags) := by
  have run (d : Disk) (h : Good d) : Good (flags.foldl link d) := by
    induction flags generalizing d with
    | nil => exact h
    | cons split flags ih => exact ih _ (link_good h split)
  exact run first first_good

theorem size (flags : List Bool) :
    (build flags).next = 4 + flags.length + flags.count true := by
  have run (d : Disk) :
      (flags.foldl link d).next = d.next + flags.length + flags.count true := by
    induction flags generalizing d with
    | nil => simp
    | cons split flags ih =>
      rw [List.foldl_cons, ih]
      cases split <;> simp [link] <;> omega
  exact run first

variable {kept : Nat → Nat → Prop}

theorem rooted (flags : List Bool) (sym : Dual.Symm kept)
    (conn : Dual.Conn corner kept (build flags).faces)
    (forest : Dual.Forest corner kept (build flags).faces) :
    Rooted (build flags).next (Cut corner (build flags).faces kept) :=
  (built flags).1.rooted sym conn forest

theorem rootedRelabel {β : Type} {mem : β → Nat → Prop} {U : β → Prop}
    {σ : Nat → Nat} (flags : List Bool)
    (matchFaces : Dual.Relabel corner mem (build flags).next σ (build flags).faces U)
    (sym : Dual.Symm kept) (conn : Dual.Conn mem kept U) (forest : Dual.Forest mem kept U) :
    Rooted (build flags).next (Cut corner (build flags).faces
      (fun x y => kept (σ x) (σ y))) :=
  (built flags).1.rootedRelabel matchFaces sym conn forest

end Bridge.Column
