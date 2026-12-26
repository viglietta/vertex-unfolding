import VertexDecision.ReadFee

namespace VertexDecision.Binary
open RealSystem.Circuit

variable {X Y Z : Type}

def steps2 (r : Reader X) (a b : Word → ℕ) (x : Word) :=
  a x + match r x with
    | some (_,w) => b w
    | none => 0

def seqRead (r : Reader X) (s : Reader Y) (g : X → Y → Z) : Reader Z := fun w =>
  (r w).bind fun x => (s x.2).map fun y => (g x.1 y.1,y.2)

theorem steps2_ok {r : Reader X} {s : Reader Y} {a b : Word → ℕ} {f : X → ℕ} {h : Y → ℕ}
    (p : Billed r a f) (q : Billed s b h) (g : X → Y → Z) :
    Billed (seqRead r s g) (steps2 r a b) (fun _ => 0) := by
  intro w
  have j := p w
  unfold Fee at j
  unfold seqRead steps2
  cases t : r w with
  | none => rw [t] at j; simp only [Option.bind_none,Fee]; omega
  | some z =>
    obtain ⟨u,v⟩ := z
    rw [t] at j
    have k := q v
    unfold Fee at k
    simp only [Option.bind_some]
    cases e : s v with
    | none =>
      rw [e] at k
      simp only [Option.map_none,Fee]; omega
    | some z =>
      obtain ⟨i,y⟩ := z
      rw [e] at k
      simp only [Option.map_some,Fee]
      omega

def repeatFee (r : Reader X) (a : Word → ℕ) : ℕ → Word → ℕ
  | 0, _ => 0
  | n+1,w => steps2 r a (repeatFee r a n) w

def listFee (r : Reader X) (a : Word → ℕ) (w : Word) :=
  firstOne w + match count w with
  | none => 0
  | some (k,v) => k+1 + repeatFee r a k v

theorem repeats {r : Reader X} {a : Word → ℕ} {f : X → ℕ}
    (p : Billed r a f) (n : ℕ) :
    Billed (repeatRead r n) (repeatFee r a n) (fun _ => 0) := by
  induction n with
  | zero =>
    intro w
    simp [repeatRead,repeatFee,Fee]
  | succ n ih =>
    intro w
    rw [repeatRead,repeatFee]
    exact steps2_ok p ih List.cons w

theorem lists {r : Reader X} {a : Word → ℕ} {f : X → ℕ}
    (p : Billed r a f) : Billed (unpack r) (listFee r a) (fun _ => 0) := by
  intro w
  have y := first_ok w
  unfold Fee at y
  unfold unpack listFee
  cases h : count w with
  | none => rw [h] at y; simp only [Option.bind_none,Fee]; omega
  | some z =>
    obtain ⟨k,v⟩ := z
    have u := first_size w k v h
    rw [h] at y
    dsimp only at y
    have t := repeats p k v
    unfold Fee at t
    simp only [Option.bind_some]
    cases e : repeatRead r k v with
    | none =>
      rw [e] at t
      simp only [Fee]; omega
    | some z =>
      obtain ⟨l,x⟩ := z
      rw [e] at t
      simp only [Fee]; omega

def pointFee := steps2 readInt intFee (steps2 readInt intFee intFee)

theorem point_paid : Billed readPoint pointFee (fun _ => 0) := by
  intro w
  have h := steps2_ok int_paid (steps2_ok int_paid int_paid Prod.mk) Prod.mk w
  simp only [seqRead,Option.map_bind,Function.comp_def,Option.map_map] at h
  exact h

def surfaceCost := steps2 (unpack readPoint) (listFee readPoint pointFee)
  (listFee (unpack readNumber) (listFee readNumber numberFee))

theorem surface_paid : Billed readTable surfaceCost (fun _ => 0) :=
  steps2_ok (lists point_paid) (lists (lists number_paid)) Table.mk

theorem surface_bound (w : Word) : surfaceCost w ≤ 8*(w.length+1) := surface_paid.total w

end VertexDecision.Binary
