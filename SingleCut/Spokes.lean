import SingleCut.Masks
import SingleCut.Lift

namespace SingleCut.Spokes
open Column

variable {ι J : Type} {m : Nat}

inductive Part where
  | P | Q | Y
  deriving DecidableEq, Repr

inductive Site (ι J : Type) where
  | pair (label : ι × Bool) (part : Part)
  | ordinary (item : J)
  deriving DecidableEq, Repr

def setting : Seat → Part → Bool
  | .p, .P => true
  | .vacantP, .Y => true
  | .q, .Q => true
  | .q, .Y => true
  | _, _ => false

theorem allowed (p q y : Bool) :
    (if y then p = false else q = false) ↔
    ∃ s, setting s .P = p ∧ setting s .Q = q ∧ setting s .Y = y := by
  constructor
  · cases p <;> cases q <;> cases y <;> intro hy
    all_goals first
      | exact ⟨.p, rfl, rfl, rfl⟩
      | exact ⟨.vacantQ, rfl, rfl, rfl⟩
      | exact ⟨.vacantP, rfl, rfl, rfl⟩
      | exact ⟨.q, rfl, rfl, rfl⟩
      | cases hy
  · rintro ⟨s,rfl,rfl,rfl⟩
    cases s <;> rfl

theorem turn_changes_one {u v : Seat} (move : Turn u v) :
    ∃ t, setting u t ≠ setting v t ∧ ∀ w, w ≠ t → setting u w = setting v w := by
  induction move with
  | drop => exact ⟨.P, by decide, by intro w; cases w <;> simp [setting]⟩
  | transfer => exact ⟨.Y, by decide, by intro w; cases w <;> simp [setting]⟩
  | insert => exact ⟨.Q, by decide, by intro w; cases w <;> simp [setting]⟩
  | back _ ih =>
    obtain ⟨t,change,same⟩ := ih
    exact ⟨t,change.symm,fun w hw => (same w hw).symm⟩

def bit (a : Seats ι) (j : Switches J) : Site ι J → Bool
  | .pair l t => setting (a l) t
  | .ordinary k => j k

structure Layout (ι J : Type) (m : Nat) where
  edge : Site ι J → Bool → Fin m
  lookup : Fin m → Option (Site ι J × Bool)
  assigned : ∀ s b, lookup (edge s b) = some (s,b)
  covers : ∀ k s b, lookup k = some (s,b) → edge s b = k
  fixed : Masks.Mask m

theorem Layout.distinct (layout : Layout ι J m) {s t : Site ι J} {b c : Bool}
    (he : layout.edge s b = layout.edge t c) : s = t ∧ b = c := by
  have eq := congrArg layout.lookup he
  simpa only [layout.assigned, Option.some.injEq, Prod.mk.injEq] using eq

private def choices (h : Hardware ι J) : List (Site ι J × Bool) :=
  let sites : List (Site ι J) := h.labels.flatMap (fun l =>
    [.pair l .P, .pair l .Q, .pair l .Y]) ++ h.items.map Site.ordinary
  sites.flatMap fun s => [(s,false),(s,true)]

private theorem listed (h : Hardware ι J) (s : Site ι J) (b : Bool) :
    (s,b) ∈ choices h := by
  unfold choices
  refine List.mem_flatMap.mpr ⟨s,?_,by cases b <;> simp⟩
  cases s with
  | pair l t =>
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨l,h.cover l,by cases t <;> simp⟩))
  | ordinary j =>
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,h.allItems j,rfl⟩))

def Layout.ofDistinct (h : Hardware ι J) (edge : Site ι J → Bool → Fin m)
    (inj : ∀ s t b c, edge s b = edge t c → s = t ∧ b = c)
    (fixed : Masks.Mask m) : Layout ι J m where
  edge := edge
  lookup k := (choices h).find? fun w => edge w.1 w.2 == k
  assigned := by
    intro s b
    let check : Site ι J × Bool → Bool := fun w => edge w.1 w.2 == edge s b
    have hs : ((choices h).find? check).isSome = true :=
      List.find?_isSome.mpr ⟨(s,b),listed h s b,by simp [check]⟩
    obtain ⟨⟨t,c⟩, found⟩ := Option.isSome_iff_exists.mp hs
    have test := List.find?_some found
    have ht : edge t c = edge s b := eq_of_beq test
    obtain ⟨rfl,rfl⟩ := inj t s c b ht
    exact found
  covers := by
    intro k s b hk
    have test := List.find?_some hk
    exact eq_of_beq test
  fixed := fixed

def place (layout : Layout ι J m) (a : Seats ι) (j : Switches J) : Masks.Mask m :=
  fun k => match layout.lookup k with
  | some (s,b) => bit a j s == b
  | none => layout.fixed k

@[simp] theorem at_edge (layout : Layout ι J m) (a : Seats ι) (j : Switches J)
    (s : Site ι J) (b : Bool) :
    place layout a j (layout.edge s b) = (bit a j s == b) := by
  simp [place, layout.assigned]

theorem exchange (layout : Layout ι J m) (valid : Masks.Mask m → Bool)
    {a b : Seats ι} {i j : Switches J}
    (v₁ : valid (place layout a i) = true) (v₂ : valid (place layout b j) = true)
    (s : Site ι J) (diff : bit a i s ≠ bit b j s)
    (same : ∀ t, t ≠ s → bit a i t = bit b j t) :
    Masks.Step valid (place layout a i) (place layout b j) := by
  refine ⟨v₁,v₂,layout.edge s (bit a i s),layout.edge s (bit b j s),
    by simp, by simp [diff.symm], by simp [diff], by simp, ?_⟩
  intro k h₁ h₂
  cases hk : layout.lookup k with
  | none => simp [place,hk]
  | some w =>
    rcases w with ⟨t,c⟩
    by_cases eq : t = s
    · subst t
      have he := layout.covers k s c hk
      have h₃ : c = bit a i s ∨ c = bit b j s := by
        cases c <;> cases hu : bit a i s <;> cases hv : bit b j s <;> simp_all
      rcases h₃ with rfl|rfl
      · exact (h₁ he.symm).elim
      · exact (h₂ he.symm).elim
    · simp [place,hk,same t eq]

theorem realizes (h : Hardware ι J) (layout : Layout ι J m) (valid : Masks.Mask m → Bool)
    (g2 : ∀ a j, Fits h a j → valid (place layout a j) = true) :
    Realizes h (Masks.Step valid) (place layout) where
  turn := by
    intro a b j l fa fb move rest
    obtain ⟨t,change,same⟩ := turn_changes_one move
    refine exchange layout valid (g2 _ _ fa) (g2 _ _ fb) (.pair l t) change ?_
    intro s hn
    cases s with
    | ordinary => rfl
    | pair k u =>
      by_cases eq : k = l
      · subst k
        exact same u (by intro e; subst u; exact hn rfl)
      · simp [bit,rest k eq]
  toggle := by
    intro a i j l fi fj change rest
    refine exchange layout valid (g2 _ _ fi) (g2 _ _ fj) (.ordinary l) change ?_
    intro s hn
    cases s with
    | pair => rfl
    | ordinary k => exact rest k (by intro e; subst k; exact hn rfl)

end SingleCut.Spokes
