import VertexDecision.Panels

noncomputable section
namespace VertexDecision.Cap
open scoped Classical

variable {V T P : Type}

def Triangle.has (τ : Triangle V T P) (x : Corner V T P) :=
  x = .inr τ.a ∨ x = .inr τ.b ∨ x = τ.c

def arc {X : Type} (a b c x y : X) :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a)

def Triangle.runs (τ : Triangle V T P) := arc (.inr τ.a) (.inr τ.b) τ.c

theorem Triangle.runs_edges {τ : Triangle V T P} (h : τ.Proper) (b : Bool) (x y : Corner V T P) :
    (τ.order b).runs x y ∨ (τ.order b).runs y x ↔ x ≠ y ∧ τ.has x ∧ τ.has y := by
  unfold Proper at h
  cases b <;> simp only [runs,order,has,arc,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem Triangle.runs_one {τ : Triangle V T P} (h : τ.Proper) {x y : Corner V T P}
    (a : τ.runs x y) (b : τ.runs y x) : False := by
  unfold Proper at h
  unfold runs arc at *
  grind

def H (s : Side T) : Corner V T P := .inr (hub s)
def S (b : Bool) (p : P) (i : Fin 3) : Corner V T P := .inr (slot b p i)

namespace Outline

variable (L : Outline V T P) (special : P)

def low (s : Side T) : Corner V T P := .inl (L.base s)

theorem low_distinct (s : Side T) : L.base s ≠ L.base (turn s) := by
  rintro h
  exact turn_ne s (Prod.ext (L.corners s.2 h.symm) rfl)

theorem mate_end {s : Side T} (h : L.mate s ≠ s) : L.base (turn (L.mate s)) = L.base s := by
  rw [← L.ends _ (L.mate_free h), L.reverse]

def reverseRoof : Raw T P → Bool
  | .inl _ => true
  | .inr (.inl s) => decide (L.mate s ≠ s)
  | .inr (.inr (i,b,p)) => decide (i = 0 ∧ ¬(b = true ∧ p ≠ special))

def D (i : Raw T P) :=
  ((L.roof special i).order (L.reverseRoof special i)).runs

theorem face_edges (i : Raw T P) (x y : Corner V T P) :
    L.D special i x y ∨ L.D special i y x ↔
      x ≠ y ∧ (L.roof special i).has x ∧ (L.roof special i).has y :=
  Triangle.runs_edges (L.roof_proper special i) _ _ _

theorem not_back {i : Raw T P} {x y : Corner V T P}
    (a : L.D special i x y) (b : L.D special i y x) : False :=
  Triangle.runs_one ((L.roof_proper special i).order _) a b

abbrev atSide (s : Side T) : Raw T P := .inr (.inl s)
abbrev atSlot (i : Fin 3) (b : Bool) (p : P) : Raw T P := .inr (.inr (i,b,p))

theorem Dsector (s : Side T) :
    L.D special (.inl s) = arc (H s) (H (prev s)) (L.low s) := rfl

theorem Dflip {s : Side T} (h : L.mate s ≠ s) :
    L.D special (atSide s) = arc (H (L.mate s)) (H s) (L.low s) := by
  rw [D, L.roof_flip special h]
  simp [reverseRoof,h]
  rfl

theorem Dexit (w : Option P) :
    L.D special (atSide (L.wall w)) =
      arc (H (L.wall w)) (S (last special w).1 (last special w).2 2) (L.low (turn (L.wall w))) := by
  rw [D,L.roof_wall]
  simp [reverseRoof,anchored]
  rfl

theorem Dentry (b : Bool) (p : P) (h : ¬(b = true ∧ p ≠ special)) :
    L.D special (atSlot 0 b p) =
      arc (S b p 0) (H (L.wall (host special b p))) (L.low (L.wall (host special b p))) := by
  simp [D,reverseRoof,roof,notch,entryFan,h]
  rfl

theorem Dstart (w : Option P) :
    L.D special (start special w) (H (L.wall w)) (L.low (L.wall w)) := by
  cases w with
  | none =>
    rw [start,Dentry _ _ _ _ (by simp)]
    exact .inr (.inl ⟨by simp [host],by simp [host]⟩)
  | some p =>
    rw [start,Dentry _ _ _ _ (by simp)]
    exact .inr (.inl ⟨by simp [host],by simp [host]⟩)

theorem Dbridge {p : P} (h : p ≠ special) :
    L.D special (atSlot 0 true p) =
      arc (S false p 2) (S true p 0) (H (L.wall (some p))) := by
  simp [D,reverseRoof,roof,notch,entryFan,host,h]
  rfl

theorem Dfirst (b : Bool) (p : P) :
    L.D special (atSlot 1 b p) =
      arc (S b p 0) (S b p 1) (H (L.wall (host special b p))) := rfl

theorem Dsecond (b : Bool) (p : P) :
    L.D special (atSlot 2 b p) =
      arc (S b p 1) (S b p 2) (H (L.wall (host special b p))) := rfl

def beginAt (s : Side T) : Raw T P :=
  if h : L.mate s = s then start special (Classical.choose ((L.fixed s).mp h))
  else atSide s

theorem begin_wall (w : Option P) : L.beginAt special (L.wall w) = start special w := by
  let e := (L.fixed _).mp (L.anchored w)
  have h : Classical.choose e = w := L.wall_injective (Classical.choose_spec e)
  rw [beginAt,dite_eq_left (L.anchored w)]
  exact congrArg (start special) h

theorem Dbegin (s : Side T) :
    L.D special (L.beginAt special s) (H s) (L.low s) := by
  by_cases h : L.mate s = s
  · obtain ⟨w,rfl⟩ := (L.fixed _).mp h
    rw [L.begin_wall]
    exact L.Dstart special w
  · rw [beginAt,dite_eq_right h,L.Dflip special h]
    exact .inr (.inl ⟨rfl,rfl⟩)

theorem Dend (s : Side T) :
    L.D special (atSide (L.mate s)) (L.low (turn s)) (H s) := by
  by_cases h : L.mate s = s
  · rw [h]
    obtain ⟨w,rfl⟩ := (L.fixed _).mp h
    rw [L.Dexit]
    exact .inr (.inr ⟨rfl,rfl⟩)
  · rw [L.Dflip special (L.mate_free h),L.reverse]
    exact .inr (.inr ⟨by rw [low,low,L.ends s h],rfl⟩)

theorem DslotEntry (b : Bool) (p : P) :
    L.D special (atSlot 0 b p) (S b p 0) (H (L.wall (host special b p))) := by
  by_cases h : b = true ∧ p ≠ special
  · rcases h with ⟨rfl,h⟩
    rw [L.Dbridge special h]
    exact .inr (.inl ⟨rfl,by simp [host,h]⟩)
  · rw [L.Dentry special b p h]
    exact .inl ⟨rfl,rfl⟩

theorem DslotExit (b : Bool) (p : P) :
    L.D special (L.after special b p) (H (L.wall (host special b p))) (S b p 2) := by
  by_cases h : b = false ∧ p ≠ special
  · rcases h with ⟨rfl,h⟩
    simp [after,host,h]
    rw [L.Dbridge special h]
    exact .inr (.inr ⟨rfl,rfl⟩)
  · have e : last special (host special b p) = (b,p) := by
      cases b <;> by_cases hp : p = special <;> simp_all [last,host]
    rw [after,ite_eq_right h,L.Dexit special,e]
    exact .inl ⟨rfl,rfl⟩

abbrev Kind (V T P : Type) := V ⊕ Side T ⊕ (Bool × P × Fin 3)

def kind : Corner V T P → Kind V T P
  | .inl l => .inl l
  | .inr (k,.inl (.inl t)) => .inr (.inl (k,t))
  | .inr (k,.inl (.inr p)) => .inr (.inr (false,p,k))
  | .inr (k,.inr p) => .inr (.inr (true,p,k))

@[simp] theorem kind_H (s : Side T) : kind (H s : Corner V T P) = .inr (.inl s) := rfl

@[simp] theorem kind_S (b : Bool) (p : P) (i : Fin 3) :
    kind (S b p i : Corner V T P) = .inr (.inr (b,p,i)) := by cases b <;> rfl

@[simp] theorem kind_low (s : Side T) : kind (L.low s) = .inl (L.base s) := rfl

def lookup (x y : Corner V T P) : Option (Raw T P) :=
  match kind x, kind y with
  | .inl _, .inl _ => none
  | .inl l, .inr (.inl s) => some (if l = L.base s then .inl s else atSide (L.mate s))
  | .inr (.inl s), .inl l =>
      some (if l = L.base s then L.beginAt special s else .inl (turn s))
  | .inr (.inl s), .inr (.inl t) =>
      if t.2 = s.2 then (if t = prev s then some (.inl s) else none)
      else some (atSide t)
  | .inr (.inl _), .inr (.inr (b,p,i)) =>
      some (if i = 2 then L.after special b p else atSlot (i + 1) b p)
  | .inr (.inr (b,p,i)), .inr (.inl _) => some (atSlot i b p)
  | .inr (.inr (_,_,k)), .inr (.inr (b,p,i)) =>
      if k + 1 = i then some (atSlot i b p) else none
  | .inl _, .inr (.inr (b,p,i)) => if i = 0 then some (atSlot 0 b p) else none
  | .inr (.inr (b,p,i)), .inl _ =>
      if i = 2 then some (atSide (L.wall (host special b p))) else none

inductive Border : Corner V T P → Corner V T P → Prop
  | opening (s : Side T) : Border (H s) (H (prev s))
  | left (b : Bool) (p : P) (h : ¬(b = true ∧ p ≠ special)) :
      Border (L.low (L.wall (host special b p))) (S b p 0)
  | first (b : Bool) (p : P) : Border (S b p 0) (S b p 1)
  | second (b : Bool) (p : P) : Border (S b p 1) (S b p 2)
  | bridge (p : P) (h : p ≠ special) : Border (S false p 2) (S true p 0)
  | right (w : Option P) :
      Border (S (last special w).1 (last special w).2 2) (L.low (turn (L.wall w)))

theorem border_empty {x y : Corner V T P} (a : L.Border special x y) :
    L.lookup special y x = none := by
  cases a with
  | opening s =>
    have h : s ≠ prev (prev s) := fun e =>
      (by decide : ∀ i : Fin 3, i ≠ i+2+2) s.1 (congrArg Prod.fst e)
    simp [lookup,h,show (prev s).2 = s.2 from rfl]
  | left | right => simp [lookup]
  | first | second | bridge => simp [lookup]

theorem border_live {x y : Corner V T P} (a : L.Border special x y) :
    ∃ i, L.D special i x y := by
  cases a with
  | opening s => exact ⟨.inl s, .inl ⟨rfl,rfl⟩⟩
  | left b p h =>
    refine ⟨atSlot 0 b p,?_⟩
    rw [L.Dentry special b p h]
    exact .inr (.inr ⟨rfl,rfl⟩)
  | first b p => exact ⟨atSlot 1 b p,.inl ⟨rfl,rfl⟩⟩
  | second b p => exact ⟨atSlot 2 b p,.inl ⟨rfl,rfl⟩⟩
  | bridge p h =>
    refine ⟨atSlot 0 true p,?_⟩
    rw [L.Dbridge special h]
    exact .inl ⟨rfl,rfl⟩
  | right w =>
    refine ⟨atSide (L.wall w),?_⟩
    rw [L.Dexit]
    exact .inr (.inl ⟨rfl,rfl⟩)

def Record (i : Raw T P) (x y : Corner V T P) :=
  L.lookup special x y = some i ∧ (L.Border special x y ∨ ∃ j, L.D special j y x)

theorem sector_darts (s : Side T) {x y : Corner V T P} (a : L.D special (.inl s) x y) :
    L.Record special (.inl s) x y := by
  rw [Dsector] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simp [lookup,show (prev s).2 = s.2 from rfl],.inl (.opening s)⟩
  · have ne : L.base s ≠ L.base (prev s) := by
      simpa using Ne.symm (L.low_distinct (prev s))
    refine ⟨by simp [lookup,ne],.inr ⟨atSide (L.mate (prev s)),?_⟩⟩
    simpa using L.Dend special (prev s)
  · exact ⟨by simp [lookup],.inr ⟨_,L.Dbegin special s⟩⟩

theorem flip_darts {s : Side T} (h : L.mate s ≠ s) {x y : Corner V T P}
    (a : L.D special (atSide s) x y) : L.Record special (atSide s) x y := by
  rw [L.Dflip special h] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨by simp [lookup,Ne.symm (L.mate_distinct h)],.inr ⟨atSide (L.mate s),?_⟩⟩
    rw [L.Dflip special (L.mate_free h),L.reverse]
    exact .inl ⟨rfl,rfl⟩
  · exact ⟨by simp [lookup,beginAt,h],.inr ⟨.inl s,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  · have ne : L.base s ≠ L.base (L.mate s) := by rw [L.ends _ h]; exact L.low_distinct s
    refine ⟨by simp [lookup,ne,L.reverse s],.inr ⟨.inl (turn (L.mate s)),?_⟩⟩
    rw [Dsector,prev_turn]
    exact .inr (.inl ⟨rfl,by rw [low,low,L.mate_end h]⟩)

theorem exit_darts (w : Option P) {x y : Corner V T P}
    (a : L.D special (atSide (L.wall w)) x y) :
    L.Record special (atSide (L.wall w)) x y := by
  rw [Dexit] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨by simp [lookup,after_exit],
      .inr ⟨atSlot 2 (last special w).1 (last special w).2,?_⟩⟩
    rw [Dsecond,host_last]
    exact .inr (.inl ⟨rfl,rfl⟩)
  · exact ⟨by simp [lookup,host_last],.inl (.right w)⟩
  · refine ⟨by simp [lookup,Ne.symm (L.low_distinct (L.wall w)),anchored],
      .inr ⟨.inl (turn (L.wall w)),?_⟩⟩
    rw [Dsector,prev_turn]
    exact .inr (.inl ⟨rfl,rfl⟩)

theorem entry_darts (b : Bool) (p : P) (h : ¬(b = true ∧ p ≠ special))
    {x y : Corner V T P} (a : L.D special (atSlot 0 b p) x y) :
    L.Record special (atSlot 0 b p) x y := by
  rw [L.Dentry special b p h] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simp [lookup],.inr ⟨atSlot 1 b p,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  · have e : start special (host special b p) = (atSlot 0 b p : Raw T P) := by
      cases b <;> simp_all [host,start,atSlot]
    exact ⟨by simp [lookup,begin_wall,e],
      .inr ⟨.inl (L.wall (host special b p)),.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  · exact ⟨by simp [lookup],.inl (.left b p h)⟩

theorem bridge_darts {p : P} (h : p ≠ special)
    {x y : Corner V T P} (a : L.D special (atSlot 0 true p) x y) :
    L.Record special (atSlot 0 true p) x y := by
  rw [L.Dbridge special h] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simp [lookup],.inl (.bridge p h)⟩
  · refine ⟨by simp [lookup],.inr ⟨atSlot 1 true p,?_⟩⟩
    rw [Dfirst]
    exact .inr (.inr ⟨by simp [host,h],rfl⟩)
  · refine ⟨by simp [lookup,after,h],.inr ⟨atSlot 2 false p,?_⟩⟩
    rw [Dsecond]
    exact .inr (.inl ⟨rfl,by simp [host]⟩)

theorem lower_darts (b : Bool) (p : P)
    {x y : Corner V T P} (a : L.D special (atSlot 1 b p) x y) :
    L.Record special (atSlot 1 b p) x y := by
  rw [Dfirst] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simp [lookup],.inl (.first b p)⟩
  · exact ⟨by simp [lookup],.inr ⟨atSlot 2 b p,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  · exact ⟨by simp [lookup],.inr ⟨_,L.DslotEntry special b p⟩⟩

theorem upper_darts (b : Bool) (p : P)
    {x y : Corner V T P} (a : L.D special (atSlot 2 b p) x y) :
    L.Record special (atSlot 2 b p) x y := by
  rw [Dsecond] at a
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simp [lookup],.inl (.second b p)⟩
  · exact ⟨by simp [lookup],.inr ⟨_,L.DslotExit special b p⟩⟩
  · exact ⟨by simp [lookup],.inr ⟨atSlot 1 b p,.inr (.inl ⟨rfl,rfl⟩)⟩⟩

theorem darts {i : Raw T P} {x y : Corner V T P} (a : L.D special i x y) :
    L.Record special i x y := by
  rcases i with s|s|⟨k,b,p⟩
  · exact L.sector_darts special s a
  · by_cases h : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp h
      exact L.exit_darts special w a
    · exact L.flip_darts special h a
  · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) k with rfl|rfl|rfl
    · by_cases h : b = true ∧ p ≠ special
      · obtain ⟨rfl,h⟩ := h
        exact L.bridge_darts special h a
      · exact L.entry_darts special b p h a
    · exact L.lower_darts special b p a
    · exact L.upper_darts special b p a

theorem edge_injective {i j : Raw T P} {x y : Corner V T P}
    (a : L.D special i x y) (b : L.D special j x y) : i = j :=
  Option.some.inj ((L.darts special a).1.symm.trans (L.darts special b).1)

theorem boundary_count {x y : Corner V T P} (a : L.Border special x y) :
    (∃! i, L.D special i x y) ∧ ¬∃ i, L.D special i y x := by
  obtain ⟨i,e⟩ := L.border_live special a
  refine ⟨⟨i,e,fun _ m => L.edge_injective special m e⟩,?_⟩
  rintro ⟨j,ej⟩
  have stop := L.border_empty special a
  rw [(L.darts special ej).1] at stop
  contradiction

theorem interior_count {i : Raw T P} {x y : Corner V T P} (a : L.D special i x y)
    (away : ¬L.Border special x y) :
    ∃ j, j ≠ i ∧ L.D special j y x ∧
      ∀ k, (L.roof special k).has x ∧ (L.roof special k).has y ↔ k = i ∨ k = j := by
  obtain ⟨j,e⟩ := (L.darts special a).2.resolve_left away
  have ha := (L.face_edges special i x y).mp (.inl a)
  refine ⟨j,fun eq => L.not_back special a (eq ▸ e),e,?_⟩
  intro k
  constructor
  · intro m
    rcases (L.face_edges special k x y).mpr ⟨ha.1,m⟩ with b|b
    · exact .inl (L.edge_injective special b a)
    · exact .inr (L.edge_injective special b e)
  · rintro (rfl|rfl)
    · exact ha.2
    · exact ((L.face_edges special _ x y).mp (.inr e)).2

end Outline
end VertexDecision.Cap
