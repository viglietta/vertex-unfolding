import VertexDecision.Rotate
import VertexDecision.Topology

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Relation
open scoped Classical

variable {V T P : Type} (L : Outline V T P) (special : P)

def uses (i : Raw T P) := (L.roof special i).has
def adjacent (x y : Corner V T P) := ∃ i, L.D special i x y ∨ L.D special i y x

abbrev Node (V T P : Type) := Raw T P ⊕ Corner V T P

def Walk (x : Corner V T P) :=
  ReflTransGen (linkEdges (L.uses special) (L.adjacent special) x)

theorem back {x : Corner V T P} {a b : Node V T P}
    (h : L.Walk special x a b) : L.Walk special x b a := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem pass {x y : Corner V T P} {i j : Raw T P}
    (a : L.D special i x y) (b : L.D special j y x) :
    L.Walk special x (.inl i) (.inl j) := by
  have fi := ((L.face_edges special i x y).mp (.inl a)).2
  have fj := ((L.face_edges special j x y).mp (.inr b)).2
  have adj : L.adjacent special x y := ⟨i,.inl a⟩
  exact (ReflTransGen.single (r := linkEdges (L.uses special) (L.adjacent special) x)
    (a := .inl i) (b := .inr y) ⟨fi.1,adj,fi.2⟩).tail ⟨fj.1,adj,fj.2⟩

def home (x : Corner V T P) : Raw T P :=
  match kind x with
  | .inl v =>
    if e : ∃ w, L.base (L.wall w) = v then .inl (L.wall (Classical.choose e))
    else .inl (L.wall none)
  | .inr (.inl s) => .inl s
  | .inr (.inr (b,p,i)) => atSlot i b p

def Attached (x : Corner V T P) (i : Raw T P) :=
  L.Walk special x (.inl (L.home x)) (.inl i)

theorem extend {x y : Corner V T P} {i j : Raw T P} (h : L.Attached special x i)
    (a : L.D special i x y) (b : L.D special j y x) : L.Attached special x j :=
  ReflTransGen.trans h (L.pass special a b)

theorem extend_back {x y : Corner V T P} {i j : Raw T P} (h : L.Attached special x i)
    (a : L.D special i y x) (b : L.D special j x y) : L.Attached special x j :=
  ReflTransGen.trans h (L.back special (L.pass special b a))

theorem at_hub (s : Side T) : L.Attached special (H s) (.inl s) :=
  ReflTransGen.refl

theorem at_slot (i : Fin 3) (b : Bool) (p : P) :
    L.Attached special (S b p i) (atSlot i b p) := by
  cases b <;> exact ReflTransGen.refl

theorem hub_begin (s : Side T) : L.Attached special (H s) (L.beginAt special s) :=
  L.extend_back special (L.at_hub special s) (.inr (.inr ⟨rfl,rfl⟩)) (L.Dbegin special s)

theorem at_start (w : Option P) : L.Attached special (H (L.wall w)) (start special w) := by
  rw [← L.begin_wall special w]
  exact L.hub_begin special (L.wall w)

theorem fan (b : Bool) (p : P)
    (h : L.Attached special (H (L.wall (host special b p))) (atSlot 0 b p)) :
    let x : Corner V T P := H (L.wall (host special b p))
    L.Attached special x (atSlot 1 b p) ∧
    L.Attached special x (atSlot 2 b p) ∧
    L.Attached special x (L.after special b p) := by
  let x : Corner V T P := H (L.wall (host special b p))
  have f : L.Attached special x (atSlot 1 b p) :=
    L.extend_back special h (L.DslotEntry special b p) (.inr (.inr ⟨rfl,rfl⟩))
  have g : L.Attached special x (atSlot 2 b p) :=
    L.extend_back special f (y := S b p 1) (.inr (.inl ⟨rfl,rfl⟩)) (.inr (.inr ⟨rfl,rfl⟩))
  exact ⟨f,g,L.extend_back special g (.inr (.inl ⟨rfl,rfl⟩)) (L.DslotExit special b p)⟩

theorem hub_slot (b : Bool) (p : P) :
    L.Attached special (H (L.wall (host special b p))) (atSlot 0 b p) := by
  have h : L.Attached special (H (L.wall (host special false p))) (atSlot 0 false p) := by
    simpa [host,start] using L.at_start special (some p)
  cases b
  · exact h
  · by_cases hp : p = special
    · subst p
      simpa [host,start] using L.at_start special none
    · simpa [host,after,hp] using (L.fan special false p h).2.2

theorem hub_exit (w : Option P) :
    L.Attached special (H (L.wall w)) (atSide (L.wall w)) := by
  have all (b p) := (L.fan special b p (L.hub_slot special b p)).2.2
  simpa only [host_last,after_exit] using all (last special w).1 (last special w).2

theorem hub_joint (s : Side T) : L.Attached special (H s) (atSide s) := by
  by_cases h : L.mate s = s
  · obtain ⟨w,rfl⟩ := (L.fixed _).mp h
    exact L.hub_exit special w
  · simpa [beginAt,h] using L.hub_begin special s

theorem hub_end (s : Side T) : L.Attached special (H s) (atSide (L.mate s)) := by
  by_cases h : L.mate s = s
  · rw [h]
    exact L.hub_joint special s
  · apply L.extend_back special (L.hub_joint special s) (y := H (L.mate s))
    · rw [L.Dflip special h]
      exact .inl ⟨rfl,rfl⟩
    · rw [L.Dflip special (L.mate_free h),L.reverse]
      exact .inl ⟨rfl,rfl⟩

theorem hub_next (s : Side T) : L.Attached special (H s) (.inl (turn s)) := by
  apply L.extend_back special (L.hub_end special s) (L.Dend special s)
  rw [Dsector,prev_turn]
  exact .inr (.inl ⟨rfl,rfl⟩)

theorem slot_next (b : Bool) (p : P) :
    L.Attached special (S b p 0) (atSlot 1 b p) ∧
    L.Attached special (S b p 1) (atSlot 2 b p) ∧
    L.Attached special (S b p 2) (L.after special b p) := by
  exact ⟨L.extend special (L.at_slot special 0 b p) (L.DslotEntry special b p)
      (.inr (.inr ⟨rfl,rfl⟩)),
    L.extend special (L.at_slot special 1 b p) (y := H (L.wall (host special b p)))
      (.inr (.inl ⟨rfl,rfl⟩)) (.inr (.inr ⟨rfl,rfl⟩)),
    L.extend special (L.at_slot special 2 b p) (.inr (.inl ⟨rfl,rfl⟩))
      (L.DslotExit special b p)⟩

theorem low_of_next {s t : Side T} (st : L.rotation s t)
    (h : L.Attached special (L.low t) (.inl t)) :
    L.Attached special (L.low s) (.inl s) := by
  obtain ⟨free,rfl⟩ := st
  have same : L.low (turn (L.mate s)) = L.low s := congrArg Sum.inl (L.mate_end free)
  rw [same] at h
  have atFlip : L.Attached special (L.low s) (atSide s) := by
    apply L.extend_back special h (y := H (L.mate s))
    · rw [Dsector,prev_turn,same]
      exact .inr (.inl ⟨rfl,rfl⟩)
    · rw [L.Dflip special free]
      exact .inr (.inr ⟨rfl,rfl⟩)
  apply L.extend_back special atFlip (y := H s)
  · rw [L.Dflip special free]
    exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)

theorem home_wall (w : Option P) : L.home (L.low (L.wall w)) = .inl (L.wall w) := by
  have e : ∃ u, L.base (L.wall u) = L.base (L.wall w) := ⟨w,rfl⟩
  have eq : Classical.choose e = w := L.unique (Classical.choose_spec e)
  simp only [home,kind_low,dite_eq_left e,eq]

variable [Fintype T] [Fintype P]
variable (count : Fintype.card T + 2 = Fintype.card (Option P))

include count

theorem at_low (s : Side T) : L.Attached special (L.low s) (.inl s) := by
  obtain ⟨w,path⟩ := L.rotate_to_boundary count s
  have base : L.Attached special (L.low (L.wall w)) (.inl (L.wall w)) := by
    rw [Attached,home_wall]
    exact ReflTransGen.refl
  suffices ∀ t, ReflTransGen L.rotation s t →
      L.Attached special (L.low t) (.inl t) → L.Attached special (L.low s) (.inl s) from
    this (L.wall w) path base
  intro t h
  induction h with
  | refl => exact id
  | tail _ e ih => exact fun a => ih (L.low_of_next special e a)

theorem low_begin (s : Side T) : L.Attached special (L.low s) (L.beginAt special s) :=
  L.extend special (L.at_low special count s) (.inr (.inr ⟨rfl,rfl⟩)) (L.Dbegin special s)

theorem low_end (s : Side T) : L.Attached special (L.low (turn s)) (atSide (L.mate s)) := by
  apply L.extend_back special (L.at_low special count (turn s)) _ (L.Dend special s)
  rw [Dsector,prev_turn]
  exact .inr (.inl ⟨rfl,rfl⟩)

theorem all_attached (i : Raw T P) (x : Corner V T P) (h : L.uses special i x) :
    L.Attached special x i := by
  rcases i with s|s|⟨k,b,p⟩
  · rcases h with rfl|rfl|rfl
    · simpa [roof,sector,H] using L.hub_next special (prev s)
    · exact L.at_hub special s
    · exact L.at_low special count s
  · by_cases eq : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp eq
      rw [uses,L.roof_wall] at h
      rcases h with rfl|rfl|rfl
      · exact L.hub_exit special w
      · have next := (L.slot_next special (last special w).1 (last special w).2).2.2
        rw [after_exit] at next
        exact next
      · simpa [anchored,exitFan,low] using L.low_end special count (L.wall w)
    · rw [uses,L.roof_flip special eq] at h
      rcases h with rfl|rfl|rfl
      · exact L.hub_joint special s
      · have h' := L.hub_end special (L.mate s)
        rw [L.reverse] at h'
        exact h'
      · simpa [beginAt,eq,flip,low] using L.low_begin special count s
  · have f := L.fan special b p (L.hub_slot special b p)
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) k with rfl|rfl|rfl
    · by_cases bridge : b = true ∧ p ≠ special
      · obtain ⟨rfl,hp⟩ := bridge
        simp only [uses,roof,notch,entryFan,Triangle.has,true_and,ite_eq_left hp] at h
        rcases h with rfl|rfl|rfl
        · simpa [after,hp,S] using (L.slot_next special false p).2.2
        · exact L.at_slot special 0 true p
        · exact L.hub_slot special true p
      · simp only [uses,roof,notch,entryFan,Triangle.has,ite_eq_right bridge] at h
        rcases h with rfl|rfl|rfl
        · exact L.hub_slot special b p
        · exact L.at_slot special 0 b p
        · have z := L.low_begin special count (L.wall (host special b p))
          rw [begin_wall] at z
          cases b <;> simp_all [host,start,low]
    · rcases h with rfl|rfl|rfl
      · exact (L.slot_next special b p).1
      · exact L.at_slot special 1 b p
      · exact f.1
    · rcases h with rfl|rfl|rfl
      · exact (L.slot_next special b p).2.1
      · exact L.at_slot special 2 b p
      · exact f.2.1

theorem attached_node (x : Corner V T P) (u : Node V T P)
    (h : linkNodes (L.uses special) (L.adjacent special) x u) :
    L.Walk special x (.inl (L.home x)) u := by
  rcases u with i|y
  · exact L.all_attached special count i x h
  · obtain ⟨i,e⟩ := h
    have f := ((L.face_edges special i x y).mp e).2
    exact ReflTransGen.tail (L.all_attached special count i x f.1) ⟨f.1,⟨i,e⟩,f.2⟩

theorem roof_links (x : Corner V T P) (a b : Node V T P)
    (ha : linkNodes (L.uses special) (L.adjacent special) x a)
    (hb : linkNodes (L.uses special) (L.adjacent special) x b) :
    ReflTransGen (linkEdges (L.uses special) (L.adjacent special) x) a b :=
  ReflTransGen.trans (L.back special (L.attached_node special count x a ha))
    (L.attached_node special count x b hb)

end VertexDecision.Cap.Outline
