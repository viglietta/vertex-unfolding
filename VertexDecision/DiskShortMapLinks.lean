import VertexDecision.DiskShortMap
import VertexDecision.Topology

namespace VertexDecision.DiskSection.ShortBand
open Flare Relation

inductive Arc (d : Fin 3) : Pt → Pt → Prop
  | boundary (a b : Fin 3) (ne : a ≠ b) : Arc d (base a) (base b)
  | spoke (i : Index) : Arc d (base (orig d i)) (band i)
  | ledge (i : Index) : Arc d (band i) (band (next i))
  | peak (i : Index) : Arc d tip (band i)

variable (d : Fin 3)

def edge (x y : Pt) := Arc d x y ∨ Arc d y x
def touches (x y : Pt) (f : Panel) := has d f x ∧ has d f y

set_option maxRecDepth 5000 in
theorem frame_pair : ∀ d k l : Fin 3, k ≠ l → ∃ i : Index,
    ∀ j, sees d j k ∧ sees d j l ↔ j = i := by decide

theorem rim_count {a b : Fin 3} (ne : a ≠ b) :
    ∃! i, touches d (base a) (base b) i := by
  obtain ⟨i,h⟩ := frame_pair d a b ne
  have h0 := (h i).mpr rfl
  refine ⟨side i,⟨⟨rfl,h0.1⟩,⟨rfl,h0.2⟩⟩,?_⟩
  rintro ⟨c,j⟩ ⟨h1,h2⟩
  exact Prod.ext h1.1 ((h j).mp ⟨h1.2,h2.2⟩)

theorem spoke_count (i : Index) : ExactlyTwo (touches d (base (orig d i)) (band i)) := by
  refine ⟨side i,side (before i),fun e => before_ne i (congrArg Prod.snd e.symm),?_⟩
  intro f
  constructor
  · rintro ⟨a,b⟩
    rcases (band_iff d f i).mp b with h|h
    · exact .inl (Prod.ext a.1 h)
    · exact .inr (Prod.ext a.1 h)
  · rintro (rfl|rfl)
    · exact ⟨⟨rfl,.inl rfl⟩,.inl rfl⟩
    · exact ⟨⟨rfl,.inr (congrArg (orig d) (next_before i))⟩,.inr (next_before i)⟩

theorem peak_count (i : Index) : ExactlyTwo (touches d tip (band i)) := by
  refine ⟨cap i,cap (before i),fun e => before_ne i (congrArg Prod.snd e.symm),?_⟩
  intro f
  constructor
  · rintro ⟨a,b⟩
    rcases (band_iff d f i).mp b with h|h
    · exact .inl (Prod.ext a h)
    · exact .inr (Prod.ext a h)
  · rintro (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inr (next_before i)⟩

theorem ledge_count (i : Index) : ExactlyTwo (touches d (band i) (band (next i))) := by
  refine ⟨side i,cap i,by simp [side,cap],?_⟩
  intro f
  constructor
  · rintro ⟨a,b⟩
    have key : ∀ i, before i ≠ next i := by decide
    have e : f.2 = i := by
      rcases (band_iff d f i).mp a with h|h
      · exact h
      rcases (band_iff d f (next i)).mp b with u|u
      · exact (key i (h.symm.trans u)).elim
      · rwa [before_next] at u
    cases fb : f.1
    · exact .inl (Prod.ext fb e)
    · exact .inr (Prod.ext fb e)
  · rintro (rfl|rfl) <;> exact ⟨.inl rfl,.inr rfl⟩

theorem touches_symm {x y : Pt} : touches d x y = touches d y x := by
  funext i
  exact propext and_comm

theorem any_edge {x y : Pt} (h : edge d x y) :
    (∃! f, touches d x y f) ∨ ExactlyTwo (touches d x y) := by
  have dir {a b : Pt} (e : Arc d a b) : (∃! f, touches d a b f) ∨ ExactlyTwo (touches d a b) := by
    cases e with
    | boundary _ _ ne => exact .inl (rim_count d ne)
    | spoke i => exact .inr (spoke_count d i)
    | ledge i => exact .inr (ledge_count d i)
    | peak i => exact .inr (peak_count d i)
  rcases h with e|e
  · exact dir e
  · rw [touches_symm d]
    exact dir e

abbrev LinkNode := Panel ⊕ Pt

def walk (p : Pt) := ReflTransGen (linkEdges (has d) (edge d) p)

theorem backward {p : Pt} {x y : LinkNode} (h : walk d p x y) : walk d p y x := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem join {x y : Pt} {f g : Panel}
    (e : edge d x y) (h : touches d x y f) (k : touches d x y g) :
    walk d x (.inl f) (.inl g) := by
  have a : walk d x (.inl f) (.inr y) := ReflTransGen.single ⟨h.1,e,h.2⟩
  exact ReflTransGen.tail a ⟨k.1,e,k.2⟩

theorem cap_prev (i : Index) : walk d tip (.inl (cap (before i))) (.inl (cap i)) :=
  join d (.inl (.peak i)) ⟨rfl,.inr (next_before i)⟩ ⟨rfl,.inl rfl⟩

theorem tip_reach (f : Panel) (h : has d f tip) : walk d tip (.inl (cap 0)) (.inl f) := by
  have reach (i : Index) : walk d tip (.inl (cap 0)) (.inl (cap i)) := by
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases e : i = 0
      · subst i
        exact ReflTransGen.refl
      have dec := (by decide : ∀ i : Index, i ≠ 0 → (before i).val < i.val) i e
      exact ReflTransGen.trans (ih _ (dec.trans_eq he) _ rfl) (cap_prev d i)
  have eq : f = cap f.2 := Prod.ext h rfl
  rw [eq]
  exact reach _

def first (k : Fin 3) : Index := before ⟨offset d k,by
  have e : ∀ d k, offset d k < 22 := by decide
  exact e d k⟩

def level (k : Fin 3) (i : Index) : ℕ := if k = 0 ∧ i = 21 then 0 else i.val + 1

set_option maxRecDepth 5000 in
theorem rim_step : ∀ (d : Fin 3) k i, sees d i k → i ≠ first d k →
    orig d i = k ∧ sees d (before i) k ∧ level k (before i) < level k i := by decide

theorem rim_reach (k : Fin 3) (f : Panel) (h : has d f (base k)) :
    walk d (base k) (.inl (side (first d k))) (.inl f) := by
  have reach (i : Index) (hi : sees d i k) :
      walk d (base k) (.inl (side (first d k))) (.inl (side i)) := by
    generalize he : level k i = n
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases e : i = first d k
      · subst i
        exact ReflTransGen.refl
      obtain ⟨u,v,dec⟩ := rim_step d k i hi e
      apply ReflTransGen.trans (ih _ (dec.trans_eq he) _ v rfl)
      have adj : edge d (base k) (band i) := by rw [← u]; exact .inl (.spoke i)
      exact join d adj ⟨⟨rfl,v⟩,.inr (next_before i)⟩ ⟨⟨rfl,hi⟩,.inl rfl⟩
  have eq : f = side f.2 := Prod.ext h.1 rfl
  exact eq.symm ▸ reach f.2 h.2

theorem node_reach (i : Index) (f : Panel) (h : has d f (band i)) :
    walk d (band i) (.inl (side i)) (.inl f) := by
  have c : walk d (band i) (.inl (side i)) (.inl (cap i)) :=
    join d (.inl (.ledge i)) ⟨.inl rfl,.inr rfl⟩ ⟨.inl rfl,.inr rfl⟩
  rcases (band_iff d f i).mp h with e|e
  · have eq : f = (f.1,i) := Prod.ext rfl e
    rw [eq]
    cases f.1
    · exact ReflTransGen.refl
    · exact c
  · have eq : f = (f.1,before i) := Prod.ext rfl e
    rw [eq]
    cases f.1
    · exact join d (.inr (.spoke i)) ⟨.inl rfl,⟨rfl,.inl rfl⟩⟩
        ⟨.inr (next_before i),⟨rfl,.inr (congrArg (orig d) (next_before i))⟩⟩
    · exact ReflTransGen.trans c (join d (.inr (.peak i))
        ⟨.inl rfl,rfl⟩ ⟨.inr (next_before i),rfl⟩)

theorem panels_linked (x : Pt) {f g : Panel} (h : has d f x) (k : has d g x) :
    walk d x (.inl f) (.inl g) := by
  rcases x with x|(_|i)
  · exact ReflTransGen.trans (backward d (rim_reach d x f h)) (rim_reach d x g k)
  · exact ReflTransGen.trans (backward d (tip_reach d f h)) (tip_reach d g k)
  · exact ReflTransGen.trans (backward d (node_reach d i f h)) (node_reach d i g k)

theorem from_panel {x : Pt} {a : LinkNode} (h : linkNodes (has d) (edge d) x a) :
    ∃ f, has d f x ∧ walk d x (.inl f) a := by
  cases a with
  | inl f => exact ⟨f,h,ReflTransGen.refl⟩
  | inr y =>
    have tent : ∃ f, touches d x y f := by
      rcases any_edge d (x := x) (y := y) h with ⟨f,p,_⟩|⟨f,_,_,p⟩
      · exact ⟨f,p⟩
      · exact ⟨f,(p f).mpr (.inl rfl)⟩
    obtain ⟨f,a,b⟩ := tent
    exact ⟨f,a,ReflTransGen.single ⟨a,h,b⟩⟩

theorem links (x : Pt) (u v : LinkNode)
    (a : linkNodes (has d) (edge d) x u) (b : linkNodes (has d) (edge d) x v) :
    ReflTransGen (linkEdges (has d) (edge d) x) u v := by
  obtain ⟨f,h,p⟩ := from_panel d a
  obtain ⟨g,k,q⟩ := from_panel d b
  exact ReflTransGen.trans (backward d p) (ReflTransGen.trans (panels_linked d x h k) q)

end VertexDecision.DiskSection.ShortBand
