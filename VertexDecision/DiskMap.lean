import VertexDecision.SectionData
import VertexDecision.Topology

noncomputable section
namespace VertexDecision.DiskMap
open DiskSection Flare Relation

abbrev Pt := Fin 3 ⊕ Option Index
abbrev Panel := Bool × Index

def base (k : Fin 3) : Pt := .inl k
def band (i : Index) : Pt := .inr (some i)
def tip : Pt := .inr none
def orig (i : Index) : Fin 3 := (node i).origin
def before (i : Index) : Index := i - 1
def side (i : Index) : Panel := (false,i)
def cap (i : Index) : Panel := (true,i)

theorem count : Fintype.card Panel = 56 ∧ Fintype.card Pt = 32 := by
  simp [Panel,Pt,Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

def seq (i : Index) : List Pt :=
  if orig i = orig (next i) then [base (orig i),band i,band (next i)]
  else [base (orig i),band i,band (next i),base (orig (next i))]

def cycle (f : Panel) : List Pt :=
  if f.1 then [tip,band (next f.2),band f.2] else seq f.2

def sees (i : Index) (k : Fin 3) := orig i = k ∨ orig (next i) = k

instance (i : Index) (k : Fin 3) : Decidable (sees i k) := by unfold sees; infer_instance

def has (f : Panel) : Pt → Prop
  | .inl k => f.1 = false ∧ sees f.2 k
  | .inr (some j) => f.2 = j ∨ next f.2 = j
  | .inr none => f.1 = true

theorem cycle_has (f : Panel) (x : Pt) : x ∈ cycle f ↔ has f x := by
  rcases f with ⟨b,i⟩
  rcases x with k|(_|j) <;> cases b <;> by_cases e : orig i = orig (next i) <;>
    simp [cycle,has,base,band,tip,seq,sees,e,eq_comm,or_comm]

theorem simple : ∀ i, (cycle i).Nodup ∧ 3 ≤ (cycle i).length ∧ (cycle i).length ≤ 4 := by decide

@[simp] theorem next_before : ∀ i, next (before i) = i := by decide
@[simp] theorem before_next : ∀ i, before (next i) = i := by decide
theorem next_ne : ∀ i, next i ≠ i := by decide
theorem before_ne : ∀ i, before i ≠ i := by decide

def reserve (k : Fin 3) (n : Fin 8) : Index :=
  ⟨if k = 0 then n.val else if k = 2 then 9+n.val else 18+n.val,by split_ifs <;> omega⟩

theorem reservation : ∀ k n, orig (reserve k n) = k ∧ orig (next (reserve k n)) = k := by decide

theorem reserves_inj {k l : Fin 3} {n m : Fin 8} (h : reserve k n = reserve l m) :
    k = l ∧ n = m := by
  have e := (reservation k n).1.symm.trans ((congrArg orig h).trans (reservation l m).1)
  subst l
  refine ⟨rfl,Fin.ext ?_⟩
  have v := congrArg Fin.val h
  unfold reserve at v
  dsimp at v
  split_ifs at v <;> omega

theorem access (k : Fin 3) (n : Fin 8) :
    cycle (side (reserve k n)) = [base k,band (reserve k n),band (next (reserve k n))] := by
  simp [cycle,side,seq,(reservation k n).1,(reservation k n).2]

def changing (i : Index) := orig i ≠ orig (next i)
theorem trapezoids : ∀ i, orig i ≠ orig (next i) ↔ i = 8 ∨ i = 17 ∨ i = 27 := by decide

inductive Arc : Pt → Pt → Prop
  | boundary (a b : Fin 3) (ne : a ≠ b) : Arc (base a) (base b)
  | spoke (i : Index) : Arc (base (orig i)) (band i)
  | ledge (i : Index) : Arc (band i) (band (next i))
  | peak (i : Index) : Arc tip (band i)

def edge (x y : Pt) := Arc x y ∨ Arc y x
def touches (x y : Pt) (f : Panel) := has f x ∧ has f y

theorem frame_pair : ∀ k l : Fin 3, k ≠ l → ∃ i : Index,
    ∀ j, sees j k ∧ sees j l ↔ j = i := by decide

theorem rim_count {a b : Fin 3} (ne : a ≠ b) :
    ∃! i, touches (base a) (base b) i := by
  obtain ⟨i,h⟩ := frame_pair a b ne
  have h0 := (h i).mpr rfl
  refine ⟨side i,⟨⟨rfl,h0.1⟩,⟨rfl,h0.2⟩⟩,?_⟩
  rintro ⟨c,j⟩ ⟨h1,h2⟩
  exact Prod.ext h1.1 ((h j).mp ⟨h1.2,h2.2⟩)

theorem band_iff (f : Panel) (i : Index) : has f (band i) ↔ f.2 = i ∨ f.2 = before i := by
  change f.2 = i ∨ next f.2 = i ↔ _
  rw [show next f.2 = i ↔ f.2 = before i from
    ⟨fun h => by rw [← h,before_next], fun h => by rw [h,next_before]⟩]

theorem spoke_count (i : Index) : ExactlyTwo (touches (base (orig i)) (band i)) := by
  refine ⟨side i,side (before i),fun e => before_ne i (congrArg Prod.snd e.symm),?_⟩
  intro f
  constructor
  · rintro ⟨a,b⟩
    rcases (band_iff f i).mp b with h|h
    · exact .inl (Prod.ext a.1 h)
    · exact .inr (Prod.ext a.1 h)
  · rintro (rfl|rfl)
    · exact ⟨⟨rfl,.inl rfl⟩,.inl rfl⟩
    · exact ⟨⟨rfl,.inr (congrArg orig (next_before i))⟩,.inr (next_before i)⟩

theorem peak_count (i : Index) : ExactlyTwo (touches tip (band i)) := by
  refine ⟨cap i,cap (before i),fun e => before_ne i (congrArg Prod.snd e.symm),?_⟩
  intro f
  constructor
  · rintro ⟨a,b⟩
    rcases (band_iff f i).mp b with h|h
    · exact .inl (Prod.ext a h)
    · exact .inr (Prod.ext a h)
  · rintro (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inr (next_before i)⟩

theorem ledge_count (i : Index) : ExactlyTwo (touches (band i) (band (next i))) := by
  refine ⟨side i,cap i,by simp [side,cap],?_⟩
  intro f
  constructor
  · rintro ⟨a,b⟩
    have key : ∀ i, before i ≠ next i := by decide
    have e : f.2 = i := by
      rcases (band_iff f i).mp a with h|h
      · exact h
      rcases (band_iff f (next i)).mp b with u|u
      · exact (key i (h.symm.trans u)).elim
      · rwa [before_next] at u
    cases fb : f.1
    · exact .inl (Prod.ext fb e)
    · exact .inr (Prod.ext fb e)
  · rintro (rfl|rfl) <;> exact ⟨.inl rfl,.inr rfl⟩

theorem touches_symm {x y : Pt} : touches x y = touches y x := by
  funext i
  exact propext and_comm

theorem any_edge {x y : Pt} (h : edge x y) :
    (∃! f, touches x y f) ∨ ExactlyTwo (touches x y) := by
  have dir {a b : Pt} (e : Arc a b) : (∃! f, touches a b f) ∨ ExactlyTwo (touches a b) := by
    cases e with
    | boundary _ _ ne => exact .inl (rim_count ne)
    | spoke i => exact .inr (spoke_count i)
    | ledge i => exact .inr (ledge_count i)
    | peak i => exact .inr (peak_count i)
  rcases h with e|e
  · exact dir e
  · rw [touches_symm]
    exact dir e

abbrev Node := Panel ⊕ Pt

def walk (p : Pt) := ReflTransGen (linkEdges has edge p)

theorem backward {p : Pt} {x y : Node} (h : walk p x y) : walk p y x := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    apply ReflTransGen.head _ ih
    cases a <;> cases b <;> exact e

theorem join {x y : Pt} {f g : Panel}
    (e : edge x y) (h : touches x y f) (k : touches x y g) :
    walk x (.inl f) (.inl g) := by
  have a : walk x (.inl f) (.inr y) := ReflTransGen.single ⟨h.1,e,h.2⟩
  exact ReflTransGen.tail a ⟨k.1,e,k.2⟩

theorem cap_prev (i : Index) : walk tip (.inl (cap (before i))) (.inl (cap i)) :=
  join (.inl (.peak i)) ⟨rfl,.inr (next_before i)⟩ ⟨rfl,.inl rfl⟩

theorem tip_reach (f : Panel) (h : has f tip) : walk tip (.inl (cap 0)) (.inl f) := by
  have reach (i : Index) : walk tip (.inl (cap 0)) (.inl (cap i)) := by
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases e : i = 0
      · subst i
        exact ReflTransGen.refl
      have dec := (by decide : ∀ i : Index, i ≠ 0 → (before i).val < i.val) i e
      exact ReflTransGen.trans (ih _ (dec.trans_eq he) _ rfl) (cap_prev i)
  have eq : f = cap f.2 := Prod.ext h rfl
  rw [eq]
  exact reach _

def first (k : Fin 3) : Index := if k = 0 then 27 else if k = 2 then 8 else 17

def level (k : Fin 3) (i : Index) : ℕ := if k = 0 ∧ i = 27 then 0 else i.val + 1

theorem rim_step : ∀ k i, sees i k → i ≠ first k →
    orig i = k ∧ sees (before i) k ∧ level k (before i) < level k i := by decide

theorem rim_reach (k : Fin 3) (f : Panel) (h : has f (base k)) :
    walk (base k) (.inl (side (first k))) (.inl f) := by
  have reach (i : Index) (hi : sees i k) :
      walk (base k) (.inl (side (first k))) (.inl (side i)) := by
    generalize he : level k i = n
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases e : i = first k
      · subst i
        exact ReflTransGen.refl
      obtain ⟨u,v,dec⟩ := rim_step k i hi e
      apply ReflTransGen.trans (ih _ (dec.trans_eq he) _ v rfl)
      have adj : edge (base k) (band i) := by rw [← u]; exact .inl (.spoke i)
      exact join adj ⟨⟨rfl,v⟩,.inr (next_before i)⟩ ⟨⟨rfl,hi⟩,.inl rfl⟩
  have eq : f = side f.2 := Prod.ext h.1 rfl
  exact eq.symm ▸ reach f.2 h.2

theorem node_reach (i : Index) (f : Panel) (h : has f (band i)) :
    walk (band i) (.inl (side i)) (.inl f) := by
  have c : walk (band i) (.inl (side i)) (.inl (cap i)) :=
    join (.inl (.ledge i)) ⟨.inl rfl,.inr rfl⟩ ⟨.inl rfl,.inr rfl⟩
  rcases (band_iff f i).mp h with e|e
  · have eq : f = (f.1,i) := Prod.ext rfl e
    rw [eq]
    cases f.1
    · exact ReflTransGen.refl
    · exact c
  · have eq : f = (f.1,before i) := Prod.ext rfl e
    rw [eq]
    cases f.1
    · exact join (.inr (.spoke i)) ⟨.inl rfl,⟨rfl,.inl rfl⟩⟩
        ⟨.inr (next_before i),⟨rfl,.inr (congrArg orig (next_before i))⟩⟩
    · exact ReflTransGen.trans c (join (.inr (.peak i))
        ⟨.inl rfl,rfl⟩ ⟨.inr (next_before i),rfl⟩)

theorem panels_linked (x : Pt) {f g : Panel} (h : has f x) (k : has g x) :
    walk x (.inl f) (.inl g) := by
  rcases x with x|(_|i)
  · exact ReflTransGen.trans (backward (rim_reach x f h)) (rim_reach x g k)
  · exact ReflTransGen.trans (backward (tip_reach f h)) (tip_reach g k)
  · exact ReflTransGen.trans (backward (node_reach i f h)) (node_reach i g k)

theorem from_panel {x : Pt} {a : Node} (h : linkNodes has edge x a) :
    ∃ f, has f x ∧ walk x (.inl f) a := by
  cases a with
  | inl f => exact ⟨f,h,ReflTransGen.refl⟩
  | inr y =>
    have tent : ∃ f, touches x y f := by
      rcases any_edge (x := x) (y := y) h with ⟨f,p,_⟩|⟨f,_,_,p⟩
      · exact ⟨f,p⟩
      · exact ⟨f,(p f).mpr (.inl rfl)⟩
    obtain ⟨f,a,b⟩ := tent
    exact ⟨f,a,ReflTransGen.single ⟨a,h,b⟩⟩

theorem links (x : Pt) (u v : Node)
    (a : linkNodes has edge x u) (b : linkNodes has edge x v) :
    ReflTransGen (linkEdges has edge x) u v := by
  obtain ⟨f,h,p⟩ := from_panel a
  obtain ⟨g,k,q⟩ := from_panel b
  exact ReflTransGen.trans (backward p) (ReflTransGen.trans (panels_linked x h k) q)

end VertexDecision.DiskMap
