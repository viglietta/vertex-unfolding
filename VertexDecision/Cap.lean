import Flare.Counting
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Find

noncomputable section
namespace VertexDecision.Cap
open Relation
open scoped Classical

structure Links (V E : Type) where
  left : E → V
  right : E → V

namespace Links

variable {V E B : Type} (G : Links V E)

def Adj (x y : V) : Prop :=
  ∃ e, (G.left e = x ∧ G.right e = y) ∨ (G.left e = y ∧ G.right e = x)

def Connected := ∀ x y, ReflTransGen G.Adj x y

def erase (e : E) : Links V {i : E // i ≠ e} :=
  ⟨fun i => G.left i.val, fun i => G.right i.val⟩

def Tree := G.Connected ∧
  ∀ e, ¬ ReflTransGen (G.erase e).Adj (G.left e) (G.right e)

theorem edge (e : E) : G.Adj (G.left e) (G.right e) :=
  ⟨e, .inl ⟨rfl,rfl⟩⟩

theorem reverse {x y} (h : ReflTransGen G.Adj x y) : ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ ha ih =>
    rcases ha with ⟨e,h|h⟩
    · exact (ReflTransGen.single ⟨e,.inr h⟩).trans ih
    · exact (ReflTransGen.single ⟨e,.inl h⟩).trans ih

theorem bound [Fintype V] [Fintype E] (h : G.Connected) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  let inc := fun (e : E) (v : V) => G.left e = v ∨ G.right e = v
  have few : ∀ e a b d, inc e a → inc e b → inc e d → a = b ∨ a = d ∨ b = d := by
    unfold inc
    rintro e a b d (h|h) (g|g) (k|k) <;> grind
  have lower := Flare.disk_count inc few (fun _ => ()) (by
    intro a b _
    apply ReflTransGen.mono _ a b (h a b)
    rintro x y ⟨e,⟨p,q⟩|⟨p,q⟩⟩
    · exact ⟨e,.inl p,.inr q⟩
    · exact ⟨e,.inr q,.inl p⟩)
  simpa using lower

theorem tree [Fintype V] [Fintype E] (h : G.Connected)
    (exactCount : Fintype.card E + 1 = Fintype.card V) : G.Tree := by
  refine ⟨h,?_⟩
  intro e alt
  let F := G.erase e
  have step (x y : V) (s : G.Adj x y) : ReflTransGen F.Adj x y := by
    obtain ⟨i,hi⟩ := s
    by_cases eq : i = e
    · subst i
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact alt
      · exact F.reverse alt
    · exact .single ⟨⟨i,eq⟩,hi⟩
  have conn : F.Connected := by
    intro x y
    induction h x y with
    | refl => exact .refl
    | tail _ ha ih => exact ih.trans (step _ _ ha)
  have few := F.bound conn
  have less : Fintype.card {i : E // i ≠ e} < Fintype.card E :=
    Fintype.card_subtype_lt (x := e) (fun k => k rfl)
  omega

def attach (f : B → V) : Links (V ⊕ B) (E ⊕ B) :=
  ⟨Sum.elim (fun e => .inl (G.left e)) (fun b => .inl (f b)),
   Sum.elim (fun e => .inl (G.right e)) (fun b => .inr b)⟩

theorem attach_connected (f : B → V) (h : G.Connected) : (G.attach f).Connected := by
  let H := G.attach f
  have core (u v : V) : ReflTransGen H.Adj (.inl u) (.inl v) := by
    induction h u v with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ih.tail (H.edge (.inl i))
      · exact ih.tail ⟨.inl i,.inr ⟨rfl,rfl⟩⟩
  have reach (x : V ⊕ B) : ∃ u : V, ReflTransGen H.Adj (.inl u) x := by
    cases x with
    | inl u => exact ⟨u,.refl⟩
    | inr b => exact ⟨f b,.single (H.edge (.inr b))⟩
  intro a b
  obtain ⟨u,hu⟩ := reach a
  obtain ⟨v,hv⟩ := reach b
  exact (H.reverse hu).trans ((core u v).trans hv)

theorem branches (h : G.Tree) (e : E) (x : V) :
    let F := G.erase e
    ReflTransGen F.Adj (G.left e) x ↔ ¬ ReflTransGen F.Adj (G.right e) x := by
  let F := G.erase e
  have cover : ReflTransGen F.Adj (G.left e) x ∨ ReflTransGen F.Adj (G.right e) x := by
    induction h.1 (G.left e) x with
    | refl => exact .inl .refl
    | @tail a b _ step ih =>
      obtain ⟨f,hf⟩ := step
      by_cases eq : f = e
      · subst f
        rcases hf with ⟨_,rfl⟩|⟨rfl,_⟩
        · exact .inr .refl
        · exact .inl .refl
      · have remain : F.Adj a b := ⟨⟨f,eq⟩,hf⟩
        rcases ih with left | right
        · exact .inl (left.tail remain)
        · exact .inr (right.tail remain)
  exact ⟨fun left right => h.2 e (left.trans (F.reverse right)), cover.resolve_right⟩

theorem components (h : G.Tree) (e : E) (x y : V) :
    let F := G.erase e
    ReflTransGen F.Adj x y ↔
      (ReflTransGen F.Adj (G.left e) x ↔ ReflTransGen F.Adj (G.left e) y) := by
  let F := G.erase e
  refine ⟨fun p => ⟨fun l => l.trans p,fun l => l.trans (F.reverse p)⟩,?_⟩
  intro same
  by_cases left : ReflTransGen F.Adj (G.left e) x
  · exact (F.reverse left).trans (same.mp left)
  · have right (z : V) (no : ¬ ReflTransGen F.Adj (G.left e) z) :
        ReflTransGen F.Adj (G.right e) z := by
      by_contra bad
      exact no ((G.branches h e z).mpr bad)
    exact (F.reverse (right x left)).trans (right y (fun l => left (same.mpr l)))

end Links

variable {T P C : Type}

abbrev Nonroot (r : T) := {x : T // x ≠ r}

theorem card_nonroot [Fintype T] (r : T) :
    Fintype.card (Nonroot r) + 1 = Fintype.card T := by
  have pos := Fintype.card_pos_iff.mpr (show Nonempty T from ⟨r⟩)
  have n : Fintype.card (Nonroot r) = Fintype.card T - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : T => x = r)
  omega

inductive Steps (R : T → T → Prop) (r : T) : T → ℕ → Prop
  | start : Steps R r r 0
  | step {x y n} : Steps R r x n → R x y → Steps R r y (n+1)

theorem spanning_rooted [Fintype T] (R : T → T → Prop) (r : T)
    (h : ∀ x, ReflTransGen R r x) :
    ∃ G : Links T (Nonroot r), G.Tree ∧
      ∀ e, G.right e = e.val ∧ R (G.left e) (G.right e) := by
  have paths : ∀ x, ∃ n, Steps R r x n := by
    intro x
    induction h x with
    | refl => exact ⟨0,.start⟩
    | tail _ he ih =>
      obtain ⟨n,p⟩ := ih
      exact ⟨_,p.step he⟩
  let d := fun x => Nat.find (paths x)
  have chooseParent : ∀ x : Nonroot r, ∃ p, R p x.val ∧ d p < d x.val := by
    rintro ⟨x,hx⟩
    have best : Steps R r x (d x) := Nat.find_spec (paths x)
    generalize eq : d x = n at best
    cases best with
    | start => exact (hx rfl).elim
    | @step y _ k prev last =>
      have le : d y ≤ k := Nat.find_min' (paths y) prev
      exact ⟨y,last,Nat.lt_succ_of_le le⟩
  let p := fun x => Classical.choose (chooseParent x)
  let G : Links T (Nonroot r) := ⟨p,Subtype.val⟩
  have path (x : T) : ReflTransGen G.Adj r x := by
    generalize eq : d x = n
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases same : x = r
      · subst x
        exact .refl
      · let z : Nonroot r := ⟨x,same⟩
        have lt : d (p z) < d x := (Classical.choose_spec (chooseParent z)).2
        exact (ih (d (p z)) (lt.trans_eq eq) (p z) rfl).tail (G.edge z)
  refine ⟨G,G.tree (fun x y => (G.reverse (path x)).trans (path y)) (card_nonroot r),?_⟩
  exact fun e => ⟨rfl,(Classical.choose_spec (chooseParent e)).1⟩

theorem spanning [Fintype T] (R : T → T → Prop) (r : T)
    (h : ∀ x, ReflTransGen R r x) :
    ∃ G : Links T (Nonroot r), G.Tree ∧ ∀ e, R (G.left e) (G.right e) := by
  obtain ⟨G,t,sub⟩ := spanning_rooted R r h
  exact ⟨G,t,fun e => (sub e).2⟩

abbrev Old (T P : Type) := (T ⊕ P) ⊕ P
abbrev Near (C : Type) := C ⊕ C ⊕ C
abbrev Far (C : Type) := C ⊕ C
abbrev Disk (T P C : Type) := (Old T P ⊕ Near C) ⊕ Far C
abbrev Edge (r : T) (P C : Type) := Disk (Nonroot r) P C

def interior (t : T) : Old T P := .inl (.inl t)
def first (p : P) : Old T P := .inl (.inr p)
def second (p : P) : Old T P := .inr p

def along (a : Old T P) : Disk T P C := .inl (.inl a)
def xMark (c : C) : Disk T P C := .inl (.inr (.inl c))
def uMark (c : C) : Disk T P C := .inl (.inr (.inr (.inl c)))
def zMark (c : C) : Disk T P C := .inl (.inr (.inr (.inr c)))
def vMark (c : C) : Disk T P C := .inr (.inl c)
def yMark (c : C) : Disk T P C := .inr (.inr c)

variable {r : T} (F : Links T (Nonroot r)) (pick : P → T) (A B : C → Old T P)

def baseNet : Links (Old T P) (Old (Nonroot r) P) :=
  (F.attach pick).attach Sum.inr

def nearParent : Near C → Old T P := Sum.elim A (Sum.elim A B)

def farParent : Far C → Old T P ⊕ Near C :=
  Sum.elim (fun c => .inr (.inr (.inl c))) (fun c => .inr (.inr (.inr c)))

def net : Links (Disk T P C) (Edge r P C) :=
  ((baseNet F pick).attach (nearParent A B)).attach farParent

theorem connections :
    let G := net F pick A B
    (∀ i, G.Adj (along (interior (F.left i))) (along (interior (F.right i)))) ∧
    (∀ p, G.Adj (along (interior (pick p))) (along (first p)) ∧
      G.Adj (along (first p)) (along (second p))) ∧
    ∀ c, G.Adj (along (A c)) (xMark c) ∧ G.Adj (along (B c)) (zMark c) ∧
      G.Adj (along (A c)) (uMark c) ∧ G.Adj (vMark c) (uMark c) ∧
      G.Adj (yMark c) (zMark c) := by
  let G := net F pick A B
  exact ⟨fun i => G.edge (along (interior i)),
    fun p => ⟨G.edge (along (first p)),G.edge (along (second p))⟩,
    fun c => ⟨G.edge (xMark c),G.edge (zMark c),G.edge (uMark c),
      ⟨vMark c,.inr ⟨rfl,rfl⟩⟩,⟨yMark c,.inr ⟨rfl,rfl⟩⟩⟩⟩

theorem connected (h : F.Connected) : (net F pick A B).Connected := by
  apply Links.attach_connected
  apply Links.attach_connected
  apply Links.attach_connected
  exact F.attach_connected _ h

variable [Fintype T] [Fintype P] [Fintype C]

theorem card_disk :
    Fintype.card (Disk T P C) = Fintype.card T + 2 * Fintype.card P + 5 * Fintype.card C := by
  simp only [Disk, Old, Near, Far, Fintype.card_sum]
  omega

theorem card_edge :
    Fintype.card (Edge r P C) + 1 = Fintype.card (Disk T P C) := by
  rw [card_disk,card_disk]
  have := card_nonroot r
  omega

theorem exact_tree (h : F.Connected) : (net F pick A B).Tree :=
  (net F pick A B).tree (connected F pick A B h) card_edge

theorem disk_tree (R : T → T → Prop) (h : ∀ x, ReflTransGen R r x) :
    ∃ G : Links T (Nonroot r), G.Tree ∧
      (∀ e, R (G.left e) (G.right e)) ∧ (net G pick A B).Tree := by
  obtain ⟨G,t,sub⟩ := spanning R r h
  exact ⟨G,t,sub,exact_tree G pick A B t.1⟩

abbrev Join (r : T) (P : Type) := Nonroot r ⊕ P
abbrev Filler (r : T) (P C : Type) := (Option P ⊕ Join r P) ⊕ (Near C ⊕ Far C)

theorem card_join :
    Fintype.card (Join r P) + 1 = Fintype.card T + Fintype.card P := by
  rw [Fintype.card_sum]
  have := card_nonroot r
  omega

theorem cap_balance : Fintype.card (Filler r P C) = Fintype.card (Disk T P C) := by
  rw [card_disk]
  simp only [Filler, Near, Far, Fintype.card_sum, Fintype.card_option]
  have := card_nonroot r
  omega

theorem ordinary_count (cells : Fintype.card C + Fintype.card (Join r P) =
    6 * Fintype.card T + 3 * (2 * Fintype.card P)) :
    Fintype.card C = 5 * Fintype.card T + 5 * Fintype.card P + 1 := by
  have := card_join (r := r) (P := P)
  omega

theorem cap_counts {n : ℕ} (walls : Fintype.card P + 1 = n)
    (low : Fintype.card T + 2 = n)
    (cells : Fintype.card C + Fintype.card (Join r P) =
      6 * Fintype.card T + 3 * (2 * Fintype.card P)) :
    Fintype.card C + Fintype.card (Join r P) + 18 = 12 * n ∧
    Fintype.card (Join r P) + 4 = 2 * n ∧
    Fintype.card C + 14 = 10 * n ∧
    Fintype.card (Disk T P C) + 74 = 53 * n ∧
    Fintype.card (Filler r P C) = Fintype.card (Disk T P C) := by
  have := card_join (r := r) (P := P)
  have := ordinary_count cells
  have := card_disk (T := T) (P := P) (C := C)
  exact ⟨by omega, by omega, by omega, by omega, cap_balance⟩

theorem split_special (h : F.Connected) (s : P) (d : Disk T P C) :
    let H := (net F pick A B).erase (along (second s))
    ReflTransGen H.Adj (along (first s)) d ↔ ¬ ReflTransGen H.Adj (along (second s)) d :=
  (net F pick A B).branches (exact_tree F pick A B h) (along (second s)) d

abbrev Raw (T P : Type) :=
  (Fin 3 × T) ⊕ (Fin 3 × T) ⊕ (Fin 3 × Bool × P)

variable (side : Nonroot r → Fin 3)

def chosen : Join r P → Raw T P
  | .inl i => .inr (.inl (side i, i.val))
  | .inr p => .inr (.inr (0, false, p))

omit [Fintype T] [Fintype P] in
theorem chosen_injective : Function.Injective (chosen (P := P) side) := by
  rintro (i|p) (j|q) eq <;> simp [chosen] at eq ⊢
  · exact Subtype.ext eq.2
  · exact eq

abbrev Ordinary (P : Type) (side : Nonroot r → Fin 3) :=
  {x : Raw T P // x ∉ Set.range (chosen side)}

theorem partition :
    Fintype.card (Ordinary P side) + Fintype.card (Join r P) =
      6 * Fintype.card T + 3 * (2 * Fintype.card P) := by
  let f : Join r P → Raw T P := chosen side
  have inj : Function.Injective f := chosen_injective side
  have equal : Fintype.card (Join r P) = Fintype.card (Set.range f) :=
    Fintype.card_congr (Equiv.ofInjective f inj)
  have low := Fintype.card_le_of_injective f inj
  have diff : Fintype.card (Ordinary P side) =
      Fintype.card (Raw T P) - Fintype.card (Set.range f) :=
    Fintype.card_subtype_compl (fun x => x ∈ Set.range f)
  have raw : Fintype.card (Raw T P) = 6 * Fintype.card T + 3 * (2 * Fintype.card P) := by
    simp only [Raw, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  omega

theorem reduced_cap {n : ℕ} (walls : Fintype.card P + 1 = n)
    (low : Fintype.card T + 2 = n) :
    Fintype.card (Ordinary P side) + Fintype.card (Join r P) + 18 = 12 * n ∧
    Fintype.card (Join r P) + 4 = 2 * n ∧
    Fintype.card (Ordinary P side) + 14 = 10 * n ∧
    Fintype.card (Disk T P (Ordinary P side)) + 74 = 53 * n ∧
    Fintype.card (Filler r P (Ordinary P side)) = Fintype.card (Disk T P (Ordinary P side)) :=
  cap_counts walls low (partition side)

theorem closure (across : T → T → Fin 3 → Prop)
    (reachable : ∀ x, ReflTransGen (fun a b => ∃ k, across a b k) r x)
    (wall : P) :
    ∃ (G : Links T (Nonroot r)) (sel : Nonroot r → Fin 3),
      G.Tree ∧ (∀ e, G.right e = e.val ∧ across (G.left e) e.val (sel e)) ∧
      Function.Injective (chosen (P := P) sel) ∧
      Fintype.card (Ordinary P sel) = 5 * Fintype.card T + 5 * Fintype.card P + 1 ∧
      Fintype.card (Filler r P (Ordinary P sel)) = Fintype.card (Disk T P (Ordinary P sel)) ∧
      ∀ a b : Ordinary P sel → Old T P,
        (net G pick a b).Tree ∧ ∀ d,
          let H := (net G pick a b).erase (along (second wall))
          ReflTransGen H.Adj (along (first wall)) d ↔
            ¬ ReflTransGen H.Adj (along (second wall)) d := by
  obtain ⟨G,t,sub⟩ := spanning_rooted _ _ reachable
  let sel := fun i => Classical.choose (sub i).2
  refine ⟨G,sel,t,?_,chosen_injective sel,ordinary_count (partition sel),cap_balance,?_⟩
  · intro i
    refine ⟨(sub i).1,?_⟩
    have crossing : across (G.left i) (G.right i) (sel i) :=
      Classical.choose_spec (sub i).2
    rw [(sub i).1] at crossing
    exact crossing
  · intro a b
    exact ⟨exact_tree G pick a b t.1,split_special G pick a b t.1 wall⟩

end VertexDecision.Cap
