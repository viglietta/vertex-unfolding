import VertexDecision.Shield
import Mathlib.Data.Fintype.Option

noncomputable section
namespace VertexDecision.Shell
open Flare Cap Relation
open scoped Classical

abbrev Core (U E : Type) := U ⊕ Option E
abbrev All (U E D S : Type) := Face (Core U E) D S
variable {U E D S K : Type}

def filler (e : E) : Core U E := .inr (some e)
def firstWall : Core U E := .inr none
def plate (u : U) : All U E D S := .inl (.inl u)

theorem filler_inj : Function.Injective (filler (U := U) (E := E)) :=
  fun _ _ h => Option.some.inj (Sum.inr.inj h)

variable [Fintype U] [Fintype E] [Fintype D]
variable {face : All U E D S → V3 → Prop} {G : Links D E} {s : E} {root : U}

def shared (face : All U E D S → V3 → Prop) (x : Core U E) (d : D) :=
  ∃ t p, face (.inl x) p ∧ face (.inr (d,t)) p

structure Rims (face : All U E D S → V3 → Prop) (G : Links D E) (s : E) (root : U) : Prop where
  tree : G.Tree
  balance : Fintype.card E + 1 = Fintype.card D
  clear : ∀ u d, ¬ shared face (.inl u) d
  left : ∀ d, shared face firstWall d → d = G.left s
  right : ∀ d, shared face (filler s) d → d = G.right s
  anchor : ∀ c, c = firstWall ∨ c = filler s → ∀ u p, face (.inl c) p → face (plate u) p → u = root

def ordinary (U : Type) (s : E) : Finset (Core U E) :=
  (Finset.univ.erase s).image filler

omit [Fintype U] in
theorem mem {x : Core U E} : x ∈ ordinary U s ↔ ∃ e, e ≠ s ∧ filler e = x := by
  simp [ordinary]

theorem size (s : E) (U : Type) : (ordinary U s).card + 1 = Fintype.card E := by
  unfold ordinary
  rw [Finset.card_image_of_injective _ filler_inj]
  exact Finset.card_erase_add_one (Finset.mem_univ s)

omit [Fintype U] in
theorem plate_out (u : U) : Sum.inl u ∉ ordinary U s := by simp [mem,filler]

omit [Fintype U] in
theorem locate {x : Core U E} (out : x ∉ ordinary U s) (a : x ≠ firstWall) (b : x ≠ filler s) :
    ∃ u, x = .inl u := by
  rcases x with u|(_|e)
  · exact ⟨u,rfl⟩
  · exact (a rfl).elim
  · exact (out (mem.mpr ⟨e,fun h => b (by rw [h]; rfl),rfl⟩)).elim

def parts (R : Rims face G s root) : Parts face where
  ordinary := ordinary U s
  left := firstWall
  right := filler s
  root := .inl root
  left_out := by simp [mem,filler,firstWall]
  right_out := by simp [mem,filler]
  distinct := by simp [firstWall,filler]
  count := by rw [← R.balance,← size s U]
  root_out := ⟨plate_out _,by simp [firstWall],by simp [filler]⟩
  eligible := by
    rintro (u|(_|e)) d t p a b
    · exact (R.clear u d ⟨t,p,a,b⟩).elim
    · exact .inr (.inl rfl)
    · by_cases h : e = s
      · exact .inr (.inr (by rw [h]; rfl))
      exact .inl (mem.mpr ⟨e,h,rfl⟩)
  single := by
    rintro c (rfl|rfl) d e u v p q a b k l
    · exact (R.left d ⟨u,p,a,b⟩).trans (R.left e ⟨v,q,k,l⟩).symm
    · exact (R.right d ⟨u,p,a,b⟩).trans (R.right e ⟨v,q,k,l⟩).symm
  uniqueRoot := by
    intro c b h o i j p a k
    obtain ⟨u,rfl⟩ := locate o i j
    exact congrArg Sum.inl (R.anchor _ h u _ a k)

omit [Fintype U] in
theorem classification (R : Rims face G s root) {x : Core U E} :
    (parts R).plate x ↔ ∃ u, x = .inl u := by
  constructor
  · exact fun p => locate p.1 p.2.1 p.2.2
  · rintro ⟨u,rfl⟩
    exact ⟨plate_out _,by simp [parts,firstWall],by simp [parts,filler]⟩

structure Contacts (face : All U E D S → V3 → Prop) (J : Links U K) (v : K → V3) : Prop where
  tree : J.Tree
  left : ∀ k, face (plate (J.left k)) (v k)
  right : ∀ k, face (plate (J.right k)) (v k)
  only : ∀ x y, x ≠ y → ∀ p, face (plate x) p → face (plate y) p →
    ∃ k, v k = p ∧ ((J.left k = x ∧ J.right k = y) ∨ (J.left k = y ∧ J.right k = x))

variable {J : Links U K} {v : K → V3}

def cut (dev : Development face) : Development (face ∘ plate) where
  place u := dev.place (plate u)
  rigid u := dev.rigid (plate u)
  apart _ _ ne := dev.apart _ _ (fun h => ne (Sum.inl.inj (Sum.inl.inj h)))
  retained u w := dev.layout.joint (plate u) (plate w)
  contact _ _ h := h

theorem cut_connected (R : Rims face G s root) (M : Shield (parts R)) (tip : S)
    (dev : Development face) (conn : dev.connected) : (cut dev).connected := by
  intro u w
  have h := (parts R).forced_of_width dev conn M.bounds tip M.widths (.inl u) (.inl w)
    ((classification R).mpr ⟨u,rfl⟩) ((classification R).mpr ⟨w,rfl⟩)
  have aux {x : Core U E} (p : ReflTransGen ((parts R).plateStep dev.layout) (.inl u) x) :
      ∀ y, x = .inl y → ReflTransGen (cut dev).retained u y := by
    induction p with
    | refl =>
      intro y eq
      obtain rfl := Sum.inl.inj eq
      exact .refl
    | tail _ e ih =>
      rintro y rfl
      obtain ⟨a,rfl⟩ := (classification R).mp e.1
      exact (ih a rfl).tail e.2.2
  exact aux h w rfl

def keeps (d : Development (face ∘ plate)) (J : Links U K) (v : K → V3) :=
  ∀ k, d.place (J.left k) (v k) = d.place (J.right k) (v k)

theorem take_out (R : Rims face G s root) (M : Shield (parts R)) (tip : S)
    (j : Contacts face J v) (dev : Development face) (conn : dev.connected) :
    (cut dev).connected ∧ keeps (face := face) (cut dev) J v := by
  have h := cut_connected R M tip dev conn
  refine ⟨h,?_⟩
  intro e
  by_contra miss
  have aux (x y : U) (p : ReflTransGen (cut dev).retained x y) :
      ReflTransGen (J.erase e).Adj x y := by
    induction p with
    | refl => exact .refl
    | @tail a b _ k ih =>
      by_cases eq : a = b
      · exact eq ▸ ih
      obtain ⟨z,ha,hb,co⟩ := (cut dev).contact a b k
      obtain ⟨i,rfl,ends⟩ := j.only a b eq z ha hb
      by_cases del : i = e
      · subst i
        rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (miss co).elim
        · exact (miss co.symm).elim
      · exact ih.tail ⟨⟨i,del⟩,ends⟩
  exact j.tree.2 e (aux _ _ (h _ _))

structure Mount (dev : Development face) (G : Links D E) (s : E) (root : U) (tip : S) : Prop where
  left : dev.layout.step (.inl root) firstWall
  right : dev.layout.step (.inl root) (filler s)
  first : reachesDisk dev firstWall (G.left s)
  last : reachesDisk dev (filler s) (G.right s)
  pair : ∀ e, e ≠ s → reachesDisk dev (filler e) (G.left e) ∧
    reachesDisk dev (filler e) (G.right e)
  disk : ∀ i t, joined dev (.inr (i,t)) (.inr (i,tip))

omit [Fintype U] in
theorem put_back (R : Rims face G s root) (j : Contacts face J v)
    {dev : Development face} {tip : S} (m : Mount dev G s root tip)
    (matchJ : keeps (face := face) (cut dev) J v) :
    (retainAll dev).connected := by
  apply assemble (parts R) dev (G := G) (special := s) (filler := filler) (tip := tip) _ R.tree.1
  refine ⟨?_,m.left,m.right,m.first,m.last,m.pair,fun _ w => mem.mp w,m.disk⟩
  intro x hx
  obtain ⟨u,rfl⟩ := (classification R).mp hx
  clear hx
  have one (k : K) : dev.layout.joint (plate (J.left k)) (plate (J.right k)) :=
    ⟨v k,j.left k,j.right k,matchJ k⟩
  change joined dev (plate root) (plate u)
  induction j.tree.1 root u with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ih.tail (one k)
    · exact ih.tail (dev.layout.reverse (one k))

theorem total_faces [Fintype S] (R : Rims face G s root) (panels : Fintype.card S = 56) :
    Fintype.card (All U E D S) = Fintype.card U + 57*Fintype.card D := by
  simp only [All,Face,Core,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,panels]
  have := R.balance
  omega

end VertexDecision.Shell
