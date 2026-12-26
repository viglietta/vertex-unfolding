import Bloom.Tree
namespace Bloom
variable {n : Nat} {T V : Type}

structure Action (n : Nat) (T V : Type) where
  clock : Clock T
  act : Fin n → T → V → V
  initial : ∀ i x, act i clock.start x = x
  cancel : ∀ i t x y, act i t x = act i t y → x = y
  rigid : ∀ i x a b, a ≠ b → act i a x = act i b x → ∀ t, act i t x = x

namespace Action
variable (d : Action n T V)
def place (s : Fin n → T) (p : List (Fin n)) (x : V) : V :=
  p.foldr (fun i y => d.act i (s i) y) x

theorem append (s : Fin n → T) (p q : List (Fin n)) (x : V) :
    d.place s (p ++ q) x = d.place s p (d.place s q x) := by simp [place]

theorem inject (s : Fin n → T) (p : List (Fin n)) (x y : V) :
    d.place s p x = d.place s p y ↔ x = y := by
  refine ⟨?_,congrArg _⟩
  induction p with
  | nil => exact id
  | cons i p ih => exact fun e => ih (d.cancel i (s i) _ _ e)

theorem folded_place (p : List (Fin n)) (x : V) :
    d.place (d.clock.rest (folded n)) p x = x := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change d.act i d.clock.start (d.place _ p x) = x
    rw [ih,d.initial]

variable (s : Pose n) (i : Fin n)
abbrev during (p : List (Fin n)) (x : V) (t : T) :=
  d.place (d.clock.sweep s i t) p x

theorem still {p : List (Fin n)} (away : i ∉ p) (x : V) (t : T) :
    d.during s i p x t = d.place (d.clock.rest s) p x := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    simp only [List.mem_cons,not_or] at away
    change d.act j (d.clock.sweep s i t j) (d.during s i p x t) =
      d.act j (d.clock.rest s j) (d.place _ _ x)
    rw [ih away.2]
    simp [Clock.sweep,Ne.symm away.1]

theorem active (p q : List (Fin n)) (before : i ∉ p) (after : i ∉ q) (x : V) (t : T) :
    d.during s i (p ++ i::q) x t =
      d.place (d.clock.rest s) p
        (d.act i (d.clock.sweep s i t i) (d.place (d.clock.rest s) q x)) := by
  unfold during
  rw [append]
  change d.during s i p (d.place (d.clock.sweep s i t) (i::q) x) t = _
  rw [still d s i before]
  change d.place _ p (d.act i _ (d.during s i q x t)) = _
  rw [still d s i after]

theorem on_path (tr : Tree n) {f : Fin (n+1)} (occ : i ∈ tr.path f) (x : V) :
    ∃ y, ∀ t, d.during s i (tr.path f) x t =
      d.place (d.clock.rest s) (tr.path (tr.parent i)) (d.act i (d.clock.sweep s i t i) y) := by
  obtain ⟨q,next,eq⟩ := tr.split occ
  rw [eq]
  exact ⟨_,fun t => d.active s i _ _ (tr.prior _) next x t⟩

theorem one_sided (tr : Tree n) {f : Fin (n+1)} (x : V) {a b : T} (ne : a ≠ b)
    (e : d.during s i (tr.path f) x a = d.during s i (tr.path f) x b) (t : T) :
    d.during s i (tr.path f) x t = d.during s i (tr.path f) x a := by
  by_cases occ : i ∈ tr.path f
  · obtain ⟨y,l⟩ := d.on_path s i tr occ x
    rw [l,l,inject] at e ⊢
    have sep : d.clock.sweep s i a i ≠ d.clock.sweep s i b i := by
      cases h : s i
      · simpa [Clock.sweep,h] using ne
      simp only [Clock.sweep,ite_true,h]
      intro eq
      exact ne (by simpa only [d.clock.inv] using congrArg d.clock.rev eq)
    have u := d.rigid i y _ _ sep e
    rw [u,u]
  · rw [still d s i occ,still d s i occ]

theorem two_times (tr : Tree n) {f g : Fin (n+1)} {x y : V} {a b : T} (ne : a ≠ b)
    (u : d.during s i (tr.path f) x a = d.during s i (tr.path g) y a)
    (v : d.during s i (tr.path f) x b = d.during s i (tr.path g) y b) (t : T) :
    d.during s i (tr.path f) x t = d.during s i (tr.path g) y t := by
  by_cases l : i ∈ tr.path f
  · by_cases r : i ∈ tr.path g
    · obtain ⟨x',lx⟩ := d.on_path s i tr l x
      obtain ⟨y',ly⟩ := d.on_path s i tr r y
      rw [lx,ly,inject] at u
      rw [lx,ly,d.cancel i _ x' y' u]
    · rw [still d s i r] at u v ⊢
      exact (d.one_sided s i tr x ne (u.trans v.symm) t).trans u
  · rw [still d s i l] at u v ⊢
    exact u.trans (d.one_sided s i tr y ne (u.symm.trans v) t).symm

variable {M : Type}
def motion (tree : Tree n) (face : M → Fin (n+1)) (point : M → V) (interior : M → M → Prop) :
    Motion n T M V where
  clock := d.clock
  place σ p := d.place σ (tree.path (face p)) (point p)
  interiorPair := interior

theorem one_time (tr : Tree n) (face : M → Fin (n+1)) (x : M → V) (int : M → M → Prop)
    (earliest : ∀ t, d.clock.le t d.clock.start → t = d.clock.start) :
    let m := d.motion tr face x int
    ¬ m.Strict s i ↔ ∃ t p q, ¬ m.Touch (d.clock.rest s) p q ∧ m.Touch (d.clock.sweep s i t) p q := by
  intro m
  rw [m.illegal_strict]
  constructor
  · rintro ⟨a,b,h,p,q,no,hit⟩
    refine ⟨b,p,q,fun ini => no ?_,hit⟩
    have ne : b ≠ d.clock.start := by
      rintro rfl
      have k := earliest a h
      subst a
      exact no hit
    have init : m.Touch (d.clock.sweep s i d.clock.start) p q := by rw [Clock.initial]; exact ini
    exact d.two_times s i tr (f:=face p) (g:=face q) (x:=x p) (y:=x q) ne hit init a
  · rintro ⟨b,p,q,h,k⟩
    exact ⟨d.clock.start,b,d.clock.first b,p,q,by change ¬ m.Touch (d.clock.sweep s i d.clock.start) p q; rw [Clock.initial]; exact h,k⟩

end Action
end Bloom
