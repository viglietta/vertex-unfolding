import VertexDecision.CornerPins

noncomputable section
namespace VertexDecision.Cap.Pins
open Relation
open scoped Classical

variable {U K R : Type} (A : Pins U K R)

structure Ancestry where
  root : U
  depth : U → ℕ
  prev : U → U
  entry : U → R
  port : U → R
  host : ∀ v, A.owner (entry v) = v
  source : ∀ v, A.owner (port v) = prev v
  joint : ∀ v, A.point (entry v) = A.point (port v)
  before : ∀ v, v ≠ root → depth (prev v) < depth v

theorem ancestry_at (o : R) : ∃ P : A.Ancestry, P.root = A.owner o := by
  let r := A.owner o
  have path (x : U) : ∃ n, Steps A.graph.Adj r x n := by
    induction A.tree.1 r x with
    | refl => exact ⟨0,.start⟩
    | tail _ h ih =>
      obtain ⟨n,p⟩ := ih
      exact ⟨_,p.step h⟩
  let d := fun x => Nat.find (path x)
  have choose (x : U) : ∃ a b, A.owner a = x ∧ A.point a = A.point b ∧
      (x ≠ r → d (A.owner b) < d x) := by
    by_cases hr : x = r
    · exact ⟨o,o,hr.symm,rfl,fun h => (h hr).elim⟩
    have best : Steps A.graph.Adj r x (d x) := Nat.find_spec (path x)
    generalize eq : d x = n at best ⊢
    cases best with
    | start => exact (hr rfl).elim
    | @step y _ k prev last =>
      have lt : d y < k+1 := Nat.lt_succ_of_le (Nat.find_min' (path y) prev)
      obtain ⟨e,⟨p,q⟩|⟨p,q⟩⟩ := last
      · exact ⟨_,_,(A.second e).trans q,(A.joint e).symm,
          fun _ => by rw [A.first,p]; exact lt⟩
      · exact ⟨_,_,(A.first e).trans p,A.joint e,fun _ => by rw [A.second,q]; exact lt⟩
  choose a b h t k using choose
  exact ⟨⟨r,d,A.owner ∘ b,a,b,h,fun _ => rfl,t,k⟩,rfl⟩

namespace Ancestry
variable {A} (P : A.Ancestry)

def Child (u v : U) := v ≠ P.root ∧ P.prev v = u
abbrev Below (u v : U) := ReflTransGen P.Child u v

theorem increases {u v : U} (h : P.Child u v) : P.depth u < P.depth v :=
  h.2 ▸ P.before v h.1

theorem grows {u v : U} (h : P.Below u v) : P.depth u ≤ P.depth v := by
  induction h with
  | refl => exact le_rfl
  | tail _ a g => exact le_trans g (P.increases a).le

theorem reach (v : U) : P.Below P.root v := by
  generalize e : P.depth v = k
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases h : v = P.root
    · rw [h]
    · exact (ih _ ((P.before v h).trans_eq e) _ rfl).tail ⟨h,rfl⟩

theorem first {u v : U} (h : P.Below u v) : u = v ∨ ∃ t, P.Child u t ∧ P.Below t v := by
  induction h with
  | refl => exact .inl rfl
  | tail _ a g =>
    rcases g with rfl|⟨t,e,p⟩
    · exact .inr ⟨_,a,.refl⟩
    · exact .inr ⟨t,e,p.tail a⟩

theorem port_inj {u v : U} (h : u ≠ P.root) (g : v ≠ P.root) (e : P.port u = P.port v) :
    u = v := by
  have ne (a : U) (b : a ≠ P.root) : P.entry a ≠ P.port a := by
    intro f
    have t := congrArg A.owner f
    rw [P.host,P.source] at t
    exact (Nat.ne_of_lt (P.before a b)) (congrArg P.depth t.symm)
  have same : P.entry u = P.entry v :=
    A.plates.one_other (ne u h).symm (by rw [e]; exact (ne v g).symm)
      (P.joint u).symm (by rw [e]; exact (P.joint v).symm)
  exact (P.host u).symm.trans ((congrArg A.owner same).trans (P.host v))

theorem branch {u v : U} (h : u ≠ v) :
    (∃ t, P.Child u t ∧ P.Below t v) ∨ (∃ t, P.Child v t ∧ P.Below t u) ∨
    ∃ p a b, P.Child p a ∧ P.Child p b ∧ a ≠ b ∧ P.Below a u ∧ P.Below b v := by
  suffices g : ∀ (k : ℕ) (p : U), P.depth u - P.depth p = k → P.Below p u → P.Below p v →
      (∃ t, P.Child u t ∧ P.Below t v) ∨ (∃ t, P.Child v t ∧ P.Below t u) ∨
      ∃ z a b, P.Child z a ∧ P.Child z b ∧ a ≠ b ∧ P.Below a u ∧ P.Below b v by
    exact g _ P.root rfl (P.reach u) (P.reach v)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p d x y
    rcases P.first x with rfl|⟨a,f,r⟩
    · exact .inl ((P.first y).resolve_left h)
    rcases P.first y with rfl|⟨b,g,t⟩
    · exact .inr (.inl ⟨a,f,r⟩)
    by_cases e : a = b
    · subst b
      have ab := P.increases f
      have ac := P.grows r
      exact ih (P.depth u-P.depth a) (by omega) a rfl r t
    · exact .inr (.inr ⟨p,a,b,f,g,e,r,t⟩)

theorem cover (k : K) : ∃ v, v ≠ P.root ∧
    ((P.entry v = A.pin (.inl k) ∧ P.port v = A.pin (.inr k)) ∨
     (P.entry v = A.pin (.inr k) ∧ P.port v = A.pin (.inl k))) := by
  by_contra bad
  have step {u v : U} (h : P.Child u v) : (A.graph.erase k).Adj u v := by
    have ne : P.entry v ≠ P.port v := by
      intro f
      have z : v = u := (P.host v).symm.trans
        ((congrArg A.owner f).trans ((P.source v).trans h.2))
      exact (P.increases h).ne (congrArg P.depth z.symm)
    obtain ⟨i,e⟩ := A.pair _ _ ne (P.joint v)
    have diff : i ≠ k := fun eq => bad ⟨v,h.1,eq ▸ e⟩
    refine ⟨⟨i,diff⟩,?_⟩
    have a := P.host v
    have b := (P.source v).trans h.2
    change (A.graph.left i = u ∧ A.graph.right i = v) ∨
      (A.graph.left i = v ∧ A.graph.right i = u)
    rcases e with ⟨s,t⟩|⟨s,t⟩
    · rw [s,A.first] at a
      rw [t,A.second] at b
      exact .inr ⟨a,b⟩
    · rw [s,A.second] at a
      rw [t,A.first] at b
      exact .inl ⟨b,a⟩
  have path (u : U) : ReflTransGen (A.graph.erase k).Adj P.root u :=
    ReflTransGen.mono (fun _ _ h => step h) _ _ (P.reach u)
  exact A.tree.2 k (((A.graph.erase k).reverse (path _)).trans (path _))

end Ancestry
end VertexDecision.Cap.Pins
