import VertexDecision.LowHull
import VertexDecision.PolygonBlocks

noncomputable section
namespace VertexDecision
open Flare Plane Cell

namespace Slice

theorem reverse (a b c : V2) : turn a c b = - turn a b c := by
  simp [turn,det]
  ring

theorem scale (p q a b c x : V2) :
    turn p q a * turn x b c + turn p q b * turn x c a + turn p q c * turn x a b =
      turn p q x * turn a b c := by
  simp [turn,det]
  ring

theorem start (p q : V2) : turn p q p = 0 := by simp [turn,det]

theorem finish (p q : V2) : turn p q q = 0 := by simp [turn,det,mul_comm]

theorem pair {V : Type} {Y : V → V2} {p a b c d : V}
    {f : V2 → ℝ} (g : Flat f) (o : f (Y p) = 0) (u : f (Y a) = 0) (h : 0 < f (Y b))
    (l : c = a ∨ f (Y c) < 0) (r : d = a ∨ f (Y d) < 0) :
    Meet Y {a,b,p} {c,d,p} := by
  intro x q k
  have right : 0 ≤ - f x ∧ (- f x = 0 → x ∈ convexHull ℝ (Y '' (({a,b,p} : Set V) ∩ {c,d,p}))) := by
    apply high _ (neg g) _ _ _ k
    rintro _ ⟨i,h',rfl⟩
    have h₀ := h'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h'
    rcases h' with rfl|rfl|rfl
    · rcases l with e|e
      · exact ⟨by rw [e,u]; simp, fun _ => ⟨_,⟨by simp [e],h₀⟩,rfl⟩⟩
      · exact ⟨neg_nonneg.mpr e.le,fun z => (e.ne (neg_eq_zero.mp z)).elim⟩
    · rcases r with e|e
      · exact ⟨by rw [e,u]; simp, fun _ => ⟨_,⟨by simp [e],h₀⟩,rfl⟩⟩
      · exact ⟨neg_nonneg.mpr e.le,fun z => (e.ne (neg_eq_zero.mp z)).elim⟩
    · exact ⟨by rw [o]; simp,fun _ => ⟨_,⟨by simp,h₀⟩,rfl⟩⟩
  have left : 0 ≤ f x := by
    apply (high _ g _ Set.univ _ q).1
    rintro _ ⟨i,t,rfl⟩
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl
    · rw [u]
    · exact h.le
    · rw [o]
  exact right.2 (le_antisymm (neg_nonpos.mpr left) right.1)

theorem signs {p a b c d : V2}
    (escape_c : ¬(0 ≤ turn p a c ∧ turn p b c ≤ 0))
    (escape_d : ¬(0 ≤ turn p a d ∧ turn p b d ≤ 0))
    (escape_a : ¬(turn p a c ≤ 0 ∧ 0 ≤ turn p a d))
    (escape_p : ¬(0 ≤ turn p a c ∧ turn p a d ≤ 0)) :
    (turn p a c < 0 ∧ turn p a d < 0) ∨ (0 < turn p b c ∧ 0 < turn p b d) := by
  by_cases h : turn p a c < 0
  · exact .inl ⟨h,lt_of_not_ge (fun k => escape_a ⟨h.le,k⟩)⟩
  have hc := le_of_not_gt h
  have hd := lt_of_not_ge (fun k => escape_p ⟨hc,k⟩)
  exact .inr ⟨lt_of_not_ge (fun k => escape_c ⟨hc,k⟩),lt_of_not_ge (fun k => escape_d ⟨hd.le,k⟩)⟩

end Slice

namespace Cap.Blocks

variable {Z F V W : Type} {A : Blocks Z F V W} {Y : V → V2}

def Located (A : Blocks Z F V W) (Y : V → V2) (z : Z) := Y (A.start z)
def Positive (A : Blocks Z F V W) (Y : V → V2) := ∀ z w, A.block z = A.block w →
  w ≠ z → w ≠ A.next z →
  Cell.turn (A.Located Y z) (A.Located Y (A.next z)) (A.Located Y w) > 0

def sheet (A : Blocks Z F V W) (u : F) : Set V := {x | ∃ z, A.block z = u ∧ A.start z = x}
def triangle (A : Blocks Z F V W) (c : A.Chip) : Set V :=
  {A.start c.val,A.start (A.next c.val),A.start (A.hub c.val)}

theorem inside_sheet (c : A.Chip) : A.triangle c ⊆ A.sheet (A.block c.val) := by
  intro x e
  simp only [triangle,Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with rfl|rfl|rfl
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,A.same _,rfl⟩
  · exact ⟨_,A.hub_block _,rfl⟩

namespace Positive

variable (h : A.Positive Y)
local notation "v" => A.Located Y
include h

theorem weak {a b : Z} (e : A.block a = A.block b) :
    0 ≤ Cell.turn (v a) (v (A.next a)) (v b) ∧
    (Cell.turn (v a) (v (A.next a)) (v b) = 0 → b=a ∨ b=A.next a) := by
  by_cases n : b = a
  · subst b
    exact ⟨(Slice.start _ _).ge,fun _ => .inl rfl⟩
  by_cases m : b = A.next a
  · subst b
    exact ⟨(Slice.finish _ _).ge,fun _ => .inr rfl⟩
  exact ⟨(h a b e n m).le,fun k => ((h a b e n m).ne' k).elim⟩

theorem distinct {a b : Z} (e : A.block a = A.block b) (eq : v a = v b) : a = b := by
  rcases (h.weak e).2 (by rw [← eq,Slice.start]) with g|g
  · exact g.symm
  subst b
  have t := h (A.next a) a (A.same a) (A.no_loop a).symm (A.long a).symm
  rw [← eq,Slice.start] at t
  exact (lt_irrefl _ t).elim

theorem injective (i : F) : Set.InjOn Y (A.sheet i) := by
  rintro _ ⟨a,e,rfl⟩ _ ⟨b,g,rfl⟩ t
  exact congrArg _ (h.distinct (e.trans g.symm) t)

theorem avoided {x a b c : Z} (e : A.block x = A.block a) (f : A.block x = A.block b)
    (g : A.block x = A.block c) (ne : x ≠ a)
    (u : 0 < Cell.turn (v x) (v b) (v c)) (w : 0 ≤ Cell.turn (v x) (v c) (v a))
    (t : 0 ≤ Cell.turn (v x) (v a) (v b)) : False := by
  have via (z : Z) (p : A.block z = A.block x)
      (q : Cell.turn (v z) (v (A.next z)) (v x) = 0) :
      a=z ∨ a=A.next z := by
    have l := h.weak (p.trans e)
    have m := h.weak (p.trans f)
    have n := h.weak (p.trans g)
    apply l.2
    have s := Slice.scale (v z) (v (A.next z)) (v a) (v b) (v c) (v x)
    rw [q,zero_mul] at s
    exact (mul_eq_zero.mp (show Cell.turn (v z) (v (A.next z)) (v a) *
      Cell.turn (v x) (v b) (v c) = 0 by
        linarith only [s,mul_nonneg l.1 u.le,mul_nonneg m.1 w,mul_nonneg n.1 t])).resolve_right u.ne'
  have i := via x rfl (Slice.start _ _)
  have j := via (A.next.symm x) (A.before _) (by rw [Equiv.apply_symm_apply,Slice.finish])
  rw [Equiv.apply_symm_apply] at j
  exact A.long x ((congrArg A.next ((i.resolve_left ne.symm).symm.trans
    (j.resolve_right ne.symm))).trans (A.next.apply_symm_apply _))

theorem same_fan (t u : A.Chip) (eq : A.block t.val = A.block u.val) :
    Slice.Meet Y (A.triangle t) (A.triangle u) := by
  by_cases same : t = u
  · subst u
    exact fun _ a _ => by rwa [Set.inter_self]
  let a := t.val
  let b := A.next a
  let c := u.val
  let d := A.next c
  let p := A.hub a
  have ca : c ≠ a := fun e => same (Subtype.ext e.symm)
  have db : d ≠ b := fun e => ca (A.next.injective e)
  have pa : p ≠ a := t.property.1.symm
  have pb : p ≠ b := t.property.2.symm
  have cp : p = A.hub c := congrArg A.seed eq
  have pc : p ≠ c := fun e => u.property.1 (e.symm.trans cp)
  have pd : p ≠ d := fun e => u.property.2 (e.symm.trans cp)
  have ba : A.block b = A.block a := A.same a
  have ap : A.block a = A.block p := (A.hub_block _).symm
  have ac : A.block a = A.block c := eq
  have ad : A.block a = A.block d := ac.trans (A.same c).symm
  have fab : 0 < Cell.turn (v p) (v a) (v b) := by
    rw [Cell.rotate]
    exact h _ _ ap pa pb
  have fcd : 0 < Cell.turn (v p) (v c) (v d) := by
    rw [Cell.rotate]
    exact h _ _ (ac.symm.trans ap) pc pd
  unfold triangle
  rw [← show p = A.hub u.val from cp]
  change Slice.Meet Y {A.start a,A.start b,A.start p} {A.start c,A.start d,A.start p}
  have left
      (l : c=a ∨ Cell.turn (v p) (v a) (v c) < 0)
      (r : d=a ∨ Cell.turn (v p) (v a) (v d) < 0) :
      Slice.Meet Y {A.start a,A.start b,A.start p} {A.start c,A.start d,A.start p} :=
    Slice.pair (Slice.through _ _) (Slice.start _ _) (Slice.finish _ _) fab
      (l.imp_left (congrArg A.start)) (r.imp_left (congrArg A.start))
  have right
      (l : c=b ∨ 0 < Cell.turn (v p) (v b) (v c))
      (r : d=b ∨ 0 < Cell.turn (v p) (v b) (v d)) :
      Slice.Meet Y {A.start a,A.start b,A.start p} {A.start c,A.start d,A.start p} := by
    rw [Set.insert_comm (A.start a) (A.start b)]
    have t : 0 < -Cell.turn (v p) (v b) (v a) := by rw [Slice.reverse,neg_neg]; exact fab
    exact Slice.pair (Slice.neg (Slice.through _ _)) (neg_eq_zero.mpr (Slice.start _ _))
      (neg_eq_zero.mpr (Slice.finish _ _)) t
      (l.imp (congrArg A.start) neg_lt_zero.mpr) (r.imp (congrArg A.start) neg_lt_zero.mpr)
  by_cases da : d = a
  · exact left (.inr (by rw [Slice.reverse,← da]; exact neg_lt_zero.mpr fcd)) (.inl da)
  by_cases cb : c = b
  · exact right (.inl cb) (.inr (by rw [← cb]; exact fcd))
  have avoid (x : Z) (e : A.block a = A.block x) (k : p ≠ x) (n : x ≠ a) (m : x ≠ b) :
      ¬(0 ≤ Cell.turn (v p) (v a) (v x) ∧ Cell.turn (v p) (v b) (v x) ≤ 0) := by
    rintro ⟨l,r⟩
    refine h.avoided (x := x) (a := p) (b := a) (c := b) (e.symm.trans ap)
      e.symm (ba.trans e).symm k.symm ?_ ?_ ?_
    · rw [Cell.rotate]
      exact h _ _ e n m
    · rw [Cell.rotate,Cell.rotate,Slice.reverse]
      exact neg_nonneg.mpr r
    · rwa [Cell.rotate]
  have noA : ¬ (Cell.turn (v p) (v a) (v c) ≤ 0 ∧ 0 ≤ Cell.turn (v p) (v a) (v d)) := by
    rintro ⟨l,r⟩
    refine h.avoided (x := a) (a := p) (b := c) (c := d) ap ac ad pa.symm ?_ ?_ ?_
    · rw [Cell.rotate]
      exact h _ _ ac.symm ca.symm (Ne.symm da)
    · rwa [Cell.rotate,Cell.rotate]
    · rw [Cell.rotate,Slice.reverse]
      exact neg_nonneg.mpr l
  have noP : ¬ (0 ≤ Cell.turn (v p) (v a) (v c) ∧ Cell.turn (v p) (v a) (v d) ≤ 0) := by
    rintro ⟨l,r⟩
    exact h.avoided ap.symm (ap.symm.trans ac) (ap.symm.trans ad) pa fcd
      (by rw [Slice.reverse]; exact neg_nonneg.mpr r) l
  rcases Slice.signs (avoid c ac pc ca cb) (avoid d ad pd da db) noA noP with l|r
  · exact left (.inr l.1) (.inr l.2)
  · exact right (.inr r.1) (.inr r.2)

end Positive
end Cap.Blocks
end VertexDecision
