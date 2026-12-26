import VertexDecision.OrientedMountKit

noncomputable section
namespace VertexDecision.Branches
open Flare

structure FaceTriple where
  A : V3
  C : V3
  P : V3

namespace FaceTriple

def measure (a b c : ℝ) := a * b - ((a+b-c)/2)^2

theorem area (a c p : V2) :
    front a c p ^ 2 = measure (sq2 (c-a)) (sq2 (a-p)) (sq2 (c-p)) := by
  simp only [front,Plane.det,measure,sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  ring

def nondegenerate (t : FaceTriple) (s : V3 → Prop) :=
  s t.A ∧ s t.C ∧ s t.P ∧
    0 < measure (sq3 (t.C-t.A)) (sq3 (t.A-t.P)) (sq3 (t.C-t.P))

def positive (t : FaceTriple) (g : V3 → V2) :=
  front (g t.A) (g t.C) (g t.P) < 0

theorem determinant {t : FaceTriple} {g : V3 → V2} :
    t.positive g ↔ 0 < Plane.det (g t.C-g t.A) (g t.P-g t.A) := by
  have e : front (g t.A) (g t.C) (g t.P) = -Plane.det (g t.C-g t.A) (g t.P-g t.A) := by
    simp only [front,Plane.det]
    ring
  rw [positive,e,neg_neg_iff_pos]

theorem nondegenerate.ne {t : FaceTriple} {s : V3 → Prop} (h : t.nondegenerate s)
    (g : V3 → V2) (rigid : ∀ x y, s x → s y → sq2 (g x-g y) = sq3 (x-y)) :
    front (g t.A) (g t.C) (g t.P) ≠ 0 := by
  obtain ⟨a,c,p,pos⟩ := h
  have eq := area (g t.A) (g t.C) (g t.P)
  rw [rigid _ _ c a,rigid _ _ a p,rigid _ _ c p] at eq
  intro e
  rw [e,zero_pow (by decide : 2 ≠ 0)] at eq
  exact pos.ne eq

theorem nondegenerate.choose {t : FaceTriple} {s : V3 → Prop} (h : t.nondegenerate s)
    (g : V3 → V2) (rigid : ∀ x y, s x → s y → sq2 (g x-g y) = sq3 (x-y)) :
    t.positive g ∨ t.positive (flipPoint ∘ g) := by
  rcases (h.ne g rigid).lt_or_gt with v|v
  · exact .inl v
  right
  simp only [positive,Function.comp_apply,flip_front]
  exact neg_neg_of_pos v

theorem of_panel {P A C : V3} {L ε : ℝ} {a c : V2} {s : V3 → Prop}
    (h : FlatPanel P A C L ε a c) (ha : s A) (hc : s C) (hp : s P) :
    (FaceTriple.mk A C P).nondegenerate s := by
  refine ⟨ha,hc,hp,?_⟩
  have e := area a c 0
  rw [sub_zero,sub_zero,h.left,h.right,h.base] at e
  exact (sq_pos_of_ne_zero h.strict_front.ne).trans_eq e

def rule {F : Type} (shape : F → V3 → Prop) (test : F → Bool → FaceTriple) : FaceRule where
  allow s g := ∀ f, shape f = s → ∀ j, (test f j).positive g
  motion := by
    intro s g ok R o z f e j
    simp only [positive,turn_shift_front]
    exact ok f e j

theorem local_rule {F : Type} {shape : F → V3 → Prop} {test : F → Bool → FaceTriple}
    (inj : Function.Injective shape) (f : F) (g : V3 → V2) :
    (rule shape test).allow (shape f) g ↔ ∀ j, (test f j).positive g := by
  constructor
  · exact fun h => h f rfl
  intro ok i eq
  rw [inj eq]
  exact ok

end FaceTriple
end VertexDecision.Branches

namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap DiskArms
open Branches (FaceTriple lead trail front reverse_front initial points Follows)

variable {U D E : Type} {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

namespace Batch

def orders (b : Batch D) (core : Shell.Core U E → FaceTriple) (rev : D → Index → Bool) :
    Shell.All U E D Panel → Bool → FaceTriple
  | .inl f, _ => core f
  | .inr (z,false,i), j =>
    ⟨lead (rev z i) (b.low z i) (b.high z i), trail (rev z i) (b.low z i) (b.high z i),
      (b.chart z).foot (if j then next i else i)⟩
  | .inr (z,true,i), _ =>
    ⟨trail (rev z i) (b.low z i) (b.high z i),lead (rev z i) (b.low z i) (b.high z i),b.W z⟩

end Batch

namespace Kit
variable (k : Kit M q t K walls rim rank b r s)

include k in
theorem side_triples (core : Shell.Core U E → FaceTriple) (rev : D → Index → Bool)
    (z : D) (i : Index) (j : Bool) :
    (b.orders core rev (.inr (z,side i)) j).nondegenerate (b.side z i) := by
  let p := if j then next i else i
  have hp : b.side z i ((b.chart z).foot p) := by
    cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
  have lo : b.side z i (b.low z i) := .inr (.inr (.inl rfl))
  have hi : b.side z i (b.high z i) := .inr (.inr (.inr rfl))
  have loc : (b.chart z).foot p = rim z (b.sort z (orig p)) := by
    rw [Chart.foot_eq,(k.valid.ready z).exact]
    rfl
  have h := k.lateral.flat z i (b.sort z (orig p))
  rw [← loc] at h
  obtain ⟨a,c,flat⟩ := Branches.FlatPanel.directed h (rev z i)
  have l : b.side z i (lead (rev z i) (b.low z i) (b.high z i)) := by
    unfold lead
    split <;> assumption
  have r : b.side z i (trail (rev z i) (b.low z i) (b.high z i)) := by
    unfold trail
    split <;> assumption
  exact FaceTriple.of_panel flat l r hp

theorem signed_rule (inj : Function.Injective (b.faces walls))
    (core : Shell.Core U E → FaceTriple) (rev : D → Index → Bool)
    (wall : ∀ e, e ≠ s → (core (Shell.filler e)).nondegenerate (walls (Shell.filler e))) :
    (k.stock.directed rev).FitsRule b.W (FaceTriple.rule (b.faces walls) (b.orders core rev)) := by
  constructor
  · intro z i g rigid support
    apply (FaceTriple.local_rule inj (.inr (z,side i)) g).mpr
    intro j
    have h := k.side_triples core rev z i j
    exact lt_of_le_of_ne (support _ h.2.2.1) (h.ne g rigid)
  · intro z i g outer
    have eq : Branches.triangle ((k.stock.directed rev).A z i) ((k.stock.directed rev).C z i)
        (b.W z) = b.faces walls (.inr (z,cap i)) := k.stock.directed_crown rev z i (b.W z)
    rw [eq]
    apply (FaceTriple.local_rule inj (.inr (z,cap i)) g).mpr
    intro j
    change front (g ((k.stock.directed rev).C z i)) (g ((k.stock.directed rev).A z i))
      (g (b.W z)) < 0
    rw [reverse_front]
    exact neg_neg_of_pos outer
  · intro e ne g rigid
    have a := (wall e ne).choose g rigid
    exact a.imp (fun h => (FaceTriple.local_rule inj (.inl (Shell.filler e)) _).mpr (fun _ => h))
      (fun h => (FaceTriple.local_rule inj (.inl (Shell.filler e)) _).mpr (fun _ => h))

end Kit
end VertexDecision.DiskSection
