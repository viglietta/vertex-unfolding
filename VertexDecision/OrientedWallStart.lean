import VertexDecision.OrientedWings

noncomputable section
namespace VertexDecision.Branches
open Flare

theorem flip_involution (x : V2) : flipPoint (flipPoint x) = x := by
  simp [flipPoint]

theorem flip_apart {S T : Set V2} (h : Apart S T) :
    Apart (flipPoint '' S) (flipPoint '' T) := by
  have a : Slide.Axes (1,0) (0,-1) := by
    constructor <;> norm_num [sq2,dot2]
  have e : flipPoint = Lock.Plate.world 0 (1,0) (0,-1) := by
    funext x
    simp [flipPoint,Lock.Plate.world,Lock.place]
  rw [e]
  exact Lock.Plate.world_apart a h

variable {I : Type} {P : I → V3 → Prop}

def mirrorDevelopment (d : Development P) : Development P where
  place i := flipPoint ∘ d.place i
  rigid i x y hx hy := (flip_sq _ _).trans (d.rigid i x y hx hy)
  apart i j ne := by
    unfold polygon
    rw [Set.image_comp,Set.image_comp]
    exact (separation_iff _ _).mpr (flip_apart ((separation_iff _ _).mp (d.apart i j ne)))
  retained := d.retained
  contact i j h := by
    obtain ⟨p,a,b,t⟩ := d.contact i j h
    exact ⟨p,a,b,congrArg flipPoint t⟩

theorem mirror_points (d : Development P) :
    points (mirrorDevelopment d) = flipPoint '' points d := by
  ext x
  constructor
  · rintro ⟨i,v,h,rfl⟩
    exact ⟨_,⟨i,v,h,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,v,h,rfl⟩,rfl⟩
    exact ⟨i,v,h,rfl⟩

end VertexDecision.Branches

namespace VertexDecision.DiskSection
open Flare Branches Cap Cap.Links

variable {U E : Type} {s : E} {walls : Shell.Core U E → V3 → Prop}
    {pin : End E → V3} {t M : ℝ}

def StartsAt (pin : End E → V3) (t M : ℝ) (d : Development (initial walls s)) :=
  d.connected ∧
    Cell.Almost (points d) (d.place (.inr false) (pin (s,false)))
      (d.place (.inr true) (pin (s,true))) (DiskArms.tilt M) ∧
    ∀ i x, initial walls s i x →
      sq2 (d.place i x-d.place (.inr true) (pin (s,true))) ≤ (DiskArms.scale t/2)^2

theorem StartsAt.forget {d : Development (initial walls s)}
    (h : StartsAt pin t M d) : Starting s walls pin t M := ⟨d,h⟩

theorem StartsAt.mirror {d : Development (initial walls s)}
    (h : StartsAt pin t M d) : StartsAt pin t M (mirrorDevelopment d) := by
  refine ⟨h.1,?_,?_⟩
  · rw [mirror_points]
    exact flipped_almost h.2.1
  · intro i x hx
    exact (flip_sq _ _).trans_le (h.2.2 i x hx)

end VertexDecision.DiskSection

namespace VertexDecision.Cap.WallLine
open Flare Branches DiskSection Links

variable {U E : Type} {s : E} {walls : Shell.Core U E → V3 → Prop}
    {pin : End E → V3} {t M B R : ℝ}

theorem begin_at_preserving (a : U) (p : V3) (o : V2) (b : 0 ≤ B) (l : 0 ≤ R)
    (g : 8*(B+R) ≤ t) (m : 0 < M)
    (d : Development (fun u => walls (.inl u)))
    (board : Foothold (Branches.initial walls s) a p o B d)
    (across : ∀ u x, walls (.inl u) x → |(d.place u x).1-o.1| ≤ B)
    (f : Bool → V3 → V2)
    (z : ∀ i, Wing (Branches.initial walls s (.inr i)) p (pin (s,i)) i o B (f i))
    (short : ∀ i x, Branches.initial walls s (.inr i) x → sq3 (x-p) ≤ R^2) :
    ∃ D : Development (Branches.initial walls s), StartsAt pin t M D ∧
      D.place = Sum.elim d.place f := by
  obtain ⟨D,c,h⟩ := join_wings board z
  have j := join_support board z D h
  have low (i : Bool) (x : V3) (e : Branches.initial walls s (.inr i) x) :
      sq2 (D.place (.inr i) x-o) ≤ R^2 := by
    rw [h,Sum.elim_inr,← (z i).origin,(z i).metric x p e (z i).foot]
    exact short i x e
  refine ⟨D,⟨c,⟨_,_,j false,j true,?_,?_⟩,?_⟩,h⟩
  · norm_num [polarity,dot2]
  · norm_num [polarity,dot2,Plane.det,DiskArms.tilt]
    positivity
  · intro i x e
    apply area_bound b l g _ (low true _ (z true).tip)
    cases i with
    | inl u =>
      rw [h,Sum.elim_inl]
      have h₁ := (sq_le_sq₀ (abs_nonneg _) b).mpr (across u x e)
      have h₂ := (sq_le_sq₀ (abs_nonneg _) b).mpr (board.bound u x e)
      rw [sq_abs] at h₁ h₂
      simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
      linarith [sq_nonneg R]
    | inr i => exact (low i x e).trans (le_add_of_nonneg_left (by positivity))

end VertexDecision.Cap.WallLine

namespace VertexDecision.Cap.Pins
open Flare WallLine Branches DiskSection Links

variable {U K R E : Type} {A : Pins U K R} {C : R → V2} {z : A.Bottom → V3}
    {s : E} {walls : Shell.Core U E → V3 → Prop} {pin : End E → V3} {t M B D : ℝ}

theorem OrientedWestern.attach (h : A.OrientedWestern C B) (m : A.congruent C z) (s : E)
    (base : ∀ u, walls (.inl u) = A.baseFace z u) :
    ∃ (o : V2) (d : Development (fun u => walls (.inl u))),
      Foothold (Branches.initial walls s) (A.owner A.root) (z (A.point A.root)) o B d ∧
      (∀ u x, walls (.inl u) x → |(d.place u x).1-o.1| ≤ B) ∧
      A.ConvexRows (fun x => d.place (A.owner x) (z (A.point x))) := by
  obtain ⟨g,h,rows,w⟩ := h
  obtain ⟨f,e⟩ := h.realize m
  have rep (u : U) (p : V3) : walls (.inl u) p ↔ ∃ x, A.owner x = u ∧ z (A.point x) = p := by
    rw [base,base_corner]
  have j (k : K) : f (A.graph.left k) (z (A.point (A.pin (.inl k)))) =
      f (A.graph.right k) (z (A.point (A.pin (.inl k)))) := by
    rw [← A.first,← A.second,e,h.pin,A.joint,e]
  have k (i : K) : ∃ p, walls (.inl (A.graph.left i)) p ∧ walls (.inl (A.graph.right i)) p ∧
      f (A.graph.left i) p = f (A.graph.right i) p :=
    ⟨_,(rep _ _).mpr ⟨_,A.first i,rfl⟩,(rep _ _).mpr ⟨_,A.second i,congrArg z (A.joint i).symm⟩,j i⟩
  have rigid (u : U) (p q : V3) (hp : walls (.inl u) p) (hq : walls (.inl u) q) :
      sq2 (f u p-f u q) = sq3 (p-q) := by
    obtain ⟨x,rfl,rfl⟩ := (rep _ _).mp hp
    obtain ⟨y,hy,rfl⟩ := (rep _ _).mp hq
    rw [e,← hy,e,h.rigid _ _ hy.symm,← m _ _ hy.symm]
  have sep (u v : U) (ne : u ≠ v) :
      Disjoint (_root_.interior (polygon (walls (.inl u)) (f u)))
        (_root_.interior (polygon (walls (.inl v)) (f v))) := by
    rw [base,base,at_corner f e,at_corner f e]
    exact h.apart u v ne
  refine ⟨g A.root,⟨f,rigid,sep,A.graph.Adj,?_⟩,
    ⟨A.tree.1,(rep _ _).mpr ⟨_,rfl,rfl⟩,e _,?_,?_⟩,?_,?_⟩
  case refine_5 =>
    change A.ConvexRows (fun x => f (A.owner x) (z (A.point x)))
    simp only [e]
    exact rows
  · rintro u v ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact k i
    · obtain ⟨p,a,b,eq⟩ := k i
      exact ⟨p,b,a,eq.symm⟩
  all_goals
    intro u x t
    obtain ⟨i,rfl,rfl⟩ := (rep _ _).mp t
    simp only [e]
    first | exact (w i).1 | exact (w i).2.2 | exact (w i).2.1


theorem OrientedWestern.begin {frame : Bool → Frame} {δ : ℝ}
    (h : A.OrientedWestern C B) (m : A.congruent C z)
    (base : ∀ u, walls (.inl u) = A.baseFace z u) (b : 0 ≤ B) (l : 0 ≤ D)
    (g : 8*(B+D) ≤ t) (hi : 0 < M)
    (arms : ∀ i o, ∃ f, Wing (Branches.initial walls s (.inr i))
      (z (A.point A.root)) (pin (s,i)) i o B f ∧ DirectChart (frame i) δ (flipPoint ∘ f))
    (short : ∀ i x, Branches.initial walls s (.inr i) x → sq3 (x-z (A.point A.root)) ≤ D^2) :
    ∃ d : Development (Branches.initial walls s), StartsAt pin t M d ∧
      A.ConvexRows (fun x => d.place (.inl (A.owner x)) (z (A.point x))) ∧
      ∀ i, DirectChart (frame i) δ (d.place (.inr i)) := by
  obtain ⟨o,d,u,v,rows⟩ := h.attach m s base
  have board : Foothold (Branches.initial walls s) (A.owner A.root) (z (A.point A.root))
      (flipPoint o) B (mirrorDevelopment d) := by
    refine ⟨u.connected,u.attached,congrArg flipPoint u.at_root,u.east,?_⟩
    intro i x hx
    change |-((d.place i x).2)- -o.2| ≤ B
    rw [neg_sub_neg,abs_sub_comm]
    exact u.bound i x hx
  choose f ok signed using fun i => arms i (flipPoint o)
  obtain ⟨r,w,eq⟩ := begin_at_preserving _ _ _ b l g hi _ board v f ok short
  refine ⟨mirrorDevelopment r,w.mirror,?_,?_⟩
  · change A.ConvexRows (fun x => flipPoint (r.place (.inl (A.owner x)) (z (A.point x))))
    simp only [eq,Sum.elim_inl,mirrorDevelopment,Function.comp_apply,flip_involution]
    exact rows
  · intro i
    change DirectChart (frame i) δ (flipPoint ∘ r.place (.inr i))
    rw [eq,Sum.elim_inr]
    exact signed i

end VertexDecision.Cap.Pins
