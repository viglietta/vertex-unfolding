import VertexDecision.Fixtures

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open Slide (Near)

abbrev TipIndex := Bool ⊕ Bool
abbrev HingeIndex := TipIndex ⊕ Arm ⊕ Arm

variable {p : Port} {F W : Bodies} {d c u v : V2} {s h : ℝ} {f g : V2 → V2}

def alignedTip (s h : ℝ) (d u v : V2) (f g : V2 → V2) : TipIndex → Set V2
  | .inl true => tetherFace s d u v
  | .inl false => upperTip s
  | .inr true => f '' outline (link h)
  | .inr false => g '' outline (link h)

def hingeFace (s h : ℝ) (d u v : V2) (f g : V2 → V2) : HingeIndex → Set V2
  | .inl i => alignedTip s h d u v f g i
  | .inr (.inl a) => topArm s a
  | .inr (.inr a) => arm s d u v a

theorem aligned_inside (i : TipIndex) :
    alignedTip s h d u v f g i ∈ centralFaces s h d u v f g := by
  rcases i with (_|_)|(_|_) <;> simp [alignedTip,centralFaces]

theorem tip_clear (r : Rig s h d u v c f g) :
    Pairwise (fun i j => Apart (alignedTip s h d u v f g i) (alignedTip s h d u v f g j)) := by
  rintro ((_ | _)|(_ | _)) ((_ | _)|(_ | _)) ne
  all_goals
    first | exact (ne rfl).elim | exact r.one | exact r.two | exact r.three | exact r.four |
      exact r.five | exact r.six | exact backward r.one | exact backward r.two |
      exact backward r.three | exact backward r.four | exact backward r.five | exact backward r.six

theorem hinge_clear (r : Rig s h d u v c f g) :
    Pairwise (fun i j => Apart (hingeFace s h d u v f g i) (hingeFace s h d u v f g j)) := by
  rintro (i|i|i) (j|j|j) ne
  · exact tip_clear r (fun e => ne (congrArg Sum.inl e))
  · exact (r.clear _ (aligned_inside i) j).1
  · exact backward (r.clear _ (aligned_inside i) j).2
  · exact backward (r.clear _ (aligned_inside j) i).1
  · exact r.up (fun e => ne (by rw [e]))
  · exact backward (r.cross j i)
  · exact (r.clear _ (aligned_inside j) i).2
  · exact r.cross i j
  · exact r.down (fun e => ne (by rw [e]))

theorem hinge_bounds (pos : 0 < s) (sm : s ≤ 1/10000) (dx : |d.1| ≤ 1)
    (dy : |d.2+2*s^2| ≤ 1)
    (inside : ∀ A ∈ centralFaces s h d Lock.E Lock.N f g, central s d A)
    (i : HingeIndex) (z : V2) (hz : z ∈ hingeFace s h d Lock.E Lock.N f g i) :
    |z.1| ≤ 10 ∧ d.2+2*s^2-5 ≤ z.2+s^2 ∧ z.2+s^2 ≤ 5 := by
  rcases i with i|i|i
  · obtain ⟨a,b,e⟩ := inside _ (aligned_inside i)
    exact ⟨(a z hz).trans (by norm_num),by linarith [b z hz],by linarith [e z hz]⟩
  · have h := top_box pos sm i z hz
    have a : (xArm i:ℝ) ≤ 4 := by exact_mod_cast (min_le_right i.val 4)
    have b : (yArm i:ℝ) ≤ 2 := by exact_mod_cast (min_le_right (6-i.val) 2)
    simp only [Near,abs_le,Prod.fst_sub,Prod.snd_sub] at h dy ⊢
    repeat' apply And.intro
    all_goals linarith [Nat.cast_nonneg (α := ℝ) (xArm i),Nat.cast_nonneg (α := ℝ) (yArm i)]
  · have h := bot_box pos sm d i z hz
    have a : (xArm i:ℝ) ≤ 4 := by exact_mod_cast (min_le_right i.val 4)
    have b : (yArm i:ℝ) ≤ 2 := by exact_mod_cast (min_le_right (6-i.val) 2)
    simp only [Near,abs_le,Prod.fst_sub,Prod.snd_sub] at h dx dy ⊢
    repeat' apply And.intro
    all_goals linarith [Nat.cast_nonneg (α := ℝ) (xArm i),Nat.cast_nonneg (α := ℝ) (yArm i)]

namespace Port

def jump (p : Port) (F W : Bodies) := p.peer.centerAt F W-p.centerAt F W
def drop (p : Port) (F W : Bodies) (s : ℝ) : V2 :=
  ((p.jump F W).1,(p.jump F W).2 - 2*s^2)

def unionHinge (p : Port) (F W : Bodies) (s h : ℝ) (f g : V2 → V2) (i : HingeIndex) :=
  offsetBy (p.centerAt F W+(0,s^2)) (hingeFace s h (p.drop F W s) Lock.E Lock.N f g i)

theorem hinge_fit (pos : 0 < s) (sm : s ≤ 1/10000) (direction : p.outward = Lock.N)
    (near : Near 1 (p.jump F W))
    (rig : Rig s h (p.drop F W s) Lock.E Lock.N c f g)
    (inside : ∀ A ∈ centralFaces s h (p.drop F W s) Lock.E Lock.N f g,
      Lock.Plate.central s (p.drop F W s) A) :
    Fits p F W .hinge (p.unionHinge F W s h f g) := by
  refine ⟨?_,fun _ _ ne => offset_apart _ (hinge_clear rig ne)⟩
  intro i
  have v : |(p.drop F W s).2+2*s^2| ≤ 1 := by simpa only [drop,sub_add_cancel] using near.2
  have b := hinge_bounds (d := p.drop F W s) pos sm near.1 v inside i
  have k := near
  simp only [Near,jump,abs_le,Prod.fst_sub,Prod.snd_sub] at k
  constructor <;> rintro _ ⟨z,hz,rfl⟩ <;> have a := b z hz
  all_goals
    simp only [Near,drop,jump,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,abs_le] at a ⊢
    simp [peer_outward,direction,Lock.N,dot2,RodKind.limit,RodKind.start]
    repeat' apply And.intro
    all_goals linarith

theorem assemble_hinge (pos : 0 < s) (sm : s ≤ 1/10000) (direction : p.outward = Lock.N)
    (near : Near (s^2/100) (p.jump F W)) :
    ∃ b : V2, Rig s ((Lock.delta s)^2) (p.drop F W s) Lock.E Lock.N b (path 0 b)
      (path (p.drop F W s) b) ∧
      Fits p F W .hinge (p.unionHinge F W s ((Lock.delta s)^2) (path 0 b)
        (path (p.drop F W s) b)) := by
  obtain ⟨l,k,_⟩ := rounding pos sm
  have thin : |(Lock.delta s)^2| ≤ 1/10 := by rw [abs_of_pos l]; exact k.trans (by norm_num)
  have h : |(p.drop F W s).2+2*s^2| ≤ s^2/100 := by simpa only [drop,sub_add_cancel] using near.2
  obtain ⟨b,r,t⟩ := create_rig pos sm thin (p := p.drop F W s) near.1 h
  have tiny : s^2/100 ≤ 1 := by nlinarith
  exact ⟨b,r,hinge_fit pos sm direction ⟨near.1.trans tiny,near.2.trans tiny⟩ r t⟩

end Port
end VertexDecision.Trace
