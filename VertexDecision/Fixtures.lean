import VertexDecision.Envelope
import VertexDecision.PanelGrid

noncomputable section
namespace VertexDecision.Trace
open Flare Lock.Plate VertexDecision.Array
open Slide (Near)

variable {p q : Port} {F W : Bodies} {r : RodKind} {A B : Set V2}
    {s h m : ℝ} {c u v x : V2} {I : Type}

structure Fits (p : Port) (F W : Bodies) (r : RodKind) (f : I → Set V2) : Prop where
  inside : ∀ i, Envelope p F W r (f i)
  separate : Pairwise (fun i j => Apart (f i) (f j))

def offsetBy (d : V2) (A : Set V2) := (d+·) '' A

theorem offset_apart (d : V2) (h : Apart A B) : Apart (offsetBy d A) (offsetBy d B) := by
  have eq (n z : V2) : dot2 n (d+z) = dot2 n d + dot2 n z := by simp [dot2]; ring
  rcases h with ⟨n,t,e,f⟩|⟨n,t,e,f⟩|⟨n,t,e,f,g⟩
  · refine .inl ⟨n,dot2 n d+t,e,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [eq,f _ hz]
  · refine .inr (.inl ⟨n,dot2 n d+t,e,?_⟩)
    rintro _ ⟨z,hz,rfl⟩
    rw [eq,f _ hz]
  · refine .inr (.inr ⟨n,dot2 n d+t,e,?_,?_⟩)
    · rintro _ ⟨z,hz,rfl⟩
      rw [eq]
      exact add_le_add_right (f _ hz) _
    · rintro _ ⟨z,hz,rfl⟩
      rw [eq]
      exact add_le_add_right (g _ hz) _

theorem offset_test (d : V2) :
    offsetBy d (testFace s c u v h m) = testFace s (d+c) u v h m := by
  unfold offsetBy testFace
  rw [Set.image_image]
  congr 1
  funext z
  simp only [stand,world,add_assoc]

namespace Port

def panel (p : Port) (F W : Bodies) (s h m : ℝ) :=
  testFace s (p.centerAt F W - h • p.outward) (-p.tangent) (-p.outward) h m

def checks (p : Port) (F W : Bodies) (s h m : ℝ) : Bool → Set V2
  | true => p.panel F W s 0 m
  | false => p.peer.panel F W s h m

theorem panel_bounds (pos : 0 < s) (sm : s ≤ 1/10000)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1) (z : V2) (hz : z ∈ p.panel F W s h m) :
    Near 3 (z-p.centerAt F W) ∧ -(1/2) ≤ dot2 p.outward (z-p.centerAt F W) ∧
      dot2 p.outward (z-p.centerAt F W) ≤ 3 := by
  obtain ⟨a,ha,rfl⟩ := hz
  have d : |a.1| ≤ 2 ∧ 0 ≤ a.2 ∧ a.2 ≤ 8+1/20 := by
    rcases station_zone pos sm (show Lock.Plate.Front.admissible (.test h m) from ⟨rise,skew⟩) ha
      with rfl|⟨i,j,k⟩
    · norm_num
    · exact ⟨i.trans (by norm_num [Lock.Plate.Front.radius]),j.le,k⟩
  rw [show stand (p.centerAt F W - h • p.outward) (-p.tangent) (-p.outward) h a -
      p.centerAt F W = (-2*a.1/5) • p.tangent + (3-2*a.2/5) • p.outward by
        apply Prod.ext <;> simp [stand,world,Lock.place] <;> ring]
  unfold tangent
  rcases p.aligned with e|e|e|e <;>
    simp [e,Near,Lock.E,Lock.N,Lock.perp,dot2,abs_le] <;>
    repeat' apply And.intro
  all_goals linarith [(abs_le.mp d.1).1,(abs_le.mp d.1).2]

theorem panel_in (pos : 0 < s) (sm : s ≤ 1/10000)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1)
    (near : Near 1 (p.peer.centerAt F W-p.centerAt F W)) :
    Envelope p F W .compare (p.panel F W s h m) := by
  have lim : RodKind.compare.limit = 3 := by norm_num [RodKind.limit,RodKind.start]
  constructor
  · intro z hz
    obtain ⟨a,_,c⟩ := panel_bounds pos sm rise skew z hz
    exact ⟨⟨a.1.trans (by norm_num),a.2.trans (by norm_num)⟩,lim.symm ▸ c⟩
  · intro z hz
    obtain ⟨a,b,_⟩ := panel_bounds pos sm rise skew z hz
    rw [peer_outward,lim]
    simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le] at near a ⊢
    refine ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,?_⟩
    rcases p.aligned with e|e|e|e <;> simp [e,dot2,Lock.E,Lock.N] at b ⊢ <;> linarith

theorem checks_fit (pos : 0 < s) (sm : s ≤ 1/10000)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1)
    (near : Near 1 (p.peer.centerAt F W-p.centerAt F W))
    (apart : Apart (p.panel F W s 0 m) (p.peer.panel F W s h m)) :
    Fits p F W .compare (p.checks F W s h m) := by
  have back : Near 1 (p.peer.peer.centerAt F W-p.peer.centerAt F W) := by
    rw [peer_twice]
    simpa [Near,abs_sub_comm] using near
  constructor
  · rintro (_|_)
    · simpa only [checks,peer_twice] using (panel_in pos sm rise skew back).flip
    · exact panel_in pos sm (by norm_num) skew near
  · rintro (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact backward apart
    · exact apart
    · exact (ne rfl).elim

end Port
end VertexDecision.Trace
