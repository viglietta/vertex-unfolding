import VertexDecision.UniversalPhysicalHingeKey

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

def above (d s : ℝ) (o : V2) := (fun x => o + hub s - x) '' Set.range (leaf d)
def below (d s : ℝ) (p : V2) := (fun x => p - hub s + x) '' Set.range (leaf d)

def stock (d s h : ℝ) (o : V2) : Member → Set V2
  | .top => tipAt d (s^2) o (-E) (-N)
  | .low => mobile d (s^2) (second o s)
  | .upperKey => above d s o
  | .lowerKey => below d s (second o s)
  | .first | .last => shortLink s h

theorem above_center (o x : V2) (k : Slide.Near (1/5) x) :
    o + (hub s + x) ∈ convexHull ℝ (above d s o) := by
  have e (a b : V2) : sq2 ((o+hub s-a)-(o+hub s-b)) = sq2 (a-b) := by
    simp [sq2,dot2]
    ring
  rw [above,StrictTree.move_hull (f:=fun a => o+hub s-a) e]
  refine ⟨-x,leaf_center _ _ ?_,by simp [add_assoc]⟩
  simpa [Slide.Near] using k

theorem below_center (p x : V2) (k : Slide.Near (1/5) x) :
    p - hub s + x ∈ convexHull ℝ (below d s p) := by
  have e (a b : V2) : sq2 ((p-hub s+a)-(p-hub s+b)) = sq2 (a-b) := by
    rw [add_sub_add_left_eq_sub]
  rw [below,StrictTree.move_hull (f:=fun a => p-hub s+a) e]
  exact ⟨x,leaf_center _ _ k,rfl⟩

theorem key_controls (hu : 0 < u) {q : XY} (v : Lattice.At u q o) (d : ℝ) (k : Member)
    (e : k = .upperKey ∨ k = .lowerKey) (w : XY) (hw : w ∈ Member.keep u q k) :
    read u w ∈ convexHull ℝ (stock d (rate u) h o k) := by
  have a := Lattice.twentieth_ok u
  have b := Lattice.hub_ok hu
  have c := Lattice.LR.zero u
  have r := (Lattice.second_ok hu v).add ((Lattice.eight_ok u).neg.xy (Lattice.square_ok hu))
  rcases e with rfl|rfl
  · simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · rw [(v.add (b.add (a.neg.xy a.neg))).read_eq hu]
      exact above_center _ _ (by norm_num [Slide.Near])
    · rw [(v.add (b.add (a.xy a.neg))).read_eq hu]
      exact above_center _ _ (by norm_num [Slide.Near])
    rw [(v.add (b.add (c.xy a))).read_eq hu]
    exact above_center _ _ (by norm_num [Slide.Near])
  have t (x : V2) (g : Slide.Near (1/5) x) :
      second o (rate u) + ((-8,rate u^2):V2) + x ∈
        convexHull ℝ (stock d (rate u) h o .lowerKey) := by
    rw [show ((-8,rate u^2):V2) = -hub (rate u) by simp [hub],← sub_eq_add_neg]
    exact below_center _ _ g
  simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · rw [r.read_eq hu]
    simpa using t 0 (by norm_num [Slide.Near])
  · rw [(r.add (a.xy c)).read_eq hu]
    exact t _ (by norm_num [Slide.Near])
  rw [(r.add (c.xy a)).read_eq hu]
  exact t _ (by norm_num [Slide.Near])

theorem keeps (hu : 10^9 ≤ u) (a : Range d (rate u^2)) {q : XY}
    (v : Lattice.At u q o) (k : Member) (w : XY) (hw : w ∈ Member.keep u q k) :
    read u w ∈ convexHull ℝ (stock d (rate u) h o k) := by
  have f := Lattice.positive hu
  cases k with
  | top =>
    obtain ⟨x,l,r⟩ := upper_keeps hu a v w hw
    rw [l.read_eq f]
    exact r
  | low =>
    obtain ⟨x,l,r⟩ := lower_keeps hu a v w hw
    rw [l.read_eq f]
    exact r
  | first | last =>
    obtain ⟨x,l,r⟩ := rods_keep f q h _ (by first | left;rfl | right;rfl) w hw
    rw [l.read_eq f]
    exact subset_convexHull ℝ _ r
  | upperKey | lowerKey =>
    exact key_controls f v _ _ (by first | left;rfl | right;rfl) w hw

end VertexDecision.Universal.PhysicalHinge
