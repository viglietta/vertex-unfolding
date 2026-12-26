import VertexDecision.OrientedMountSigns

noncomputable section
namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap DiskArms
open Branches (initial points FaceTriple Follows front reverse_front)

open scoped Classical

variable {U D E : Type} {G : Links D E} {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {r : Seats G}

def coreStart (s : E) : Branches.Start U → Shell.Core U E
  | .inl u => .inl u
  | .inr false => Shell.firstWall
  | .inr true => Shell.filler s

def faceArea (g : V3 → V2) (a c p : V3) := Plane.det (g c-g a) (g p-g a)

def DirectedFaces (v : Development (b.faces walls)) (core : Shell.Core U E → FaceTriple)
    (rev : D → Index → Bool) :=
  ∀ f j, (b.orders core rev f j).positive (v.place f)

namespace DirectedFaces

variable {v : Development (b.faces walls)} {core : Shell.Core U E → FaceTriple}
    {rev : D → Index → Bool} (h : DirectedFaces (b:=b) (walls:=walls) v core rev)

include h in
theorem core_area (i : Shell.Core U E) :
    0 < faceArea (v.place (.inl i)) (core i).A (core i).C (core i).P :=
  FaceTriple.determinant.mp (h (.inl i) false)

theorem reverse_area (g : V3 → V2) (a c p : V3) :
    faceArea g c a p = -faceArea g a c p := by
  simp only [faceArea,Plane.det,Prod.fst_sub,Prod.snd_sub]
  ring

include h in
theorem side_cap (z : D) (i : Index) (j : Bool) :
    let a := b.low z i
    let c := b.high z i
    let x := (b.chart z).foot (if j then next i else i)
    let sa := faceArea (v.place (.inr (z,side i))) a c x
    let ca := faceArea (v.place (.inr (z,cap i))) a c (b.W z)
    (if rev z i then sa < 0 ∧ 0 < ca else 0 < sa ∧ ca < 0) ∧ sa * ca < 0 := by
  intro a c x sa ca
  have first := FaceTriple.determinant.mp (h (.inr (z,side i)) j)
  have second := FaceTriple.determinant.mp (h (.inr (z,cap i)) j)
  change 0 < faceArea _ (Branches.lead (rev z i) a c) (Branches.trail (rev z i) a c) x at first
  change 0 < faceArea _ (Branches.trail (rev z i) a c) (Branches.lead (rev z i) a c) (b.W z) at second
  cases eq : rev z i
  · rw [eq] at first second
    change 0 < sa at first
    change 0 < faceArea _ c a (b.W z) at second
    rw [reverse_area,neg_pos] at second
    exact ⟨⟨first,second⟩,mul_neg_of_pos_of_neg first second⟩
  rw [eq] at first second
  change 0 < ca at second
  change 0 < faceArea _ c a x at first
  rw [reverse_area,neg_pos] at first
  exact ⟨⟨first,second⟩,mul_neg_of_neg_of_pos first second⟩

end DirectedFaces

namespace Kit
variable [Fintype U] [Fintype D] [Fintype E]
variable (k : Kit M q t K walls rim rank b r s)
local notation "St" => initial walls s

include k in
theorem grow_signed (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) {n : ℕ}
    (plan : k.stock.Schedule n b.W) (inj : Function.Injective (b.faces walls))
    (ρ : Seats.Reading U E D) (cut : Seats.CutRanks b ρ)
    (rev : D → Index → Bool) (core : Shell.Core U E → FaceTriple)
    (wall : ∀ e, e ≠ s → (core (Shell.filler e)).nondegenerate (walls (Shell.filler e)))
    (d : Development St) (conn : d.connected)
    (ok : ∀ i, (core (coreStart s i)).positive (d.place i))
    (support : Cell.Almost (points d) (d.place (.inr false) (r.point rim (s,false)))
      (d.place (.inr true) (r.point rim (s,true))) (tilt M))
    (diam : ∀ i x, St i x →
      sq2 (d.place i x-d.place (.inr true) (r.point rim (s,true))) ≤ (scale t/2)^2) :
    ∃ (a : Seats G) (v : Development (b.faces walls)),
      a.atRim = r.atRim ∧ a.point rim = r.point rim ∧
      a.Nonalternating s b ρ ∧ DirectedFaces v core rev ∧ Retains a s b walls rim d v := by
  let T := FaceTriple.rule (b.faces walls) (b.orders core rev)
  have beginOK : Follows T d := by
    intro i
    have eq := startFace_eq b walls s i
    change T.allow (St i) (d.place i)
    rw [← eq]
    apply (FaceTriple.local_rule inj (startFace s i) _).mpr
    intro j
    rcases i with u|(_|_)
    · exact ok (.inl u)
    · exact ok (.inr false)
    · exact ok (.inr true)
  have rule := k.signed_rule inj core rev wall
  obtain ⟨a,v,loc,pins,alt,h,keep⟩ := k.grow_ranked_oriented count first second plan inj
    ρ cut rev rule d conn beginOK support diam
  exact ⟨a,v,loc,pins,alt,fun f => (FaceTriple.local_rule inj f _).mp (h f),keep⟩

end Kit
end VertexDecision.DiskSection
