import VertexDecision.RimPrefix

noncomputable section

namespace VertexDecision.Cap.Outline
open Flare DiskMap DiskSection Relation Rim
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
variable (b : Batch (UnitDisk P sel))
variable (d : UnitDisk P sel) (k : Fin 3)

local notation "Use" => L.shellUses special sel order b.sort C count
local notation "Adj" => L.shellEdge special sel order b.sort C count
local notation "Face" => IndexF U P sel
local notation "Node" => SurfaceV V P B sel
local notation "Mark" => (original sel (socket sel d k) : Node)
local notation "R" => linkEdges Use Adj Mark
local notation "Seat" => (Seats.seatFace b d k : Fin 8 → Face)

def rimSpoke (i : Fin 8) : Node :=
  onDisk sel b.sort d (band (DiskMap.reserve ((b.sort d).symm k) i))

local notation "Spoke" => (rimSpoke (V := V) (B := B) sel b d k)
abbrev RimLink := RimCycle Seat Spoke R

theorem seated (i : Fin 8) : Use (Seat i) Mark := by
  exact L.panel_contact special sel order b.sort (k,d) i

theorem spoke_edge (i : Fin 8) : Adj Mark (Spoke i) := by
  let a := (b.sort d).symm k
  let j := DiskMap.reserve a i
  have whereAt : orig j = a := (reservation _ _).1
  refine .inr ⟨d,DiskMap.base (orig j),band j,.inl (.spoke j),?_,rfl⟩
  rw [whereAt]
  simp [Glue.place,DiskMap.base,mount,a]

theorem neighbors (i j : Fin 8) (n : i.val+1 = j.val) :
    R (.inl (Seat i)) (.inr (Spoke j)) ∧ R (.inr (Spoke j)) (.inl (Seat j)) := by
  have edge := L.spoke_edge special sel order C count b d k j
  have atBand (p : Fin 8) (e : p = j ∨ p.val+1 = j.val) : Use (Seat p) (Spoke j) := by
    let a := (b.sort d).symm k
    exact (L.shell_local special sel order b.sort C count d (side (DiskMap.reserve a p))
      (band (DiskMap.reserve a j))).mpr
      (e.imp (congrArg (DiskMap.reserve a)) (reserve_consecutive _ _ _))
  exact ⟨⟨L.seated special sel order C count b d k i,edge,atBand _ (.inr n)⟩,
    ⟨L.seated special sel order C count b d k j,edge,atBand _ (.inl rfl)⟩⟩

theorem rim_chain : Chain R 14 (seatChain Seat Spoke) := by
  apply seatChain_chain Seat Spoke _ _ (L.neighbors special sel order C count b d k)
  · intro i j e
    exact (reserves_inj (congrArg (fun x => x.2.2) (Sum.inr.inj e))).2
  · intro i j e
    exact (reserves_inj (Option.some.inj
      (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj e))).2)).2

variable [Fintype (SurfaceV V P B sel)] [Fintype (IndexF U P sel)]
variable {faces : IndexF U P sel → V3 → Prop} {pos : SurfaceV V P B sel → V3}

theorem rim_link (sphere : PolyhedralSphere faces pos Use Adj) : Nonempty (L.RimLink special sel order C count b d k) := by
  obtain ⟨t,n,first⟩ := (L.rim_chain special sel order C count b d k).complete
    (sphere_regular sphere Mark) (by decide)
  exact ⟨t,n,first⟩

theorem rim_readings (sphere : PolyhedralSphere faces pos Use Adj) :
    ∃ ρ : Seats.Reading U (SurfaceE P sel) (UnitDisk P sel), Seats.CutRanks b ρ ∧
      ∀ d k, ∃ t : L.RimLink special sel order C count b d k,
        ∀ f, ρ d k f = t.rank (.inl f) := by
  let t (d : UnitDisk P sel) (k : Fin 3) :=
    Classical.choice (L.rim_link special sel order C count b d k sphere)
  refine ⟨fun d k f => (t d k).rank (.inl f),⟨?_,?_⟩,fun d k => ⟨t d k,fun _ => rfl⟩⟩
  · intro d k i j h
    dsimp only
    rw [(t d k).first,(t d k).first]
    omega
  · intro d k i f
    rw [(t d k).first]
    exact lt_of_le_of_lt (by omega : 2*i.val ≤ 14) ((t d k).after (by intros; simp [Seats.seatFace]))

end VertexDecision.Cap.Outline
