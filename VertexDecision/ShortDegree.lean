import VertexDecision.ShortDegreeRoof

noncomputable section
namespace VertexDecision
open scoped Classical
open Flare

namespace DiskMap
open DiskSection

def rimKey (k : Fin 3) (i : Index) : Fin 11 := ⟨level k i % 11, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1200000 in
theorem rimKey_unique :
    ∀ k : Fin 3, ∀ i j : Index, sees i k → sees j k → rimKey k i = rimKey k j → i=j := by
  decide

theorem rim_bound (k : Fin 3) : Few (fun f => has f (base k)) 11 := by
  have all : Few (fun _ : Fin 11 => True) 11 := by simpa using Few.total (fun _ : Fin 11 => True)
  apply all.inject (fun f => rimKey k f.2) (fun _ _ => trivial)
  intro x y h g e
  exact Prod.ext (h.1.trans g.1.symm) (rimKey_unique k _ _ h.2 g.2 e)

theorem inner_bound (i : Option Index) : Few (fun f => has f (.inr i)) 28 := by
  cases i with
  | none =>
    have all : Few (fun _ : Index => True) 28 := by simpa using Few.total (fun _ : Index => True)
    exact all.inject Prod.snd (fun _ _ => trivial)
      (fun _ _ h g e => Prod.ext (h.trans g.symm) e)
  | some i =>
    have two : Few (fun _ : Bool => True) 2 := by simpa using Few.total (fun _ : Bool => True)
    have a : Few (fun f : Panel => has f (band i)) 4 := by
      apply two.fiber (m:=2) Prod.fst (fun _ _ => trivial)
      intro b
      apply Few.two (b,i) (b,before i)
      intro f h
      exact ((band_iff f i).mp h.1).imp (Prod.ext h.2) (Prod.ext h.2)
    exact a.weaken (by decide)

end DiskMap

namespace Cap.Outline
set_option synthInstance.maxSize 8192

variable {V T P U B : Type} {r : T} (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool) (chart : Chart P sel)

theorem panel_count (d : UnitDisk P sel) (p : DiskMap.Pt) {n : ℕ}
    (h : Few (fun f => DiskMap.has f p) n) :
    Few (fun z : UnitDisk P sel × DiskMap.Panel =>
      L.allUses special sel order chart (.inr z) (Glue.place (mount sel chart) d p)) n := by
  apply h.map (fun f => (d,f))
  rintro ⟨e,f⟩ ⟨q,a,b⟩
  obtain ⟨rfl,rfl⟩ := Glue.disjoint_places _ (mount_disjoint sel chart) b
  exact ⟨f,a,rfl⟩

theorem rim_count (d : UnitDisk P sel) (i : Fin 3) :
    Few (fun z : UnitDisk P sel × DiskMap.Panel =>
      L.allUses special sel order chart (.inr z) (.inl (.inr (i,d)))) 11 := by
  have t := L.panel_count special sel order chart d _ (DiskMap.rim_bound ((chart d).symm i))
  simpa only [DiskMap.base,Glue.place,mount,Equiv.apply_symm_apply] using t

variable [Fintype P] [Fintype T] (C : Walls.Base L.perm B U)
    (count : Fintype.card T + 2 = Fintype.card (Option P))

local notation "D" => L.deck special sel order chart count C

theorem short_upper (h : ∀ v, Few (fun s => L.base s = v) 6)
    (v : UpperV V P sel) : Few (fun f => Walls.uses D C f (.inl v)) 28 := by
  rcases v with (v|⟨i,d⟩)|⟨d,k⟩
  · apply Few.split (n:=26+0) (m:=0+2)
    · apply Few.split
      · exact (L.low_six special v (h v)).fiber (source sel)
          (fun _ g => L.project special sel order (x:=.inl v) g)
          (L.few_at_source special sel order (.inl v))
      · apply Few.none
        rintro ⟨e,f⟩ ⟨j|j,_,b⟩ <;> simp [Glue.place,mount] at b
    · exact Few.split (Few.none (fun _ t => t)) ((D).top_bound _)
  · have a := L.rim_count special sel order chart d i
    rcases L.high_split special sel order i d with ⟨b,c⟩|b
    · apply Few.split (n:=17+11) (m:=0+0)
      · exact Few.split b a
      · apply Few.split (Few.none (fun _ t => t))
        exact Few.none c
    · apply Few.weaken (n:=12+11+(0+2)) _ (by decide)
      exact Few.split (Few.split b a) (Few.split (Few.none (fun _ t => t)) ((D).top_bound _))
  · apply Few.split (n:=0+28) (m:=0+0)
    · exact Few.split (Few.none (fun _ t => t))
        (L.panel_count special sel order chart d _ (DiskMap.inner_bound k))
    · apply Few.split (Few.none (fun _ t => t))
      apply Few.none
      rintro w (e|e|⟨b,p,i,_,_,e⟩) <;> cases e

end Cap.Outline

namespace Cap.Plates
variable {U K B R : Type} (A : Plates U K B R) (full : Function.Surjective A.point)

theorem blocksCyclic : (A.subdivision full).Cycles := A.block_cycle

variable [Fintype R]

def stripPlan : Outline (Belt R) (A.subdivision full).Chip A.Label :=
  (A.blocksCyclic full).outline A.walk A.walk_cyclic
    (by rw [A.base_identity]; exact A.mark.injective)
    (fun w => (A.next_belt _).trans
      ((A.marked w).symm.trans (A.low_belt _).symm))

theorem strip_boundary : (A.stripPlan full).base ∘ (A.stripPlan full).wall = A.mark := by
  funext w
  exact (congrArg (A.subdivision full).start
    ((A.blocksCyclic full).border_vertex _)).trans (A.low_belt _)

omit [Fintype R] in
theorem low_multiplicity (v : Belt R) : Few (fun z => A.low z = v) 2 := by
  have a : Few (fun i => i = Sum.inl (A.owner v.1) ∨ i = Sum.inr (A.ground v)) 2 :=
    Few.two _ _ (fun _ h => h)
  apply a.inject A.loc
  · intro z e
    simpa only [e] using A.at_low z
  · intro z w h g e
    exact A.unique_low z w e (h.trans g.symm)

theorem strip_visits (v : Belt R) : Few (fun s => (A.stripPlan full).base s = v) 6 := by
  apply (A.low_multiplicity v).fiber (m:=3) (A.blocksCyclic full).vertex (fun _ g => g)
  intro z
  exact ((A.blocksCyclic full).small z).of_imp (fun _ t => t.2)

end Cap.Plates

namespace Cap.Pins
open Outline
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

def strip : Outline (Low (R:=R)) A.Tile A.WallIndex := A.plates.stripPlan A.visible

omit [Fintype U] [Fintype K] in
theorem strip_order (w : Option A.WallIndex) : A.strip.succ w = A.plates.walk w := rfl

def stripBase : Walls.Base A.strip.perm A.Bottom U :=
  A.plates.bands A.strip A.strip_order

omit [Fintype U] [Fintype K] in
theorem strip_complete : Function.Surjective (A.strip.base ∘ A.strip.wall) := by
  change Function.Surjective ((A.plates.stripPlan A.visible).base ∘ (A.plates.stripPlan A.visible).wall)
  rw [A.plates.strip_boundary]
  exact A.plates.mark.surjective

variable (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3) (order : Ordinary A.WallIndex sel → Bool)
    (chart : Chart A.WallIndex sel)

local notation "usage" => A.strip.shellUses special sel order chart A.stripBase A.tile_count
local notation "adj" => A.strip.shellEdge special sel order chart A.stripBase A.tile_count

theorem strip_incident (v : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel) :
    Few (fun f => usage f v) 28 := by
  let D := A.strip.deck special sel order chart A.tile_count A.stripBase
  have k : Few (fun f => Walls.uses D A.stripBase f v) 28 := by
    cases v with
    | inl x =>
      exact A.strip.short_upper special sel order chart A.stripBase A.tile_count
        (A.plates.strip_visits A.visible) x
    | inr b =>
      apply Few.weaken (n:=0+(2+16)) _ (by decide)
      exact Few.split (Few.none (fun _ e => e)) (Few.split (A.plates.plate_visits b)
        (A.plates.band_visits A.strip A.strip_order b))
  exact k.inject (shellEquiv special sel).symm (fun _ g => g)
    (fun _ _ _ _ e => (shellEquiv special sel).symm.injective e)

theorem strip_generated {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → V3}
    (good : A.strip.Installed special sel order A.stripBase A.tile_count chart p) :
    PolyhedralSphere (A.strip.shellFace special sel order chart A.stripBase A.tile_count p)
      p usage adj := by
  have k := A.plates.plate_flags
  have bottom := (A.plates.feet_count A.strip A.strip_order).trans
    (congrArg (Nat.add (Fintype.card (Option A.WallIndex))) k.symm)
  have total := (congrArg (fun m => m + 1) k).trans A.bottom_count.symm
  have a := A.strip.assembled special sel order chart A.stripBase A.tile_count
    (A.plates.base_circuit A.strip A.strip_order) A.strip_complete
    (A.plates.floor_onto A.strip A.strip_order A.point_onto) total bottom good
  exact sphereFintype a

set_option maxHeartbeats 1000000 in
theorem strip_degree {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → V3}
    (good : A.strip.Installed special sel order A.stripBase A.tile_count chart p)
    (v : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel) :
    Flags.mass (adj v) ≤ 28 := by
  rw [neighbors (A.strip_generated special sel order chart good) v]
  exact Few.mass.mp (A.strip_incident special sel order chart v)

theorem strip_tip {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → V3}
    (good : A.strip.Installed special sel order A.stripBase A.tile_count chart p)
    (d : UnitDisk A.WallIndex sel) : Flags.mass (adj (.inl (.inr (d,none)))) = 28 := by
  apply Nat.le_antisymm (A.strip_degree special sel order chart good _)
  rw [neighbors (A.strip_generated special sel order chart good)]
  let tip : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel := .inl (.inr (d,none))
  let f (i : DiskSection.Index) : {f // usage f tip} := ⟨.inr (d,DiskMap.cap i),by
    rw [A.strip.shell_added special sel order chart A.stripBase A.tile_count]
    exact ⟨DiskMap.tip,rfl,rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val e))).2).2
  exact (Fintype.card_fin 28).symm.le.trans (Fintype.card_le_of_injective _ inj)

def sideLabel : A.WallIndex :=
  ⟨(A.plates.start,0),fun e => (by decide : (0:Fin 4) ≠ 2) (congrArg Prod.snd e)⟩

omit [Fintype U] [Fintype K] in
theorem side_anchor (privateStart : ∀ k, A.pin k ≠ A.plates.start) :
    A.strip.PrivateAnchor A.sideLabel A.stripBase (A.owner A.root) := by
  intro w hw x hx u hu
  have last : A.plates.along A.plates.start = A.plates.root := A.plates.along.apply_symm_apply _
  have ends : x = A.point A.plates.start ∨ x = A.point A.root := by
    change x = A.plates.ground (A.plates.mark w) ∨
      x = A.plates.ground (A.plates.mark (A.strip.succ w)) at hx
    rw [A.strip_order,A.plates.marked] at hx
    rcases hw with rfl|rfl <;> rcases hx with h|h
    · exact .inl h
    · exact .inr (h.trans (congrArg A.plates.point last))
    · exact .inr (h.trans (congrArg A.plates.point last))
    · exact .inr (h.trans (congrArg A.plates.point last))
  obtain ⟨z,rfl,h⟩ := hu
  rcases ends with e|e
  · have g : z = A.plates.start := by
      by_contra n
      obtain ⟨k,⟨_,t⟩|⟨_,t⟩⟩ := A.pair _ _ n (h.trans e) <;> exact privateStart _ t.symm
    exact (congrArg A.owner g).trans
      ((A.stays A.plates.start).symm.trans (congrArg A.owner last))
  · exact congrArg A.owner (A.plates.free z (h.trans e))

end Cap.Pins
end VertexDecision
