import VertexDecision.DiskCore

noncomputable section
namespace VertexDecision.Cap.Blocks.Cycles
open scoped Classical
open Short

variable {Z F V W : Type} {D : Blocks Z F V W} (C : D.Cycles)

theorem close_to_end (z : Z)
    (h : let b := seat (C.size (D.block z)) (C.rank z)
         b ≤ 1 ∨ C.size (D.block z) ≤ b+2) :
    Few (fun s => C.vertex s = z) 2 := by
  have all : Few (fun _ : Fin 2 => True) 2 := by simpa using Few.total (fun _ : Fin 2 => True)
  let b := seat (C.size (D.block z)) (C.rank z)
  have gap (s : Side D.Chip) (e : C.vertex s = z) :
      C.num s.2 ≤ b ∧ b ≤ C.num s.2+2 ∧ C.num s.2+2 < C.size (D.block z) := by
    dsimp [b]
    rw [← e,C.region,C.vertex_rank]
    exact ⟨(near (C.good s.2) s.1).1,(near (C.good s.2) s.1).2,C.good _⟩
  apply all.inject (fun s => ⟨C.num s.2%2,Nat.mod_lt _ (by decide)⟩) (fun _ _ => trivial)
  intro s t p q u
  have a := gap _ p
  have d := gap _ q
  have r := congrArg Fin.val u
  change C.num s.2%2 = C.num t.2%2 at r
  have e := p.trans q.symm
  have g := (C.region s).symm.trans ((congrArg D.block e).trans (C.region t))
  change b ≤ 1 ∨ C.size (D.block z) ≤ b+2 at h
  have m := C.chip_unique g (by omega)
  rcases s with ⟨i,s⟩
  rcases t with ⟨j,t⟩
  change s=t at m
  subst t
  exact Prod.ext (C.corner_inj _ (congrArg D.start e)) rfl

end VertexDecision.Cap.Blocks.Cycles

namespace VertexDecision.Cap.Plates
open scoped Classical
variable {U K B R : Type} (A : Plates U K B R) [Fintype R] (full : Function.Surjective A.point)

local notation "D" => A.subdivision full
local notation "C" => A.blocksCyclic full

theorem ground_seed (b : B) : ∃ x : R, (D).seed (.inr b) = (x,1) := by
  change ∃ x, A.primary full (.inr b) = (x,1)
  rw [primary,dite_eq_left (A.probe_hits full (.inr b))]
  exact ⟨_,rfl⟩

theorem ground_rank (b : B) (z : Token R) (e : (D).block z = .inr b) :
    (z.2 = 1 → (C).rank z = 0 ∨ (C).rank z = 4) ∧
    (z.2 = 5 → (C).rank z = 3 ∨ (C).rank z = 7) := by
  obtain ⟨x,s⟩ := A.ground_seed full b
  have back : (D).atRank (.inr b) 8 = (D).seed (.inr b) := by
    rw [Blocks.atRank,s]
    exact Prod.ext (A.twin_twin x) rfl
  have hi : (C).size (.inr b) ≤ 8 := by
    by_contra! n
    have p := (C).index n
    rw [back,((C).zero_iff _).mpr ((D).hub_seed _).symm] at p
    contradiction
  have a := (C).arrive z
  have r := (C).before z
  rw [e,Blocks.atRank,s] at a
  rw [e] at r
  have cases' : (C).rank z = 0 ∨ (C).rank z = 1 ∨ (C).rank z = 2 ∨ (C).rank z = 3 ∨
      (C).rank z = 4 ∨ (C).rank z = 5 ∨ (C).rank z = 6 ∨ (C).rank z = 7 := by omega
  rcases cases' with k|k|k|k|k|k|k|k <;>
    rw [k] at a ⊢ <;> rw [← a] <;> exact of_decide_eq_true rfl

theorem ground_size (b : B) : (C).size (.inr b) = 4 ∨ (C).size (.inr b) = 8 := by
  have e := A.ground_rank full b ((D).next.symm ((D).seed (.inr b)))
    (by rw [(D).before,(D).inside])
  obtain ⟨x,s⟩ := A.ground_seed full b
  have t := e.2 (by rw [s]; rfl)
  unfold Blocks.Cycles.size
  omega

theorem ground_two (z : Token R) (b : B) (e : A.loc z = .inr b)
    (early : (A.low z).2.val < 2) :
    Few (fun s => (C).vertex s = z) 2 := by
  have u : z.2 = 1 ∨ z.2 = 5 := by
    rcases z with ⟨x,i⟩
    rcases kinds i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [loc,low] at e early ⊢
  have h := A.ground_rank full b z e
  have k := A.ground_size full b
  apply (C).close_to_end
  change (D).block z = .inr b at e
  rw [e]
  rcases u with u|u
  · rcases h.1 u with p|p <;> rcases k with q|q <;> rw [q,p] <;> decide
  · rcases h.2 u with p|p <;> rcases k with q|q <;> rw [q,p] <;> decide

theorem strip_five (v : Belt R) : Few (fun s => (A.stripPlan full).base s = v) 5 := by
  by_cases late : 2 ≤ v.2.val
  · exact (A.strip_late full v late).weaken (by decide)
  let hit (u : U ⊕ B) (s : Side (D).Chip) :=
    A.low ((C).vertex s) = v ∧ A.loc ((C).vertex s) = u
  have unique (u : U ⊕ B) (s t) (a : hit u s) (b : hit u t) :
      (C).vertex s = (C).vertex t :=
    A.unique_low _ _ (a.2.trans b.2.symm) (a.1.trans b.1.symm)
  have plate : Few (hit (.inl (A.owner v.1))) 3 := by
    by_cases h : ∃ s, hit (.inl (A.owner v.1)) s
    · obtain ⟨s,p⟩ := h
      exact ((C).small ((C).vertex s)).of_imp (fun t q => unique _ t s q p)
    exact (Few.none (fun t q => h ⟨t,q⟩)).weaken (by decide)
  have lower : Few (hit (.inr (A.ground v))) 2 := by
    by_cases h : ∃ s, hit (.inr (A.ground v)) s
    · obtain ⟨s,p⟩ := h
      have g := A.ground_two full ((C).vertex s) _ p.2 (by rw [p.1]; omega)
      exact g.of_imp (fun t q => unique _ t s q p)
    exact (Few.none (fun t q => h ⟨t,q⟩)).weaken (by decide)
  apply (plate.either lower).of_imp
  intro s p
  change A.low ((C).vertex s) = v at p
  have h := A.at_low ((C).vertex s)
  rw [p] at h
  exact h.imp (fun u => ⟨p,u⟩) (fun u => ⟨p,u⟩)

end VertexDecision.Cap.Plates

namespace VertexDecision.Cap.Outline
open Patch
open scoped Classical
set_option synthInstance.maxSize 8192

variable {V T P : Type} [Fintype P] {r : T} (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)

theorem low_five (v : V) (val : Few (fun s => L.base s = v) 5)
    (w : P) (eq : L.base (L.wall (some w)) = v) :
    Few (fun f => L.holds special sel order f (.inl v)) 21 := by
  let j : Join r P := .inr w
  let a := chosen sel j
  have h : L.uses special a (.inl v) := by
    change (L.roof special (.inr (.inr (0,false,w)))).has _
    rw [L.roof_start,eq]
    exact .inr (.inr rfl)
  have u : Few (fun i => L.uses special i (.inl v) ∧ i ≠ a) 10 := by
    obtain ⟨s,b,m⟩ := L.low_count special v val
    refine ⟨s.erase a,?_,fun i k => Finset.mem_erase.mpr ⟨k.2,m _ k.1⟩⟩
    rw [Finset.card_erase_of_mem (m _ h)]
    omega
  have rest : Few (fun f => L.holds special sel order f (.inl v) ∧ source sel f ≠ a) 20 := by
    apply u.fiber (m:=2) (source sel)
      (fun _ k => ⟨L.project special sel order (x:=.inl v) k.1,k.2⟩)
    intro i
    exact (L.few_at_source special sel order (.inl v) i).of_imp (fun _ t => ⟨t.1.1,t.2⟩)
  have one : Few (fun f => source sel f = a) 1 :=
    Few.one (fun _ _ b c => (source_intact sel (j:=j) b).trans (source_intact sel c).symm)
  apply (rest.either one).of_imp
  intro f t
  by_cases q : source sel f = a
  · exact .inr q
  exact .inl ⟨t,q⟩

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins
open Outline
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)

local notation "usage" => A.strip.shellUses special sel order chart A.stripBase A.tile_count
local notation "adj" => A.strip.shellEdge special sel order chart A.stripBase A.tile_count

omit [Fintype U] [Fintype K] in
theorem strip_low_roof21 (v : Low (R:=R)) :
    Few (fun f => A.strip.holds special sel order f (.inl v)) 21 := by
  by_cases e : v = A.plates.key
  · subst v
    exact (A.strip.low_short special sel order _
      (A.plates.strip_late A.visible A.plates.key (by exact le_rfl))).weaken (by decide)
  have eq := congrFun (A.plates.strip_boundary A.visible) (some ⟨v,e⟩)
  exact A.strip.low_five special sel order v (A.plates.strip_five A.visible v) ⟨v,e⟩ eq

theorem strip_low_incident23 (v : Low (R:=R)) :
    Few (fun f => usage f (.inl (.inl (.inl v)))) 23 :=
  A.strip_low_total special sel order chart v (A.strip_low_roof21 special sel order v)

theorem strip_core_low23 (v : Low (R:=R)) :
    Few (fun f => usage (.inl f) (.inl (.inl (.inl v)))) 23 :=
  (A.strip_low_incident23 special sel order chart v).inject Sum.inl (fun _ g => g)
    (fun _ _ _ _ e => Sum.inl.inj e)

theorem strip_core_low26 (v : Low (R:=R)) :
    Few (fun f => usage (.inl f) (.inl (.inl (.inl v)))) 26 :=
  (A.strip_core_low23 special sel order chart v).weaken (by decide)

theorem strip_low_degree23 {p : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel → Flare.V3}
    (good : A.strip.Installed special sel order A.stripBase A.tile_count chart p)
    (v : Low (R:=R)) :
    Flags.mass (adj (.inl (.inl (.inl v)))) ≤ 23 := by
  rw [neighbors (A.strip_generated special sel order chart good)]
  exact Few.mass.mp (A.strip_low_incident23 special sel order chart v)

end VertexDecision.Cap.Pins
