import VertexDecision.DiskKit
import VertexDecision.DiskRestriction

noncomputable section
namespace VertexDecision.DiskSection

open Flare Branches Cap Cap.Links
open scoped Classical

variable {U D E : Type}

def Starting (s : E) (walls : Shell.Core U E → V3 → Prop)
    (pin : End E → V3) (t M : ℝ) : Prop :=
  ∃ d : Development (initial walls s), d.connected ∧
    Cell.Almost (points d) (d.place (.inr false) (pin (s,false)))
      (d.place (.inr true) (pin (s,true))) (DiskArms.tilt M) ∧
    ∀ i x, initial walls s i x →
      sq2 (d.place i x-d.place (.inr true) (pin (s,true))) ≤ (DiskArms.scale t/2)^2

end VertexDecision.DiskSection

namespace VertexDecision.Cap.Outline
open Flare DiskSection Links
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
variable (pos : CoreV V P B sel → V3)
variable (slotEnd : Bool → P → Fin 3) (which : Ordinary P sel → Row → Bool → Bool)
variable (G : Links T (Nonroot r))

def pin (u : End (SurfaceE P sel)) :=
  let a := L.assigned special slotEnd sel order which u.1 u.2
  rimPos sel pos a.2 a.1

def splitEdge : SurfaceE P sel := along (second special)

omit [Fintype P] [Fintype T] in
theorem allocate (hit : L.Hits G sel) :
    ∃ seats : Seats (L.structureGraph special G sel order),
      seats.point (rimPos sel pos) = L.pin special sel order pos slotEnd which := by
  obtain ⟨num,inj,ends⟩ := L.seat_plan special slotEnd sel order which G hit
  let a (q : End (SurfaceE P sel)) := L.assigned special slotEnd sel order which q.1 q.2
  let H := L.structureGraph special G sel order
  have eq (u) : (a u).2 = H.port u := by
    rcases u with ⟨e,_|_⟩
    · exact (ends e).1
    · exact (ends e).2
  let seats : Seats H := {
    atRim := fun u => (a u).1
    num := num
    unique := by
      intro u v h
      obtain ⟨p,r⟩ := Prod.mk.inj h
      obtain ⟨l,n⟩ := Prod.mk.inj r
      exact inj (Prod.ext (Prod.ext l ((eq u).trans (p.trans (eq v).symm))) n)
  }
  refine ⟨seats,?_⟩
  funext u
  change rimPos sel pos (H.port u) (a u).1 = rimPos sel pos (a u).2 (a u).1
  rw [eq]

local notation "Core" => L.coreFace special sel order C count pos
local notation "Cut" => splitEdge special sel
local notation "Pins" => L.pin special sel order pos slotEnd which

theorem first_entry (chosen : slotEnd false special ≠ 1) :
    Core Shell.firstWall (Pins (Cut,false)) := by
  refine ⟨socket sel (along (first special)) (slotEnd false special),?_,rfl⟩
  unfold coreUses shellUses
  rw [left_wall]
  exact (L.top_slot special sel (some special) false special _).mpr ⟨rfl,chosen⟩

theorem last_entry (chosen : slotEnd true special ≠ 1) :
    Core (Shell.filler Cut) (Pins (Cut,true)) := by
  refine ⟨socket sel (along (second special)) (slotEnd true special),?_,rfl⟩
  unfold coreUses shellUses splitEdge
  rw [right_wall]
  exact (L.top_slot special sel none true special _).mpr ⟨by simp [host],chosen⟩

variable [Fintype U]

structure Parameters (M q t δ : ℝ) (K : Subfield ℝ) (rank : UnitDisk P sel → ℝ) : Prop where
  core : L.CoreGeometry special sel order C count pos
  space : Spacing M q Core (rimPos sel pos) rank
  clear : Shell.Clear M δ Core (rimPos sel pos) Cut
  far : 2*M*Shell.range U (SurfaceE P sel) δ ≤ t
  supports : ∀ e, e ≠ Cut → CopyAt (DiskArms.tilt M) (Core (Shell.filler e))
    (Pins (e,false)) (Pins (e,true))
  ends : ∀ a, slotEnd a special ≠ 1
  spans : G.Connected
  hits : L.Hits G sel
  scale : M ∈ K
  many : q ∈ K
  ranks : ∀ d, rank d ∈ K
  height : t ∈ K
  positions : ∀ x, Over K (pos x)

variable {M q t δ : ℝ} {K : Subfield ℝ} {rank : UnitDisk P sel → ℝ}
variable {L special sel order C count pos slotEnd which G}

theorem Parameters.construct (p : L.Parameters special sel order C count pos slotEnd which G
    M q t δ K rank) :
    ∃ b : Batch (UnitDisk P sel),
      b.Valid M q Core (rimPos sel pos) rank ∧ (∀ d, b.t d = t) ∧
      (∀ x, Over K (install sel pos b x)) ∧
      L.Installed special sel order C count b.sort (install sel pos b) ∧
      (Function.Injective (L.shellFace special sel order b.sort C count (install sel pos b)) →
        Starting Cut Core Pins t M →
        ∃ d : Development (L.shellFace special sel order b.sort C count (install sel pos b)),
          d.connected) := by
  have frame := p.core.frame
  have one : 1 ≤ Fintype.card (Shell.Core U (SurfaceE P sel)) := by
    let _ : Nonempty (Shell.Core U (SurfaceE P sel)) := ⟨Shell.firstWall⟩
    exact Fintype.card_pos
  let B := Shell.range U (SurfaceE P sel) δ
  have large : δ ≤ B := by
    have a : (1:ℝ) ≤ Fintype.card (Shell.Core U (SurfaceE P sel)) := by exact_mod_cast one
    unfold B Shell.range
    linarith only [mul_le_mul_of_nonneg_right a p.clear.positive.le,p.clear.positive]
  have bp := p.clear.positive.trans_le large
  have mp : 0 < M := by linarith only [p.space.big]
  have tp : 0 < t := lt_of_lt_of_le (by positivity : 0 < 2*M*B) p.far
  obtain ⟨σ,c,e⟩ := p.space.field frame p.scale p.many p.ranks (fun _ _ => p.positions _)
  have tips (d) : ∃ W, (c d).Allowed q t W := by
    obtain ⟨_,_,W,_,good⟩ := ((c d).choices (e d).1.valid tp).high 0
    exact ⟨W,good⟩
  choose W ok using tips
  let b : Batch (UnitDisk P sel) := ⟨σ,c,fun _ => t,W⟩
  have valid : b.Valid M q Core (rimPos sel pos) rank :=
    ⟨p.space,fun d => (e d).1,fun _ => tp,ok⟩
  obtain ⟨r,eq⟩ := L.allocate special sel order pos slotEnd which G p.hits
  have supports : r.supports Core (rimPos sel pos) Cut M := by
    unfold Seats.supports
    rw [eq]
    exact p.supports
  have data : Kit M q t K Core (rimPos sel pos) rank b r Cut :=
    ⟨exact_tree _ _ _ _ p.spans,valid,fun d => (e d).2,p.many,fun _ => rfl,
      Batch.lateral valid frame bp (fun f x y a u => (p.clear.small f x y a u).trans
        (pow_le_pow_left₀ p.clear.positive.le large 2)) (fun _ => rfl) p.far,supports⟩
  have first : Core Shell.firstWall (r.point (rimPos sel pos) (Cut,false)) := by
    rw [eq]
    exact L.first_entry special sel order C count pos slotEnd which (p.ends false)
  have last : Core (Shell.filler Cut) (r.point (rimPos sel pos) (Cut,true)) := by
    rw [eq]
    exact L.last_entry special sel order C count pos slotEnd which (p.ends true)
  obtain ⟨v,field,test,build⟩ := data.grow card_edge first last
  let z := ({b with W := v} : Batch (UnitDisk P sel))
  refine ⟨z,test,fun _ => rfl,installed_over z p.positions (fun d => (e d).2) (fun _ => p.height) field,
    install_correct p.core test,?_⟩
  rw [install_faces test,← eq]
  exact build

theorem Parameters.extract {K' R : Type}
    (p : L.Parameters special sel order C count pos slotEnd which G M q t δ K rank)
    {b : Batch (UnitDisk P sel)}
    (h : b.Valid M q Core (rimPos sel pos) rank) (height : ∀ x, b.t x = t)
    (A : Plates U K' B R) (eq : C.plate = A.uses)
    (root : U) (anchor : L.PrivateAnchor special C root)
    (dev : Development (L.shellFace special sel order b.sort C count (install sel pos b)))
    (conn : dev.connected) :
    ∃ d : Development (FaceOn (outlineFloor pos) A.uses), d.connected ∧
      ∀ k, d.place (A.graph.left k) (outlineFloor pos (A.point (A.left k))) =
        d.place (A.graph.right k) (outlineFloor pos (A.point (A.left k))) := by
  have far (x) : 2*M*Shell.range U (SurfaceE P sel) δ ≤ b.t x := by
    rw [height]
    exact p.far
  exact p.core.extract h G p.spans A eq root anchor p.clear far dev conn

end VertexDecision.Cap.Outline
