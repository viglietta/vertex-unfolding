import VertexDecision.OpensWitness
import VertexDecision.DiskCost

noncomputable section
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


local notation "Core" => L.coreFace special sel order C count pos
local notation "Cut" => splitEdge special sel
local notation "Pins" => L.pin special sel order pos slotEnd which

variable [Fintype U]
variable {M q t δ : ℝ} {n : ℕ} {rank : UnitDisk P sel → ℝ}
variable {L special sel order C count pos slotEnd which G}

set_option maxHeartbeats 1000000 in
theorem Parameters.construct_sized_ordered (p : L.Parameters special sel order C count pos slotEnd which G
    M q t δ rationals rank) (price : Prices n pos M q t rank) :
    ∃ b : Batch (UnitDisk P sel),
      b.Valid M q Core (rimPos sel pos) rank ∧ (∀ d, b.t d = t) ∧
      (∀ x, SmallRat3 (diskBits n (Nat.card (UnitDisk P sel))) (install sel pos b x)) ∧
      L.Installed special sel order C count b.sort (install sel pos b) ∧
      (∀ ρ : Seats.Reading U (SurfaceE P sel) (UnitDisk P sel), Seats.CutRanks b ρ →
        Function.Injective (b.faces Core) → Starting Cut Core Pins t M →
        Arranged (L:=L) (special:=special) (order:=order) (C:=C) (count:=count)
          (pos:=pos) (slotEnd:=slotEnd) (which:=which) (G:=G) b ρ) := by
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
  obtain ⟨σ,c,e⟩ := p.space.priced frame price.scale price.many price.ranks
    (fun _ _ => price.positions _)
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
  have data : Kit M q t rationals Core (rimPos sel pos) rank b r Cut :=
    ⟨exact_tree _ _ _ _ p.spans,valid,fun d => (e d).2.defined,p.many,fun _ => rfl,
      Batch.lateral valid frame bp (fun f x y a u => (p.clear.small f x y a u).trans
        (pow_le_pow_left₀ p.clear.positive.le large 2)) (fun _ => rfl) p.far,supports⟩
  have first : Core Shell.firstWall (r.point (rimPos sel pos) (Cut,false)) := by
    rw [eq]
    exact L.first_entry special sel order C count pos slotEnd which (p.ends false)
  have last : Core (Shell.filler Cut) (r.point (rimPos sel pos) (Cut,true)) := by
    rw [eq]
    exact L.last_entry special sel order C count pos slotEnd which (p.ends true)
  have hw (e) (x) (h : Core (Shell.filler e) x) : SmallRat3 n x := by
    obtain ⟨u,_,rfl⟩ := h
    exact price.positions _
  obtain ⟨v,plan,cost⟩ := data.schedule (fun d => (e d).2) price.many price.height hw
  obtain ⟨_,test,_⟩ := data.grow_at card_edge first last plan
  let z := ({b with W := v} : Batch (UnitDisk P sel))
  refine ⟨z,test,fun _ => rfl,?_,install_correct p.core test,?_⟩
  · rw [Nat.card_eq_fintype_card]
    rintro ((x|⟨d,_|i⟩)|y)
    · exact (price.positions _).mono (by unfold diskBits; omega)
    · exact cost d
    · exact ((e d).2.point price.height i).mono (by unfold armBits diskBits; omega)
    · exact (price.positions _).mono (by unfold diskBits; omega)
  have final : Kit M q t rationals Core (rimPos sel pos) rank z r Cut :=
    ⟨data.tree,test,data.charts,data.field,data.same,Batch.lateral test frame bp
      (fun f x y a u => (p.clear.small f x y a u).trans
        (pow_le_pow_left₀ p.clear.positive.le large 2)) (fun _ => rfl) p.far,data.supports⟩
  intro ρ cut inj start
  rw [← eq] at start
  obtain ⟨d,conn,sp,diam⟩ := start
  obtain ⟨x,y,_,loc,nested,kept⟩ :=
    final.grow_ranked card_edge first last plan inj ρ cut d conn sp diam
  exact ⟨x,d,y,loc.trans eq,nested,conn,kept⟩

end VertexDecision.Cap.Outline
