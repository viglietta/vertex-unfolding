import VertexDecision.UniversalDistrictBase

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open Awning
open Ten.Opening (Allowed Decorated)
variable {e : Distance.Rail u h Q} {a : ℕ → Branches.Turn} {j : Bool}
    {N w : ℕ} {large : 10^9 ≤ u} {big : 40000 ≤ L}

theorem Window.tile (g : Window D h large big k A) (tr : Routed D M)
    (v : Distance.Block Q) :
    let P := Beam.panel h Q large big
    let T := P.rest (Regular.cell h v) (Regular.passive h v)
    Disjoint (convexHull ℝ (stage D T)) (convexHull ℝ A) := by
  intro P T
  have ready : Ready P.sense L v T := physical large big v
  by_contra bad
  obtain ⟨m,x,y⟩ := Distance.collision (stage_fits ready tr) g.fits bad
  cases v with
  | inl p => cases x.symm.trans y
  | inr v =>
    rcases x with x|x
    · cases x.symm.trans y
    obtain ⟨f,e⟩ := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
    exact bad (tile_safe v ready (g.site v f e))

def terminal (e : Distance.Rail u h Q) (k : Lattice.Parts Q) :=
  ∃ s : LeadsOf u h Q, e = last s ∧ endpiece s = k

theorem Window.rail (g : Window D h large big k A) (tr : Routed D M)
    (ok : Allowed N L a δ) (len : Awning.Short N L) (ht : w ≤ N+3) (e : Distance.Rail u h Q) :
    (convexHull ℝ (layer D Beam.finalSense L e N a b j w) ∩ convexHull ℝ A).Nonempty ↔
      w = N+3 ∧ terminal e k := by
  constructor
  · intro touch
    have bad := fun v => Set.not_nonempty_iff_eq_empty.mpr
      (Set.disjoint_iff_inter_eq_empty.mp v) touch
    obtain ⟨m,x,y⟩ := Distance.collision (layer_fits tr ok.toDecorated len ht) g.fits bad
    cases e with
    | inl p => cases x.symm.trans y
    | inr e =>
      cases e with
      | inl v =>
        rcases x with x|x
        · cases x.symm.trans y
        obtain ⟨f,c⟩ := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
        exact (bad (track_safe v ok.toDecorated len ht (g.site v f c))).elim
      | inr S =>
        rcases x with x|x
        · cases x.symm.trans y
        obtain ⟨f,c⟩ := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
        have same : S.1 = k.1 := by
          by_contra n
          have m : (Wire.onTap S).port.slot = S.1.val.port.slot ∧
              (Wire.onTap S).port.num = S.1.val.port.num := by
            rcases S with ⟨p,j|j⟩ <;> exact ⟨rfl,rfl⟩
          exact (Distance.distinct n).elim (fun t => t (m.1.symm.trans f)) (fun t => t (m.2.symm.trans c))
        have q := g.tail (b:=b) (j:=j) tr.small ok len ht S same
        by_cases a : w = N+3 ∧ endpiece S = k
        · exact ⟨a.1,S,rfl,a.2⟩
        rw [ite_eq_right a] at q
        exact (Set.not_nonempty_iff_eq_empty.mpr q touch).elim
  rintro ⟨rfl,S,rfl,rfl⟩
  rw [g.tail tr.small ok len ht S rfl,ite_eq_left ⟨rfl,rfl⟩]
  exact Set.singleton_nonempty _

end VertexDecision.Universal.District
