import VertexDecision.UniversalCanopyRows

noncomputable section
namespace VertexDecision.Universal.Canopy
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet Frame route)
open VertexDecision.Universal.Lattice (unit read rate)
open Distance (Block Rail Box FramePin Bounded Routed)
open Ten.World (Pose)
open Branches Ten.Opening
open Awning (carry layer Short Far chart)
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q} {x y : XY}
    {i k : Sheet u h Q} {sense : Sheet u h Q → Bool} {S : TileTime.Stations L sense}
    {big : 40000 ≤ L} {large : 10^9 ≤ u} {s δ ε : ℝ} {D : Design Q s}
    {p q : Frame u h Q} {M : Sheet u h Q → Motion} {A B : Set V2}
    {b j b' j' : Bool} {d l l' : ℕ} {a : ℕ → Turn}


open VertexDecision.Universal.Lattice (endpiece Address LeadsOf StationPart)
open TileTime (stations preset)
variable {E : Design Q (rate u)} {z : Lattice.Parts Q} {t : LeadsOf u h Q}

theorem tile_close (tr : Routed D M) (v : Distance.Block Q) :
    Distance.Close M (Regular.cell h v) (face D big S (Block.face u h v)) := by
  refine Awning.around _ ?_ ((tr.frame.tiles tr.small v).mono (by norm_num))
    ((tile_bound tr.small _).mono (by norm_num))
  rw [Distance.sheetArea,Block.stock]
  have k : ∃ x, x ∈ Trunk.tile u (Block.cell v) (Block.dirs u h v) := by
    unfold Trunk.tile
    dsimp only
    split
    next e =>
      have a : 0 < (Trunk.tips u (Block.cell v) (Block.dirs u h v)).length := by omega
      exact ⟨_,List.getElem_mem a⟩
    exact ⟨_,List.mem_append_right _ (List.Mem.head _)⟩
  obtain ⟨x,z⟩ := k
  exact ⟨_,_,⟨x,z,rfl⟩,rfl⟩

theorem tile_safe (t : Wire.Site Q) (receiver : Awning.within_site D t B) :
    Disjoint (convexHull ℝ (face D big S (Block.face u h (.inr t)))) (convexHull ℝ B) := by
  refine Awning.corridor (w:=t.1.port) (r:=7/8) (A:=marks big S (Regular.cell h (.inr t)))
    ?_ ?_ (Mouth.path t.1.kind t.1.left t.2).1 receiver
  · have f (p : Pt) : realPt (p+p) = Trace.center p := by
      ext <;> simp [realPt,Trace.center] <;> ring
    rw [f]
    exact size big S _
  norm_num

theorem block_clear (g : District.Window E h large big z A) (tr : Routed E M)
    (v : Distance.Block Q) :
    Disjoint (convexHull ℝ (face E big S (Block.face u h v))) (convexHull ℝ A) := by
  by_contra bad
  obtain ⟨m,x,y⟩ := Distance.collision (tr.fits (tile_close tr v)) g.fits bad
  cases v with
  | inl p => cases x.symm.trans y
  | inr v =>
    rcases x with x|x
    · cases x.symm.trans y
    obtain ⟨f,e⟩ := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
    exact bad (tile_safe v (g.site v f e))

theorem tail_eq (t : LeadsOf u h Q) :
    layer D preset L (Awning.last t) d a b j l =
      layer D Beam.finalSense L (Awning.last t) d a b j l := by
  rfl

theorem touches (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L) (ht : l ≤ d+3) (e : Rail u h Q) :
    (convexHull ℝ (layer E preset L e d a b j l) ∩ convexHull ℝ A).Nonempty ↔
      l = d+3 ∧ District.terminal e z := by
  rcases e with e|v|t
  · constructor
    · intro touch
      have bad := fun v => Set.not_nonempty_iff_eq_empty.mpr
        (Set.disjoint_iff_inter_eq_empty.mp v) touch
      obtain ⟨_,x,y⟩ := Distance.collision (Awning.layer_fits tr ok.toDecorated len ht) g.fits bad
      cases x.symm.trans y
    rintro ⟨_,_,t,_⟩
    cases t
  · constructor
    · intro touch
      have bad := fun v => Set.not_nonempty_iff_eq_empty.mpr
        (Set.disjoint_iff_inter_eq_empty.mp v) touch
      obtain ⟨_,x,y⟩ := Distance.collision (Awning.layer_fits tr ok.toDecorated len ht) g.fits bad
      rcases x with x|x
      · cases x.symm.trans y
      obtain ⟨f,c⟩ := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
      exact (bad (Awning.track_safe v ok.toDecorated len ht (g.site v f c))).elim
    rintro ⟨_,_,t,_⟩
    cases t
  exact g.rail tr ok len ht (Awning.last t)

theorem strip_clear (g : District.Window E h large big z A) (tr : Routed E M)
    (ok : Allowed d L a δ) (len : Awning.Short d L) (r : Row u h Q d) :
    Disjoint (convexHull ℝ (strip E preset L a r)) (convexHull ℝ A) := by
  rw [Set.disjoint_iff_inter_eq_empty,← Set.not_nonempty_iff_eq_empty,strip,
    touches g tr ok len (le_of_lt r.2.2.2.isLt)]
  exact fun c => (ne_of_lt r.2.2.2.isLt c.1)

end VertexDecision.Universal.Canopy
