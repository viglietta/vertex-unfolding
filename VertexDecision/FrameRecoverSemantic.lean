import VertexDecision.FrameRecoverAnchor

namespace VertexDecision.FrameRecover
open Flare Variants ContactOptions PolicyPrint

section
variable {F V : Type} [Fintype V] [Fintype F] {u : F → V → Prop} {a : V → V → Prop}
    {d e : Frame F V} {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
    {r : Dart F V} {base : V → F}
    (c : Anchored u a r base d) (g : Anchored u a r base e)

include h c g

theorem same_up {z : F → V3 → V2} (rigid : ∀ f, Direction.Rigid (s f) (z f))
    (t : Up d (fun f => z f ∘ p)) : Up e (fun f => z f ∘ p) := by
  obtain ⟨D,m,q⟩ := c.choose
  obtain ⟨E,n,w⟩ := g.choose
  have ok := (Faithful.positive h m rigid).mp t
  apply (Faithful.positive h n rigid).mpr
  intro f i j x ij fi fj fx xi xj
  exact (orientations h c.start (D:=D) (E:=E) (iff_of_true q w) ij fi fj).symm.trans
    (ok _ _ _ _ ij fi fj fx xi xj)

theorem transfer (fs : Index F) (policy : Policy) (z : Development s)
    (t : Accept policy d u (placed p u (h.corners ▸ z))) :
    Accept policy e u (placed p u (h.corners ▸ z)) := by
  obtain rfl := h.corners.symm
  obtain ⟨⟨j,m,up,surface,fan,plane⟩,rules⟩ := t
  have ray_eq {f v} (fv : u f v) : ray d (placed p u z) v f = ray e (placed p u z) v f := by
    unfold ray
    rw [same_ports h c g fv]
  refine ⟨⟨j,m,fun k => same_up h c g z.rigid (up k),?_,?_,?_⟩,rules⟩
  · intro k v i l w y il lw wy iw ly
    obtain ⟨iv,wv,_⟩ := m.matchAt _ _ _ iw
    obtain ⟨lv,yv,_⟩ := m.matchAt _ _ _ ly
    rw [← same_rank h c g fs iv,← same_rank h c g fs lv] at il
    rw [← same_rank h c g fs lv,← same_rank h c g fs wv] at lw
    rw [← same_rank h c g fs wv,← same_rank h c g fs yv] at wy
    exact surface k _ _ _ _ _ il lw wy iw ly
  · intro k v i l w il lw il' iw
    obtain ⟨iv,wv,_⟩ := m.matchAt _ _ _ iw
    obtain ⟨_,lv,_⟩ := m.matchAt _ _ _ il'
    rw [← same_rank h c g fs iv,← same_rank h c g fs lv] at il
    rw [← same_rank h c g fs lv,← same_rank h c g fs wv] at lw
    rw [← ray_eq iv,← ray_eq lv,← ray_eq wv]
    exact fan k _ _ _ _ il lw il' iw
  intro k v x i l w y il iw iy lw ly wy iw' ly' eq p₁ p₂
  obtain ⟨iv,wv,_⟩ := m.matchAt _ _ _ iw'
  obtain ⟨lx,yx,_⟩ := m.matchAt _ _ _ ly'
  rw [← ray_eq iv,← ray_eq lx,← ray_eq wv] at p₁
  rw [← ray_eq iv,← ray_eq wv,← ray_eq yx] at p₂
  exact plane k _ _ _ _ _ _ il iw iy lw ly wy iw' ly' eq p₁ p₂

theorem consistent (fs : Index F) (policy : Policy) :
    Unfolds policy d p u ↔ Unfolds policy e p u := by
  obtain rfl := h.corners.symm
  exact exists_congr fun z => and_congr_right' ⟨transfer h c g fs policy z,transfer h g c fs policy z⟩

end

attribute [local instance] incidence edges

def intrinsic (t : Table) (p : Policy) :=
  ∃ (h : 0 < t.rows.length ∧ 0 < t.coordinates.length) (d : InputFrame t),
    Anchored t.includes (Rim.byRows t.includes)
      (start (labels h.1) (labels h.2) t.includes (Rim.byRows t.includes))
      (fun v => (labels h.1).pick (fun f => t.includes f v)) d ∧ answer t d p

theorem independence (t : Table) (v : t.valid) (p : Policy) :
    (∃ d, recover t = some d ∧ answer t d p) ↔ intrinsic t p := by
  have ⟨P,q,_⟩ := v
  obtain ⟨h,_⟩ := q.read_ok
  have M := table_sphere t v
  have k := anchored (labels h.1) (labels h.2) t.includes (Rim.byRows t.includes) M
  rw [recover,dite_eq_left h,compute_eq]
  constructor
  · rintro ⟨d,eq,w⟩
    obtain rfl := Option.some.inj eq
    exact ⟨h,_,k,w⟩
  rintro ⟨_,d,g,w⟩
  exact ⟨_,rfl,(consistent M g k (labels h.1) p).mp w⟩

theorem reduction {x : Binary.Word} (v : Binary.valid x) (p : Policy) :
    Binary.parse (FrameRecover.print x p) = program x p ∧
    (FrameRecover.print x p).length ≤ outputBound x.length ∧
    (Binary.sat (FrameRecover.print x p) ↔ intrinsic (Binary.surface x) p) := by
  obtain ⟨a,b,c⟩ := membership v p
  exact ⟨a,b,c.trans (independence _ (surface_valid v) p)⟩

end VertexDecision.FrameRecover
