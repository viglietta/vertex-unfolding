import VertexDecision.FrameRecoverCorners

namespace VertexDecision.FrameRecover
open Flare Relation Variants

variable {F V : Type} {u : F → V → Prop} {a : V → V → Prop}

structure Ordered (u : F → V → Prop) (d : Frame F V) : Prop where
  first : ∀ v, ∃ f, u f v ∧ d.around v f = 0
  unique : ∀ {v f g}, u f v → u g v → d.around v f = d.around v g → f = g
  advance : ∀ {v f g}, f ≠ g → u f v → u g v → u g (d.nextTo f v).2 →
    d.around v g = 0 ∨ d.around v g = d.around v f + 1

structure Faithful (D : Direction u a) (d : Frame F V) : Prop where
  ports : Ports D d.nextTo
  triple : ∀ f, u f (d.triple f).1 ∧ (d.triple f).2 = d.nextTo f (d.triple f).1
  order : Ordered u d

section
variable {D : Direction u a} {b : Pair F V} (c : Ports D b)
    (fs : Index F) [DecidableEq F] [∀ f i, Decidable (u f i)]
    [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)
include c h

theorem full_orbit {v : V} {r f : F} (rv : u r v) (fv : u f v) :
    Reached (rotate fs u b v) r f := by
  let hit := Reached (rotate fs u b v) r
  have move {g k : F} {w : V} (gv : u g v) (gw : u g w) (kv : u k v) (kw : u k w)
      (vw : a v w) (q : hit g) : hit k := by
    by_cases n : g = k
    · exact n ▸ q
    by_cases fw : D.forward g v w
    · have bk := (D.opposite n vw gv gw kv kw).mp fw
      have eq := across_eq c fs h (Ne.symm n) vw kv kw gv gw bk
      apply Reached.backward (one_predecessor c fs h v)
      rw [eq]
      exact q
    rw [← across_eq c fs h n vw gv gw kv kw fw]
    exact Reached.forward q
  let ok : F ⊕ V → Prop := Sum.elim hit (fun w => ∀ g, u g v → u g w → hit g)
  have walk (x : F ⊕ V) (path : ReflTransGen (linkEdges u a v) (.inl r) x) : ok x := by
    induction path with
    | refl => exact ⟨0,rfl⟩
    | @tail y z _ e ih =>
      cases y <;> cases z
      · exact False.elim e
      · exact fun g gv gw => move e.1 e.2.2 gv gw e.2.1 ih
      · exact ih _ e.1 e.2.2
      · exact False.elim e
  exact walk (.inl f) (h.links v (.inl r) (.inl f) rv fv)

omit c h in
def assemble (fs : Index F) (vs : Index V) (u : F → V → Prop)
    [∀ f i, Decidable (u f i)] (b : Pair F V) : Frame F V where
  nextTo := b
  triple f := let v := vs.pick (u f); (v,b f v)
  around v := number fs (rotate fs u b v) (fs.pick (fun f => u f v))

theorem assembled (vs : Index V) : Faithful D (assemble fs vs u b) := by
  have base (v : V) := fs.picked (fun f => u f v) (h.surface v)
  refine ⟨c,fun f => ⟨vs.picked (u f) (h.occupied f),rfl⟩,⟨?_,?_,?_⟩⟩
  · intro v
    have r := base v
    have m := (number_spec fs (one_predecessor c fs h v) (full_orbit c fs h r r)).2.2 0 rfl
    exact ⟨_,r,Nat.eq_zero_of_le_zero m⟩
  · intro v f g fv gv eq
    have i := one_predecessor c fs h v
    have t := (number_spec fs i (full_orbit c fs h (base v) fv)).2.1
    have w := (number_spec fs i (full_orbit c fs h (base v) gv)).2.1
    dsimp only [assemble] at eq
    rw [eq] at t
    exact t.symm.trans w
  intro v f g n fv gv gi
  obtain ⟨vi,fi,k⟩ := c.incoming fv
  have eq := across_eq c fs h n vi fv fi gv gi k
  rw [← eq]
  exact number_next fs (one_predecessor c fs h v) (full_orbit c fs h (base v) fv)

end

section

variable (fs : Index F) (vs : Index V) (u : F → V → Prop) (a : V → V → Prop)
    [∀ f i, Decidable (u f i)] [DecidableRel a] [DecidableEq F] [DecidableEq V]

def make : Frame F V :=
  assemble fs vs u (corners vs u a (signs fs vs u a))

theorem make_correct [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) : ∃ D : Direction u a, Faithful D (make fs vs u a) := by
  obtain ⟨D,w⟩ := signs_correct fs vs u a h
  exact ⟨D,assembled (ports_correct vs u a _ D w h.twoSides) fs h vs⟩

end

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a) {d : Frame F V} {D : Direction u a}
    (c : Faithful D d)

include h c

theorem Faithful.sides {f : F} {v : V} (fv : u f v) :
    (d.nextTo f v).1 ≠ (d.nextTo f v).2 ∧
    ∀ w, a v w ∧ u f w ↔ w = (d.nextTo f v).1 ∨ w = (d.nextTo f v).2 := by
  obtain ⟨vi,fi,_⟩ := c.ports.out fv
  obtain ⟨vj,fj,_⟩ := c.ports.incoming fv
  refine ⟨c.ports.different fv,fun w => ⟨VertexDecision.Topology.two_exhaust
    (h.twoSides v f fv) ⟨vi,fi⟩ ⟨vj,fj⟩ (c.ports.different fv),?_⟩⟩
  rintro (rfl|rfl)
  · exact ⟨vi,fi⟩
  exact ⟨vj,fj⟩

theorem Faithful.positive {g : F → V3 → V2} (r : ∀ f, Direction.Rigid (s f) (g f)) :
    Up d (fun f => g f ∘ p) ↔ ∀ f, D.Agrees p f (g f) := by
  have face (f : F) :
      (let (i,j,k) := d.triple f
       0 < Plane.det ((g f ∘ p) j - (g f ∘ p) i) ((g f ∘ p) k - (g f ∘ p) i)) ↔
      D.Agrees p f (g f) := by
    obtain ⟨fi,e⟩ := c.triple f
    obtain ⟨ij,fj,fw⟩ := c.ports.out fi
    obtain ⟨ik,fk,_⟩ := c.ports.incoming fi
    have ki : (d.nextTo f (d.triple f).1).2 ≠ (d.triple f).1 := fun t => h.simple _ (t ▸ ik)
    have kj := (c.ports.different fi).symm
    change (0 < Cell.turn (g f (p (d.triple f).1)) (g f (p (d.triple f).2.1))
      (g f (p (d.triple f).2.2))) ↔ _
    rw [e]
    exact ⟨Direction.agrees_of_pos h D (r f) ij fi fj fk ki kj fw,
      fun q => (q _ _ _ ij fi fj fk ki kj).mp fw⟩
  exact forall_congr' face

end VertexDecision.FrameRecover
