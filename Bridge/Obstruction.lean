import Bridge.Partition
import ConvexUnfolding.Nets.Guards.TemplateForest

namespace Bridge
open ConvexUnfolding MaskAdapter TriangleSemantics SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.H1Cert Regions SingleCut

def Collision (M : Mesh) (q : Nat → Triangle Rat) : Prop :=
  ∃ i j, i < M.faces.length ∧ j < M.faces.length ∧ i ≠ j ∧
    ∃ p, Interior (q i) p ∧ Interior (q j) p

def Overlaps (M : Mesh) (h : List Bool) : Prop :=
  ∀ q : Nat → Triangle Rat, MaskGlued M h q →
    (∀ i, i < M.faces.length → Develops (q i) (faceAt M i).triangle) → Collision M q

theorem clear {M : Mesh} {h : List Bool} (ok : check M h = true) : ¬ Overlaps M h := by
  intro overlap
  obtain ⟨q,glued,metric,disjoint⟩ := ((check_correct (K := Rat) _ _).mp ok).2.2
  obtain ⟨i,j,hi,hj,d,p,w⟩ := overlap q glued metric
  exact disjoint i j hi hj d p w

namespace Obstruction

abbrev Copy (M : Mesh) (r : Block) :=
  Hinge.Full (fun t => t ∈ templateFaces) r.faces (first M) (second M) r.edges

def Trigger (par : Nat → Nat) : Prop :=
  (∃ t ∈ edgeTags, par t.1 = t.2.1 ∧
    (∀ z ∈ members t.2.2.1 t.1, Anc par t.1 z) ∧
    (∀ z ∈ members t.2.2.2 t.1, ¬ Anc par t.1 z)) ∨
  (∃ t ∈ hubTags, arcB (par 3) = !(t.1 == 1) ∧
    (∀ z ∈ members t.2.1 3, Sec par t.1 z) ∧
    (∀ z ∈ members t.2.2 3, ¬ Sec par t.1 z))

def Records {M : Mesh} {r : Block} (c : Copy M r) (h : List Bool) (par : Nat → Nat) : Prop :=
  ∀ x y, (∃ e ∈ r.edges, h.getD e false = false ∧ Hinge.Pair (c.left e) (c.right e) x y) ↔
    (IsHelper x ∧ par x = y) ∨ (IsHelper y ∧ par y = x)

theorem fires {M : Mesh} {r : Block} (c : Copy M r) {h : List Bool}
    (connected : r.Joined M h) (forest : Regions.Forest M (live h r.edges)) :
    ∃ par, IsRimForest par ∧ Records c h par ∧ Trigger par := by
  obtain ⟨par,rim,cover,down,tag⟩ := template_tag (c.kept h) (c.sym h)
    ((c.index h).conn connected) ((c.index h).forest forest)
  refine ⟨par,rim,?_,tag⟩
  intro x y
  rw [← c.cut_iff h x y]
  constructor
  · exact fun cut => cover x y cut.1 cut.2
  · rintro (⟨hx,eq⟩ | ⟨hy,eq⟩)
    · subst y; exact down x hx
    · subst x
      obtain ⟨edge,gone⟩ := down y hy
      exact ⟨Dual.ie_symm edge, fun bit => gone (c.sym h _ _ bit)⟩

def Rejects {M : Mesh} (F : Frame M) : Prop :=
  ∀ r ∈ F.guards, ∃ c : Copy M r,
    ∀ (h : List Bool), MeshValid M → RouteValid M h (traversal M h) → r.Joined M h →
    ∀ par, IsRimForest par → Records c h par → Trigger par → Overlaps M h

theorem broken {M : Mesh} {F : Frame M} (rejects : Rejects F) {h : List Bool}
    (ok : check M h = true) : F.Broken h := by
  intro r hr conn
  obtain ⟨c,forbidden⟩ := rejects r hr
  obtain ⟨_,_,_,rank⟩ := F.region ok (F.guard_sub hr) c.inside
  obtain ⟨par,rim,records,hit⟩ := fires c conn rank.forest
  obtain ⟨mesh,route,_⟩ := (check_correct (K := Rat) _ _).mp ok
  exact clear ok (forbidden h mesh route conn par rim records hit)

end Obstruction

namespace Frame
open ConvexUnfolding.SectionI.H1Cert.Dual (Conn)
variable {M : Mesh} (F : Frame M) (h : List Bool)

structure Locked : Prop where
  count : F.patch.size h = 2*F.N
  exterior : ∀ e ∈ F.other, h.getD e false = true
  guards : ∀ r ∈ F.guards, r.size h = 135
  bases : ∀ r ∈ F.bases, r.size h = 2
  conn : Conn Bridge.Column.corner (F.index.kept h) (Bridge.Column.build F.flags).faces
  forest : Dual.Forest Bridge.Column.corner (F.index.kept h) (Bridge.Column.build F.flags).faces

theorem lock {m : Nat} {bits : Complexity.Word} {a : Masks.Mask m}
    (parsed : BinaryTarget.parseMesh bits = some M) (net : Net Rat .weak bits a)
    (rejects : Obstruction.Rejects F) : Locked F (hinges a) := by
  have weak := (net_iff Rat _ _ _).mpr net
  have ok : check M (hinges a) = true := by
    simpa [valid,BinaryTarget.accepts,parsed] using weak
  obtain ⟨p,other,gs,bs⟩ := F.force parsed weak (Obstruction.broken rejects ok)
  obtain ⟨_,_,_,rank⟩ := F.region (r := F.patch) ok F.patch_sub F.index.inside
  have order : (live (hinges a) F.patch.edges).length + 1 = F.patch.faces.length :=
    (congrArg (· + 1) p).trans F.patch_size.symm
  exact ⟨p,other,gs,bs,(F.index.index _).conn (rank.connected order),
    (F.index.index _).forest rank.forest⟩

end Frame
end Bridge
