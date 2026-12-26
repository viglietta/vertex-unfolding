import VertexDecision.UniversalStampRun

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Decor (Weld Sound)
open Decor.Time (Job BaseData Request)
variable {A B : Type} {w : A → Word} {v : B → Word}
    {q : A → Job} {L : A → ℚ} {r : ∀ x, BaseData (q x)}
    {i : ∀ x, Fin (q x).a.n} {p : ∀ x, Decor.Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
    {flag sense : ∀ x, Fin (q x).a.n → Bool}
    {a : ∀ x, Sound (q x).a.D}

variable {q : Job} {u : ℤ} {L : ℚ} {flag : Fin q.a.n → Bool}
  (b : Fabric.Links q.a.D u flag) (hu : 0 < u) (big : (40000:ℚ) ≤ L)
  (sense : Fin q.a.n → Bool) (rest : ∀ i, flag i = false → Outline q.a.D u i)
  (a : Sound q.a.D) (t : q.a.D.graph.Tree) (c : Exclusive.Clear q.a.D.pins)
  (run : ∀ w, flag (Decor.main q.flip w false) = true)
  (order : ∀ i h, Ordered (b.part i h))

include order in
theorem plate_eq (r : BaseData q) (i : Fin q.a.n) (h : flag i = true) :
    ((paint q a flag sense L r).rim i).map real2 =
      (b.rims hu big sense rest a t c q.flip run).rim i := by
  change (if flag i then Stamp.outline (q.a.D.corners i) (sense i) L else r.rim i).map real2 = (b.sheet hu big sense rest i).rim
  rw [ite_eq_left h,(b.active hu big sense rest i h).1]
  exact outline_eq hu (order i h) (sense i) L

include order in
theorem main_eq (r : BaseData q) (p : Decor.Key q.a.D) (j : Bool)
    (h : flag (oldFace q p j) = true) :
    real2 ((paint q a flag sense L r).main p j) =
      (b.rims hu big sense rest a t c q.flip run).port (.inl (p,j)) := by
  let i := oldFace q p j
  let z := oldPoint q p j
  have m : (i,z) ∈ Exclusive.slots q.a.D.pins := Decor.used _ (p,j)
  change real2 (if flag i then Stamp.socket (q.a.D.corners i) (sense i) L z none
    else r.main p j) = atCorner (b.sheet hu big sense rest i).origin (Lattice.unit u)⁻¹ z
  rw [ite_eq_left h,(b.active hu big sense rest i h).2]
  exact old_eq hu (order i h) (sense i) big (b.picked i h z m)

include order in
theorem weld_eq (r : BaseData q) (w : Weld q.a.D) (j : Bool) :
    real2 ((paint q a flag sense L r).side w j) =
      (b.rims hu big sense rest a t c q.flip run).side w j := by
  let i := Decor.main q.flip w false
  change _ = b.side sense L i (Decor.anchor a w) j
  rw [Fabric.Links.side,dite_eq_left (run w)]
  exact side_eq hu (order i (run w)) (sense i) L (Decor.anchor a w) j

def Complete (q : Job) (u : ℤ) (flag : Fin q.a.n → Bool)
    (rest : ∀ i, flag i = false → Outline q.a.D u i) (r : BaseData q) : Prop :=
  (∀ i (e : flag i = false), (r.rim i).map real2 = (rest i e).rim) ∧
    ∀ p j (e : flag (oldFace q p j) = false), real2 (r.main p j) =
      atCorner (rest (oldFace q p j) e).origin (Lattice.unit u)⁻¹ (oldPoint q p j)

theorem passive (i : Fin q.a.n) (e : flag i = false) :
    b.sheet hu big sense rest i = rest i e := by simp [Fabric.Links.sheet,e]

include order in
theorem matched (r : BaseData q) (k : Complete q u flag rest r) :
    (paint q a flag sense L r).Matches ((b.rims hu big sense rest a t c q.flip run).base c) := by
  constructor
  · intro i
    cases e : flag i
    · change ((paint q a flag sense L r).rim i).map real2 = (b.sheet hu big sense rest i).rim
      rw [passive b hu big sense rest i e]
      simpa only [paint,e,Bool.false_eq_true,ite_false] using k.1 i e
    exact plate_eq b hu big sense rest a t c run order r i e
  rintro (⟨p,j⟩|⟨w,j⟩)
  · cases e : flag (oldFace q p j)
    · change real2 ((paint q a flag sense L r).main p j) =
        atCorner (b.sheet hu big sense rest (oldFace q p j)).origin
          (Lattice.unit u)⁻¹ (oldPoint q p j)
      rw [passive b hu big sense rest _ e]
      simp only [paint,e,Bool.false_eq_true,ite_false]
      exact k.2 p j e
    exact main_eq b hu big sense rest a t c run order r p j e
  exact weld_eq b hu big sense rest a t c run order r w j

end VertexDecision.Universal.Stamp
