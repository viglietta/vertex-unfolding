import VertexMachine.PrintData
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
open DiskMap
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y D E F : A → Type} {a : ∀ x, Alg.Data (X x) (Y x) (D x) (E x) (F x)}
  {c : ∀ x, X x → Word} {b : ∀ x, Y x → Word} {f : ∀ x, F x → Word}
  {d : ∀ x, D x → Word} {e : ∀ x, E x → Word}

theorem tower (n : ℕ) : (Alg.tower n).val = (2:ℚ)^n := by
  apply Rat.cast_injective (α:=ℝ)
  rw [Alg.tower_val,Rat.cast_pow,Rat.cast_ofNat]

namespace Data

theorem added {i : ∀ x, D x × Panel} (h : Data w a c b d e f)
    (t : Fast w (fun x => prod (d x) Source.field (i x))) :
    Rows w (fun x => (a x).outputRow (.inr (i x))) (fun x => site (c x) (b x) (d x)) := by
  unfold prod at t
  have u := left t
  have s := fieldSmall (right t)
  apply s (fun k x => encodeList (((a x).outputRow (.inr ((i x).1,k))).map
    (site (c x) (b x) (d x))))
  intro k
  have ch := h.chart u
  have m (p : Pt) : Fast w (fun x => site (c x) (b x) (d x)
      ((a x).location (i x).1 p)) := by
    cases p with
    | inl k =>
      exact keep ((ch.order k) (fun l x => sum (c x) (b x) ((a x).rim (i x).1 l))
        (h.rim id _ (Fast.self _) u))
    | inr k => exact (Fast.const [false,true]).cat (u.pair (Fast.const (Source.field k)))
  change Rows w (fun x => (cycle k).map ((a x).location (i x).1))
    (fun x => site (c x) (b x) (d x))
  apply Rows.map (c:=fun _ => Source.field)
    (Fast.const (encodeList ((cycle k).map Source.field)))
  intro B v j r g q
  exact fieldSmall q (fun p x => site (c (j x)) (b (j x)) (d (j x))
    ((a (j x)).location (i (j x)).1 p)) (fun p => (m p).via j g)

theorem outputRow {i : ∀ x, Alg.Tile (F x) (D x)} (h : Data w a c b d e f)
    (t : Fast w (fun x => panel (f x) (d x) (i x))) :
    Rows w (fun x => (a x).outputRow (i x)) (fun x => site (c x) (b x) (d x)) := by
  apply bySum (f:=fun x j => encodeList (((a x).outputRow j).map (site (c x) (b x) (d x)))) t
  · intro B u j v g q
    apply Rows.map (h.row j v g q)
    exact fun _ _ _ r => keep r
  · intro B u j v g q
    exact (h.via j g).added q

variable [∀ x, DecidableEq (D x)] [∀ x, DecidableEq (E x)]

theorem point {i : ∀ x, D x × Option Index} (h : Data w a c b d e f)
    (t : Fast w (fun x => prod (d x) Source.field (i x))) :
    QXYZ w (fun x => (a x).printer.point (i x).1 (i x).2) := by
  unfold prod at t
  have u := left t
  have dep := h.net.depth u
  have exp := (arm (a:=a) h.bits).add (((Rows.size h.net.nodes).add (Len.const 30)).mul dep)
  have ht : Qval w (fun x => (a x).printer.height (i x).1) :=
    (Param.twoQ exp).change fun x => congrArg ratWord (tower _).symm
  exact chooseXYZ (fieldSmall (right t)) (p:=fun k x => (a x).printer.point (i x).1 k)
    (fun k => (h.chart u).draw h.walls ht k)

theorem install {i : ∀ x, Alg.Site (X x) (Y x) (D x)} (h : Data w a c b d e f)
    (t : Fast w (fun x => site (c x) (b x) (d x) (i x))) :
    QXYZ w fun x => (a x).printer.install (a x).pos (i x) := by
  apply fromCode
  apply bySum (f:=fun x j => xyz ((a x).printer.install (a x).pos j)) t
  · intro B u j r g q
    apply bySum (f:=fun y l => xyz ((a (j y)).printer.install (a (j y)).pos (.inl l))) q
    · intro C v k s m z
      exact toCode (h.pos (fun y => j (k y)) (fun y => .inl (s y))
        (g.via k m) ((Fast.const [false]).cat z))
    · intro C v k s m z
      exact toCode ((h.via (fun y => j (k y)) (g.via k m)).point z)
  · intro B u j r g q
    exact toCode (h.pos j (fun y => .inr (r y)) g ((Fast.const [true]).cat q))

theorem serialize [∀ x, DecidableEq (X x)] [∀ x, DecidableEq (Y x)] [∀ x, DecidableEq (F x)]
    (h : Data w a c b d e f) {vs : ∀ x, List (X x ⊕ Y x)}
    (p : Rows w vs (fun x => sum (c x) (b x)))
    (all : ∀ x i, i ∈ vs x) (net : ∀ x, (a x).net.Complete) :
    Fast w (fun x => Binary.table ((a x).serialize (vs x))) :=
  printTable (p:=fun x => (a x).printer.install (a x).pos) (row:=fun x => (a x).outputRow)
    h.tiles (h.names p) h.inj (fun x => (a x).names_all (all x) (net x))
    (fun j _ e t => (h.via j e).install t) (fun j _ e t => (h.via j e).outputRow t)

end Data
end Print

end
end VertexMachine
