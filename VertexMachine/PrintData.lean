import VertexMachine.PrintSeam
import VertexMachine.PrintNetwork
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

def site {X Y D : Type} (c : X → Word) (b : Y → Word) (d : D → Word) :
    Alg.Site X Y D → Word := sum (sum c (prod d Source.field)) b

def panel {F D : Type} (f : F → Word) (d : D → Word) :
    Alg.Tile F D → Word := sum f (prod d Source.field)

theorem keep {i : ∀ x, X x ⊕ Y x} (h : Fast w (fun x => sum (c x) (b x) (i x))) :
    Fast w (fun x => site (c x) (b x) (d x) (Alg.keep (i x))) := by
  refine (h.sign.branch h ((Fast.const [false]).cat h)).change fun x => ?_
  cases i x <;> rfl

theorem arm (h : Len w (A:=A) (fun x => (a x).bits)) :
    Len w fun x => armBits (a x).bits :=
  ((Len.const 68).mul h).add (Len.const 160)

structure Data (w : A → Word) {X Y D E F : A → Type}
    (a : ∀ x, Alg.Data (X x) (Y x) (D x) (E x) (F x))
    (c : ∀ x, X x → Word) (b : ∀ x, Y x → Word)
    (d : ∀ x, D x → Word) (e : ∀ x, E x → Word) (f : ∀ x, F x → Word) : Prop where
  cx : ∀ x, Function.Injective (c x)
  by' : ∀ x, Function.Injective (b x)
  ff : ∀ x, Function.Injective (f x)
  net : Net w (fun x => (a x).net) d e
  bits : Len w (fun x => (a x).bits)
  faces : Rows w (fun x => (a x).faces) f
  m : Qval w (fun x => (a x).m)
  q : Qval w (fun x => (a x).q)
  t : Qval w (fun x => (a x).t)
  rank : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, D (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => d (j y) (i y)) →
    Qval u (fun y => (a (j y)).rank (i y))
  pos : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, X (j y) ⊕ Y (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => sum (c (j y)) (b (j y)) (i y)) →
    QXYZ u (fun y => (a (j y)).pos (i y))
  rim : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, D (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => d (j y) (i y)) → ∀ k,
    Fast u (fun y => sum (c (j y)) (b (j y)) ((a (j y)).rim (i y) k))
  row : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, F (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => f (j y) (i y)) →
    Rows u (fun y => (a (j y)).row (i y)) (fun y => sum (c (j y)) (b (j y)))

namespace Data

theorem via (h : Data w a c b d e f) (j : B → A) (p : Fast u fun y => w (j y)) :
    Data u (fun y => a (j y)) (fun y => c (j y)) (fun y => b (j y)) (fun y => d (j y))
      (fun y => e (j y)) (fun y => f (j y)) :=
  ⟨fun _ => h.cx _,fun _ => h.by' _,fun _ => h.ff _,h.net.via j p,h.bits.via j p,
    Rows.via h.faces j p,h.m.via j p,h.q.via j p,h.t.via j p,
    fun k i r => h.rank (fun y => j (k y)) i (p.via k r),
    fun k i r => h.pos (fun y => j (k y)) i (p.via k r),
    fun k i r => h.rim (fun y => j (k y)) i (p.via k r),
    fun k i r => h.row (fun y => j (k y)) i (p.via k r)⟩

theorem chart (h : Data w a c b d e f) {i : ∀ x, D x}
    (s : Fast w fun x => d x (i x)) : Chart w fun x => (a x).printer.frames (i x) :=
  ⟨fun k => h.pos id (fun x => (a x).rim (i x) k) (Fast.self _) (h.rim id i (Fast.self _) s k),
    h.m,h.q,h.t,h.rank id i (Fast.self _) s⟩

theorem walls (h : Data w a c b d e f) :
    Walls w fun x => (a x).printer.rows := by
  apply Rows.map h.faces
  intro B u j i s t
  apply Rows.map (d:=fun _ => xyz) (f:=fun y => (a (j y)).pos) (h.row j i s t)
  intro C v k r g q
  exact toCode (h.pos (fun y => j (k y)) r (s.via k g) q)

theorem inj (h : Data w a c b d e f) (x : A) :
    Function.Injective (site (c x) (b x) (d x)) :=
  Source.sum_inj (Source.sum_inj (h.cx x) (Source.prod_inj (h.net.dinj x) Source.field_inj))
    (h.by' x)

variable [∀ x, DecidableEq (D x)]
theorem names [∀ x, DecidableEq (X x)] [∀ x, DecidableEq (Y x)]
    (h : Data w a c b d e f) {vs : ∀ x, List (X x ⊕ Y x)}
    (p : Rows w vs (fun x => sum (c x) (b x))) :
    Rows w (fun x => (a x).names (vs x)) (fun x => site (c x) (b x) (d x)) := by
  refine Rows.dedup ?_ h.inj
  apply Source.append
  · apply Rows.map p
    exact fun _ _ _ r => keep r
  · apply Source.bind h.net.nodes
    intro B u j i s t
    apply Rows.map (c:=fun _ => Source.field) (l:=fun _ => Alg.Data.indices)
      (Fast.const (encodeList (Alg.Data.indices.map Source.field)))
    intro C v k r g q
    exact (Fast.const [false,true]).cat ((t.via k g).pair q)

theorem tiles [∀ x, DecidableEq (F x)] (h : Data w a c b d e f) :
    Rows w (fun x => (a x).tiles) (fun x => panel (f x) (d x)) := by
  refine Rows.dedup ?_ (fun x => Source.sum_inj (h.ff x)
    (Source.prod_inj (h.net.dinj x) Source.field_inj))
  apply Source.append
  · apply Rows.map h.faces
    exact fun _ _ _ r => (Fast.const [false]).cat r
  · apply Source.bind h.net.nodes
    intro B u j i s t
    apply Rows.map (c:=fun _ => Source.field) (l:=fun _ => Alg.Data.panels)
      (Fast.const (encodeList (Alg.Data.panels.map Source.field)))
    intro C v k r g q
    exact (Fast.const [true]).cat ((t.via k g).pair q)
end Data
end Print

end
end VertexMachine
