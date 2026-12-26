import VertexMachine.PrintGraph
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small Given)
open Scan Cap Cap.Plates
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


open Cap.Outline
attribute [local instance] Scan.diskDE Scan.edgeDE

theorem rankedPoints {D : A → Type} [∀ x, DecidableEq (D x)]
    {d : ∀ x, D x → Word} {l : ∀ x, List (D x)} {m : A → ℚ}
    {p : ∀ x, D x → Fin 3 → Alg.P} (inj : ∀ x, Function.Injective (d x))
    (all : ∀ x i, i ∈ l x) (xs : Rows w l d) (scale : Qval w m)
    (point : ∀ {B : Type} {u : B → Word} (j : B → A) (i : ∀ y, D (j y)),
      Fast u (fun y => w (j y)) → Fast u (fun y => d (j y) (i y)) → ∀ k,
      QXYZ u (fun y => p (j y) (i y) k)) :
    Maps w d (fun _ => ratWord) (fun x => Angle.listed (l x) (all x) (m x) (p x)) := by
  let _ : ∀ x, Fintype (D x) := fun x => Fintype.ofList (l x) (all x)
  have h : Print.Angles w d p m :=
    ⟨⟨l,xs,fun _ _ => iff_of_true (all _ _) (Finset.mem_univ _)⟩,inj,scale,point⟩
  exact ⟨fun j _ e t => (h.via j e).assign t⟩

namespace PinsTime
variable (s : PinsTime w pU pK e a r k)
include s

local notation "ol" => fun x => Scan.outline (a x) (order (k x)) (order_all (k x)) (r x)
local notation "pt" => fun x => Print.tile (a x) (e x)
local notation "pw" => fun x => Print.wall (a x) (e x)
local notation "pc" => fun x => Print.belt (e x)
local notation "ph" => fun x => Print.high (pt x) (pw x)
local notation "tr" => fun x => Print.tri (pc x) (pt x) (pw x)

variable {o : ∀ x, (a x).Tile} {sel : ∀ x, Nonroot (o x) → Fin 3}
    (root : Fast w (fun x => Print.tile (a x) (e x) (o x)))
    (mark : Maps w (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val)
      (fun _ => key) sel)

local notation "pool" => fun x => roofSet (a x) (order (k x)) (order_all (k x)) (r x)

local notation "dd" => fun x => Print.unit (a x) (sel x) (e x)
local notation "ee" => fun x => Print.edge (a x) (sel x) (e x)
local notation "oo" => fun x => Print.ord (a x) (sel x) (e x)

variable {ord : ∀ x, Ordinary (a x).WallIndex (sel x) → Bool}
    (sideOrder : Maps w (fun x => Print.ord (a x) (sel x) (e x)) (fun _ => Print.bit) ord)
    {G : ∀ x, Links (a x).Tile (Nonroot (o x))}
    (routes : Arcs w (fun x => Print.tile (a x) (e x))
      (fun x (y : Nonroot (o x)) => Print.tile (a x) (e x) y.val) G)

variable {Y : ∀ x, CoreV (Belt (R x)) (a x).WallIndex (a x).Bottom (sel x) → Alg.P}
  {M t : A → ℚ} {n : A → ℕ}
  (pos : Maps w (fun x => Print.core (a x) (sel x) (e x)) (fun _ => Print.xyz) Y)
  (mFast : Qval w M) (tFast : Qval w t) (nFast : Len w n)
  (rows : Maps w (fun x => Print.face (a x) (sel x) (e x) (pU x))
    (fun x vs => encodeList (vs.map (Print.core (a x) (sel x) (e x))))
    (fun x => cells (a x) (order (k x)) (order_all (k x)) (r x) (sel x) (ord x)))

local notation "vertices0" =>
  fun x => coreVertices (a x) (order (k x)) (order_all (k x)) (r x) (sel x)
local notation "term0" => fun x =>
  terminal (a x) (order (k x)) (order_all (k x)) (r x) (sel x) (ord x) (G x)
    (Y x) (M x) (t x) (n x)

include root mark pos mFast in
theorem rankedT : Maps w dd (fun _ => ratWord)
    (fun x => ranked (a x) (order (k x)) (order_all (k x)) (r x) (sel x) (Y x) (M x)) := by
  have inj (x : A) := Print.unitInj (a x) (sel x) (s.flags.inj x)
  have names := Rows.dedup (diskRows s.tileRows s.wallRows (s.ordinaryRows root mark)) inj
  apply rankedPoints (l:=fun x => (unitList (pool x) (sel x)).unique)
    (p:=fun x i z => Y x (.inl (.inr (z,i)))) inj
    (fun x => (unitList (pool x) (sel x)).all_unique) names mFast
  intro B u j i e h z
  exact Print.fromCode (pos.call j (fun y => .inl (.inr (z,i y))) e
    ((Fast.const [false,true]).cat ((Fast.const (key z)).pair h)))

include root mark sideOrder routes pos mFast tFast nFast rows in
theorem dataT : Print.Data w term0
    (fun x => Print.vertex (a x) (sel x) (e x)) (fun x => Print.bottom (a x) (e x)) dd ee
    (fun x => Print.face (a x) (sel x) (e x) (pU x)) := by
  have g := s.networkT root mark sideOrder routes
  have inj (x : A) : Function.Injective (Print.face (a x) (sel x) (e x) (pU x)) :=
    Source.sum_inj (s.panels x) (Print.optInj (Print.edgeInj _ _ (s.flags.inj x)))
  have fs := Rows.dedup (s.baseRowsT root mark) inj
  refine ⟨fun x => Print.vertexInj _ _ (s.flags.inj x),
    fun x => (s.flags.inj x).comp Subtype.val_injective,inj,g,nFast,fs,mFast,
    addQ (castQ (Rows.size g.nodes)) (constant 1),tFast,
    (s.rankedT root mark pos mFast).call,
    fun j i q h => Print.fromCode (pos.call j i q h),?_,rows.call⟩
  exact fun _ _ _ h z => (Fast.const [false,true]).cat ((Fast.const (key z)).pair h)

include root mark sideOrder routes pos mFast tFast nFast rows in
theorem terminalT : Fast w
    (fun x => Binary.table ((term0 x).serialize (vertices0 x).data)) := by
  have data := s.dataT root mark sideOrder routes pos mFast tFast nFast rows
  exact data.serialize (s.verticesT root mark) (fun x => (vertices0 x).all)
    (fun x => network_complete (pool x) (ol x) (sel x) (ord x) (G x))

end PinsTime
end Param

end
end VertexMachine
