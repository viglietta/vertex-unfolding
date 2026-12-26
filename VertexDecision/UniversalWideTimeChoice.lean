import VertexDecision.UniversalWideTimeSeat

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


open Cap.Outline Cap.Pins
open VertexMachine.Board (sum Small)
open scoped Classical

theorem splitSmall {X Y : A → Type} {Z : Type}
    {c : ∀ x, X x → Word} {d : ∀ x, Y x → Word}
    {i : ∀ x, X x ⊕ Y x} {f : ∀ x, X x ⊕ Y x → Z}
    (h : Fast w (fun x => sum (c x) (d x) (i x)))
    (a : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, X (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => c (j b) (v b)) →
      Small u (fun b => f (j b) (.inl (v b))))
    (b : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, Y (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => d (j b) (v b)) →
      Small u (fun b => f (j b) (.inr (v b)))) :
    Small w fun x => f x (i x) := by
  intro g p
  apply bySum (f:=fun x y => g (f x y) x) h
  · exact fun j v z t => a j v z t (fun i y => g i (j y)) (fun i => (p i).via j z)
  exact fun j v z t => b j v z t (fun i y => g i (j y)) (fun i => (p i).via j z)

variable {sel : ∀ x, Nonroot (a x).strip.root → Fin 3}
  (s : PinsTime w pU pK e a r k)
  (root : Fast w fun x => Print.tile (a x) (e x) (a x).strip.root)
  (mark : Maps w (fun x (y : Nonroot (a x).strip.root) => Print.tile (a x) (e x) y.val)
    (fun _ => VertexMachine.key) sel)

include s root mark in
theorem favoredT {i : ∀ x, (a x).Tile}
    (t : Fast w fun x => Print.tile (a x) (e x) (i x)) :
    Small w fun x => (a x).strip.favored (sel x) (i x) := by
  let D := {x : A // i x ≠ (a x).strip.root}
  let j : D → A := Subtype.val
  let u : D → Word := fun x => w (j x)
  have m : Fast u fun x => VertexMachine.key (sel (j x) ⟨i (j x),x.property⟩) :=
    mark.call j (fun x => ⟨i (j x),x.property⟩) (Fast.self u) (t.via j (Fast.self u))
  obtain ⟨f,time,eq⟩ := m
  have b : Fast w fun x => side (a x) (e x) ((a x).strip.wall none) :=
    (stripWallT s).get (Fast.const [false])
  unfold side prod at b
  have z := sameT (fun x => Print.tileInj (a x) (s.flags.inj x)) t root
  apply Board.byPairs
  refine (z.branch (left b) ((Fast.self w).call time)).change fun x => ?_
  by_cases h : i x = (a x).strip.root
  · simp [h,favored]
  simp only [decide_eq_true_eq,ite_eq_right h,favored,dite_eq_right h]
  exact eq ⟨x,h⟩

def favoredAt {V T P : Type} (L : Outline V T P) (sel : Nonroot L.root → Fin 3) :
    UnitDisk P sel → Option (Fin 3)
  | .inl (.inl (.inl (.inl t))) => some (L.favored sel t)
  | _ => none

include s root mark in
theorem favoredAtT {i : ∀ x, UnitDisk (a x).WallIndex (sel x)}
    (t : Fast w fun x => Print.unit (a x) (sel x) (e x) (i x)) :
    Small w fun x => favoredAt (a x).strip (sel x) (i x) := by
  apply splitSmall (f:=fun x d => favoredAt (a x).strip (sel x) d) t
  case b => exact fun _ _ _ _ => Small.const none
  intro B v j y p q
  apply splitSmall (f:=fun x d => favoredAt (a (j x)).strip (sel (j x)) (.inl d)) q
  case b => exact fun _ _ _ _ => Small.const none
  intro C u k z r b
  let c x := j (k x)
  apply splitSmall (f:=fun x d => favoredAt (a (c x)).strip (sel (c x)) (.inl (.inl d))) b
  case b => exact fun _ _ _ _ => Small.const none
  intro D w m i e f
  let u x := c (m x)
  apply splitSmall (f:=fun x d => favoredAt (a (u x)).strip (sel (u x))
    (.inl (.inl (.inl d)))) f
  case b => exact fun _ _ _ _ => Small.const none
  intro H a b g h o'
  let a' x := u (b x)
  have q := ((p.via k r).via m e).via b h
  exact (favoredT (s.via a' q) (root.via a' q) (mark.via a' q) (i:=g) o').map some

end VertexDecision.Universal.WideTime
