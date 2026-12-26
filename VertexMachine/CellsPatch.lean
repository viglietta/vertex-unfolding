import VertexMachine.Marks
import VertexMachine.PrintRoof
import VertexMachine.PaintCore
import VertexDecision.RecordFaces

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision Scan Cap Cap.Patch Cap.Plates Cap.Outline
open VertexMachine.Board (sum prod Small)

namespace VertexMachine.Param
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {A : Type} {w : A → Word}
variable {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
    {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
    {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
    {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}

namespace PinsTime

def pieceName {U K R : Type} (a : Pins U K R) {o : a.Tile}
    (sel : Nonroot o → Fin 3) (e : R → Word) : Piece a.WallIndex sel → Word :=
  sum (sum (fun y : Nonroot o => Print.tile a e y.val) (Print.wall a e))
    (prod key (Print.ord a sel e))

def codeName {U K R : Type} (a : Pins U K R) {o : a.Tile}
    (sel : Nonroot o → Fin 3) (e : R → Word) (pU : U → Word) : Code U a.WallIndex sel → Word :=
  sum pU (sum (Print.opt (Print.wall a e)) (pieceName a sel e))

variable {o : ∀ x, (a x).Tile} {sel : ∀ x, Nonroot (o x) → Fin 3}
  {ord : ∀ x, Ordinary (a x).WallIndex (sel x) → Bool}

local notation "ol" => fun x => Scan.outline (a x) (order (k x)) (order_all (k x)) (r x)
local notation "pt" => fun x => Print.tile (a x) (e x)
local notation "pw" => fun x => Print.wall (a x) (e x)
local notation "pc" => fun x => Print.belt (e x)
local notation "pn" => fun x (i : Nonroot (o x)) => pt x i.val
local notation "po" => fun x => Print.ord (a x) (sel x) (e x)
local notation "pv" => fun x => Print.vertex (a x) (sel x) (e x)
local notation "cd" => fun x => codeName (a x) (sel x) (e x) (pU x)
local notation "pe" => fun x => pieceName (a x) (sel x) (e x)
local notation "tr" => fun x => Print.tri (pc x) (pt x) (pw x)


theorem edgeCodeT (s : PinsTime w pU pK e a r k) :
    Paint.Lookup w (fun x => Print.edge (a x) (sel x) (e x))
      (fun x i => cd x (coreCode (sel x) (special (a x)) (.inr (some i)))) := by
  apply Paint.diskCode (t:=pn) (p:=pw) (e:=po)
  · apply Paint.byCode
    · intro B u j i h z
      apply ((Fast.const [true,true,false]).cat z).change
      intro x
      dsimp only
      cases i x <;> rfl
    · intro B u j i h z
      have y := s.via j h
      have eq := sameT (fun x => Print.wallInj _ (s.flags.inj (j x))) z y.specialT
      apply ((Fast.const [true,false]).cat (eq.branch (Fast.const [false])
        ((Fast.const [true]).cat z))).change
      intro x
      simp only [coreCode,decide_eq_true_eq]
      split <;> rfl
  · intro d B u j i h z
    rcases (by decide : ∀ d : Row, d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4) d with rfl|rfl|rfl|rfl|rfl
    · exact (Fast.const [true,true,true]).cat ((Fast.const (rep 0)).pair z)
    · exact (Fast.const [true,true,true]).cat ((Fast.const (rep 1)).pair z)
    · exact (Fast.const [true,true,true]).cat ((Fast.const (rep 2)).pair z)
    · exact (Fast.const [true,true,true]).cat ((Fast.const (rep 3)).pair z)
    · exact (Fast.const [true,true,true]).cat ((Fast.const (rep 4)).pair z)

theorem coreCodeT (s : PinsTime w pU pK e a r k) :
    Maps w (fun x => Print.face (a x) (sel x) (e x) (pU x)) cd
      (fun x => coreCode (sel x) (special (a x))) := by
  constructor
  intro B u j i h z
  apply bySum (i:=i) (c:=fun x => pU (j x))
    (d:=fun x => Print.opt (Print.edge (a (j x)) (sel (j x)) (e (j x))))
    (f:=fun x y => cd (j x) (coreCode (sel (j x)) (special (a (j x))) y)) z
  · intro C v l t b y
    exact (Fast.const [false]).cat y
  intro C v l t b y
  apply Print.optCase (i:=t) (f:=fun x m => cd (j (l x))
    (coreCode (sel (j (l x))) (special (a (j (l x)))) (.inr m))) y
  · exact (Fast.const [true,false,true]).cat (s.specialT.via (j ∘ l) (h.via l b))
  intro D d m q f g
  exact s.edgeCodeT (sel:=sel) (j ∘ l ∘ m) q ((h.via l b).via m f) g


variable {z : ∀ x, Cap.Triangle (Belt (R x)) (a x).Tile (a x).WallIndex}
  {i : ∀ x, Ordinary (a x).WallIndex (sel x)}

theorem highAtT {b : ∀ x, High (a x).Tile (a x).WallIndex}
    (h : Fast w (fun x => Print.high (pt x) (pw x) (b x))) :
    Fast w (fun x => pv x (Patch.corner (.inr (b x)))) :=
  (Fast.const [true]).cat ((left h).pair ((Fast.const [false,false]).cat (right h)))

theorem cornerAtT {b : ∀ x, Corner (Belt (R x)) (a x).Tile (a x).WallIndex}
    (h : Fast w (fun x => sum (pc x) (Print.high (pt x) (pw x)) (b x))) :
    Fast w (fun x => pv x (Patch.corner (b x))) := by
  apply bySum (f:=fun x y => pv x (Patch.corner y)) h
  · intro B u j i s e
    exact (Fast.const [false]).cat e
  · intro B u j i s e
    exact highAtT (sel:=fun x => sel (j x)) e

theorem origAtT (h : Fast w (fun x => tr x (z x))) (j : Fin 3) :
    Fast w (fun x => pv x (Patch.corner (Patch.orig (z x) j))) := by
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
  · exact highAtT (sel:=sel) (left h)
  · exact highAtT (sel:=sel) (left (right h))
  · exact cornerAtT (sel:=sel) (right (right h))

theorem putAtT (h : Fast w (fun x => tr x (z x))) (g : Fast w (fun x => po x (i x))) (j : Socket) :
    Fast w (fun x => pv x (Patch.put (z x) (i x) j)) := by
  rcases j with r|⟨r,m⟩
  · exact origAtT h r
  have t : Fast w (fun x => Print.unit (a x) (sel x) (e x) (Patch.tag r (i x))) := by
    rcases (by decide : ∀ d : Row, d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4) r with rfl|rfl|rfl|rfl|rfl
    · exact (Fast.const [false,true,false]).cat g
    · exact (Fast.const [false,true,true,false]).cat g
    · exact (Fast.const [false,true,true,true]).cat g
    · exact (Fast.const [true,false]).cat g
    · exact (Fast.const [true,true]).cat g
  exact (Fast.const [true]).cat ((Fast.const (key m)).pair t)

theorem constMapT {D : Type} {Y : A → Type} {c : ∀ x, Y x → Word}
    (l : List D) (f : ∀ x, D → Y x) (h : ∀ i, Fast w (fun x => c x (f x i))) :
    Fast w (fun x => encodeList (((l.map (f x)).map (c x)))) := by
  induction l with
  | nil => exact Fast.const []
  | cons i l ih => exact (h i).pair ih

theorem patchT (s : PinsTime w pU pK e a r k)
    (mark : Maps w pn (fun _ => key) sel)
    (ordTime : Maps w po (fun _ => Print.bit) ord) :
    Maps w pe (fun x l => encodeList (l.map (pv x)))
      (fun x => patchCorners (ol x) (sel x) (ord x)) := by
  constructor
  intro B u j d h g
  have y := (s.via j h).roofT
  apply bySum (i:=d) (c:=fun x => sum (pn (j x)) (pw (j x)))
    (d:=fun x => prod key (po (j x)))
    (f:=fun x v => encodeList ((patchCorners (ol (j x)) (sel (j x)) (ord (j x)) v).map
      (pv (j x)))) g
  · intro C v f i l t
    have r := y.call f _ l (chosenT ((mark.via j h).via f l) t)
    exact constMapT (c:=fun x => pv (j (f x))) (List.finRange 3)
      (fun x m => Patch.corner (Patch.orig
        ((ol (j (f x))).roof (chosen (sel (j (f x))) (i x))) m))
      (origAtT (sel:=fun x => sel (j (f x))) r)
  intro C v f i l t
  have nm : Fast v (fun x => po (j (f x)) (i x).2) := right t
  have bit : Bit v (fun x => ord (j (f x)) (i x).2) :=
    ordTime.call (j ∘ f) (fun x => (i x).2) (h.via f l) nm
  have r := Print.orderT (y.call f (fun x => (i x).2.val) l nm) bit
  have row : Small v (fun x => (i x).1) := Board.byPairs (left t)
  apply row (fun m x => encodeList (((Patch.cycle m).map
    (Patch.put (arrangeAt (ol (j (f x))) (sel (j (f x))) (ord (j (f x))) (i x).2) (i x).2)).map
      (pv (j (f x)))))
  intro m
  exact constMapT (c:=fun x => pv (j (f x))) (Patch.cycle m)
    (fun x => Patch.put (arrangeAt (ol (j (f x))) (sel (j (f x))) (ord (j (f x))) (i x).2) (i x).2)
    (putAtT r nm)


end PinsTime
end
end VertexMachine.Param
