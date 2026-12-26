import VertexMachine.BoardCorners

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

theorem directionShift (v : Node) (a b : Pt) :
    Build.direction (delta v a) (delta v b) = Build.direction a b := by
  simp [Build.direction,delta]

theorem jointRight {L : ℕ} {v : Node} (x : Edge L designs v) :
    (joints L designs v).right x = x.val := by
  rw [Trace.joints_eq]
  rfl

theorem latticeRead {v : ∀ x, LatticeEdges (n x)} (p : Len w n)
    (h : Fast w (fun x => latticeCode (v x))) :
    Fast w (fun x => gridCode (trunk (v x))) ∧
    Fast w (fun x => gridCode (crown (v x))) ∧
    Small w (fun x => Build.direction (padAt (trunk (v x))) (padAt (crown (v x)))) ∧
    Small w (fun x => Build.direction (padAt (crown (v x))) (padAt (trunk (v x)))) := by
  have a : Fast w (fun x => branches (v x).1) := left h
  have c : Small w (fun x => catalog (n x) (node (v x).1)) :=
    smallOutline p (nodeRead a)
  have b := rel_small (b:=fun x => (v x).2.val) (right h)
  have s : Small w (fun x => rel (trunk (v x)).2) :=
    ((c.prod b).map (fun t => localParent (localPads t.1) t.2)).change fun x => parent_eq _
  have t : Small w (fun x => rel (crown (v x)).2) :=
    b.change fun x => by simp only [crown,jointRight]
  exact ⟨a.pair (s.post relativeCode),a.pair (t.post relativeCode),
    ((s.prod t).map (fun z => Build.direction z.1 z.2)).change
      (fun x => directionShift (node (v x).1) _ _),
    ((t.prod s).map (fun z => Build.direction z.1 z.2)).change
      (fun x => directionShift (node (v x).1) _ _)⟩

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem hostRead {p : ∀ x, Tap (Q x)} (h : Fast w (fun x => tapCode (p x))) :
    Fast w (fun x => gridCode (p x).host) := by
  have b : Fast w (fun x => branches (p x).owner) := by
    refine (ownerRead h).change fun x => ?_
    rw [← Tap.owner_eq (p x)]
    cases (p x).owner <;> rfl
  have a : Fast w (fun x => padCode (p x).attach) := by
    refine ((portSmall h).post (fun z => relativeCode (point z 46))).change fun x => ?_
    change _ = relativeCode (delta (node (p x).owner) ((p x).port.point 46))
    rw [point_eq,Tap.owner_eq]
  exact b.pair a

def prevWord (z : BitBranch) :=
  (Branch.parent z.2.2).map (sum key key)

def prevMain (q h : Word) : Option Word → Word
  | none => false::h
  | some y => true::pairWords q y

theorem prevMain_eq {n m : ℕ} {Q : Fin m → Equation (Fin n)} (t : Twigs Q) :
    prevMain (tapCode t.1) (gridCode t.1.host) (prevWord (twigKind t)) =
      mainCode (grow t.1 t.2) := by
  unfold prevWord twigKind grow
  dsimp only
  cases Branch.parent t.2 <;> rfl

theorem twigRead {t : ∀ x, Twigs (Q x)} (h : Fast w (fun x => twigCode (t x))) :
    Fast w (fun x => mainCode (grow (t x).1 (t x).2)) ∧
    Small w (fun x => leftFlag (Q x) (.inr (.inl (t x)))) ∧
    Small w (fun x => rightFlag (Q x) (.inr (.inl (t x)))) := by
  have a : Fast w (fun x => tapCode (t x).1) := left h
  have b := brRead h
  have k := hostRead a
  have d : Small w (fun x => endIn (t x).1) := by
    refine ((portSmall a).map (fun z => Build.direction (point z 46) (point z 45))).change
      fun x => ?_
    rw [point_eq,point_eq,directionShift]
    rfl
  refine ⟨?_, (b.prod d).map (fun z => if Branch.parent z.1.2.2 = none then
    Socket.face z.2 else Branch.leave z.1.2.2),b.map (fun z => Branch.enter z.2.2)⟩
  refine Fast.change ((b.map prevWord) (fun z x => prevMain (tapCode (t x).1)
    (gridCode (t x).1.host) z) (fun z => ?_)) fun x => prevMain_eq _
  cases z with
  | none => exact (Fast.const [false]).cat k
  | some v => exact (Fast.const [true]).cat (a.pair (Fast.const v))

def pinCode (l : Bool) {L : ℕ} (e : Spine.Hinge L) :=
  let z := Tap.serial (pin e)
  pairWords (key z.1) (pairWords (rep z.2.1) (pairWords (rep z.2.2) (pairWords (rep 3) [l])))

theorem pinRead {e : ∀ x, Spine.Hinge (n x)} (p : Fast w (fun x => pivots (e x))) (l : Bool) :
    Fast w (fun x => pinCode l (e x)) := by
  have P {X : Type} {u : X → Word} {i j : X → ℕ} (f : Fin 6) (a : Len u i) (b : Len u j) :
      Fast u (fun x => pairWords (key f) (pairWords (rep (i x)) (pairWords (rep (j x))
       (pairWords (rep 3) [l])))) :=
    (Fast.const _).pair (a.pair (b.pair (Fast.const _)))
  apply bySum (i:=e) (c:=fun _ => sum key (prod key key)) (d:=fun _ => prod key key)
    (f:=fun _ i => pinCode l i) p
  · intro B u r v _ hv
    apply bySum (i:=v) (c:=fun _ => key) (d:=fun _ => prod key key)
      (f:=fun x i => pinCode (L:=n (r x)) l (.inl i)) hv
    · intro C y j i _ hi
      exact P 1 (Len.const 0) hi
    · intro C y j i _ hi
      exact P 0 (left hi) (right hi)
  · intro B u r v _ hv
    exact P 1 (Len.add (left hv) (Len.const 1)) (right hv)

theorem tiedRead {e : ∀ x, Spine.Hinge (n x + 3*m x)}
    (p : Fast w (fun x => pivots (e x))) (l : Bool) :
    Fast w (fun x => twigCode (Tap.endAt (Q x) (e x) l)) :=
  ((pinRead p l).pair (Fast.const (key (deviceNumber .hinge)))).pair
    (Fast.const (sum key key (Branch.tie l)))

end
end VertexMachine.Board
