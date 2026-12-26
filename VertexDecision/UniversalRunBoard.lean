import VertexDecision.UniversalRunRows

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

open VertexDecision.Universal (Board Pin XY Short)
open VertexDecision.Trace.Build

def pointCode (p : XY) := pairWords (Binary.integer p.1) (Binary.integer p.2)

def pinCode {n : ℕ} (p : Pin (Fin n)) :=
  pairWords (Binary.number p.src.val) (pairWords (Binary.number p.dst.val)
    (pairWords (pointCode p.left) (pointCode p.right)))

def weldCode {n : ℕ} (p : Fin n × Fin n) :=
  pairWords (Binary.number p.1.val) (Binary.number p.2.val)

structure Data where
  n : ℕ
  D : VertexDecision.Universal.Board (Fin n)

namespace Data

def face (a : Data) (i : Fin a.n) := encodeList ((a.D.corners i).map pointCode)

def code (a : Data) := pairWords
  (encodeList ((List.finRange a.n).map a.face))
  (pairWords (encodeList (a.D.pins.map pinCode)) (encodeList (a.D.welds.map weldCode)))

def width (a : Data) := a.code.length + 1

def parameters (a : Data) := Counts.ofBoard a.D a.width a.width

def height (a : Data) := a.parameters.size

theorem exactHeight (a : Data) : a.height = a.D.limit a.width a.width := rfl

theorem cornersT : Rows code (fun a => List.finRange a.n) face := left (Fast.self code)

theorem pinsT : Rows code (fun a => a.D.pins) (fun _ => pinCode) :=
  left (right (Fast.self code))

theorem weldsT : Rows code (fun a => a.D.welds) (fun _ => weldCode) :=
  right (right (Fast.self code))

theorem parametersT : Fast code fun a => a.parameters.code rep := by
  have c : Len code fun a => Fintype.card (Fin a.n) :=
    changeNat (Rows.size cornersT) fun _ => by simp
  have d : Len code width := (Fast.self code).len.add (Len.const 1)
  exact c.pair (d.pair ((Rows.size pinsT).pair ((Rows.size weldsT).pair d)))

theorem heightT : Len code height := countT.via parameters parametersT

private theorem arityBound (v : List XY) :
    v.length ≤ (encodeList (v.map pointCode)).length := by
  induction v with
  | nil => simp
  | cons a v h =>
    rw [List.length_cons,List.map_cons,encodeList,pairWords_length]
    omega

theorem faceSize (a : Data) (i : Fin a.n) : (a.face i).length ≤ a.width := by
  have u := Param.edgeLimit (List.finRange a.n) a.face (List.mem_finRange i)
  rw [width,code,pairWords_length]
  omega

theorem arity (a : Data) (i : Fin a.n) : (a.D.corners i).length ≤ a.width :=
  (arityBound (a.D.corners i)).trans (a.faceSize i)

private theorem within {p : XY} {l : ℕ} (s : (pointCode p).length ≤ l) : Short l p := by
  have h (z : ℤ) (e : RealSystem.Circuit.digits z ≤ l) : |z| < 2^l :=
    (RealSystem.Circuit.digits_bound z).trans_le (pow_le_pow_right₀ (by norm_num) e)
  rw [pointCode,pairWords_length,Binary.integer_length,Binary.integer_length] at s
  exact ⟨h _ (by omega),h _ (by omega)⟩

theorem small (a : Data) : a.D.Small a.width := by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · intro i p hp
    have h := Param.edgeLimit (a.D.corners i) pointCode hp
    have q := a.faceSize i
    unfold face at q
    apply within
    omega
  intro p hp
  have h := Param.edgeLimit a.D.pins pinCode hp
  simp only [pinCode,pairWords_length] at h
  constructor <;> apply within <;> simp only [width,code,pairWords_length] <;> omega

theorem recover (a : Data) {root : Fin a.n} {M : Fin a.n → Motion}
    (c : ∀ i, Relation.ReflTransGen a.D.adj root i) (h : a.D.near a.height M) :
    ∃ N, a.D.rigid N :=
  Board.recover a.small a.arity c (a.exactHeight ▸ Nat.le_add_right _ 3) h

end Data

end
end VertexMachine.UniversalRun

