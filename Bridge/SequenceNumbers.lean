import Bridge.Sequence
import Bridge.Attachment

namespace Bridge.Sequence
open SingleCut Plan Padded ConvexUnfolding MaskAdapter
noncomputable section
variable {ι : Type} (d : Problem ι)

def names := Vertex.left :: Vertex.right :: order d

def rank (v : Point d) := by
  classical
  exact (names d).idxOf v

theorem valid_rank (v : Point d) : rank d v < (names d).length := by
  classical
  exact List.idxOf_lt_length_iff.mpr (listed d v)

theorem recover (v : Point d) : (names d)[rank d v]'(valid_rank d v) = v := by
  classical
  exact List.getElem_idxOf (valid_rank d v)

theorem onto (j : Nat) (hj : j < (names d).length) : rank d (names d)[j] = j := by
  classical
  exact (full d).idxOf_getElem j hj

def num (v : Point d) :=
  let i := rank d v
  if i < 2 then i else i + 1

theorem inject {v w : Point d} (eq : num d v = num d w) : v = w := by
  have same : rank d v = rank d w := by
    unfold num at eq
    dsimp only at eq
    split at eq <;> split at eq <;> omega
  calc
    v = (names d)[rank d v]'(valid_rank d v) := (recover d v).symm
    _ = (names d)[rank d w]'(valid_rank d w) := by simp only [same]
    _ = w := recover d w

theorem bound (v : Point d) : num d v < 3 + count d := by
  have h := valid_rank d v
  simp only [names,List.length_cons,length] at h
  unfold num
  dsimp only
  split <;> omega

theorem skip (v : Point d) : num d v ≠ 2 := by
  unfold num
  dsimp only
  split <;> omega

theorem cover (i : Nat) (hi : i < 3 + count d) (hne : i ≠ 2) :
    ∃ v, num d v = i := by
  let j := if i < 2 then i else i-1
  have hj : j < (names d).length := by
    simp only [names,List.length_cons,length]
    unfold j
    split <;> omega
  refine ⟨(names d)[j],?_⟩
  unfold num
  rw [onto]
  unfold j
  dsimp only
  split
  · rfl
  · split <;> omega

theorem left : num d .left = 0 := by
  have h : rank d .left = 0 := onto d 0 (by simp [names])
  simp [num,h]

theorem right : num d .right = 1 := by
  have h : rank d .right = 1 := onto d 1 (by simp [names])
  simp [num,h]

theorem first : num d .first = 3 := by
  have h : rank d .first = 2 := onto d 2 (by simp [names,order])
  simp [num,h]

def flags :=
  (List.replicate d.labels.length [false,false,true]).flatten ++
  List.replicate (2*(Slots.items d.cnf).length + (s d - groupCount d) + 1) false

theorem flags_count : 1 + (flags d).length + (flags d).count true = count d := by
  have repeat_count (n : Nat) :
      (List.replicate n [false,false,true]).flatten.length = 3*n ∧
      (List.replicate n [false,false,true]).flatten.count true = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [List.replicate_succ,ih]
      omega
  have pads := (sizes d).1
  have total := (sizes d).2.1
  unfold items at total
  obtain ⟨len,n⟩ := repeat_count d.labels.length
  have zeros (k : Nat) : (List.replicate k false).count true = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih]
  simp [flags,List.count_append,len,n,zeros]
  unfold groupCount at *
  omega

variable {m : Nat} (t : Labels d m) {M : Mesh} (F : Frame M)

theorem frame_size (shape : F.flags = flags d) : F.N = count d := by
  unfold Frame.N
  rw [shape,flags_count]

def Matches : Prop :=
  ∀ (e : Fin m) x y, ((t.row e).inside ∧
    Hinge.Pair (t.row e).ends.1 (t.row e).ends.2 x y) ↔
    (e.val ∈ F.patch.edges ∧ Hinge.Pair (F.index.left e.val) (F.index.right e.val) (num d x) (num d y))

def AtEdges : Prop :=
  ∀ e : Fin m,
    ((t.row e).inside ∧ e.val ∈ F.patch.edges ∧
      Hinge.Pair (F.index.left e.val) (F.index.right e.val)
        (num d (t.row e).ends.1) (num d (t.row e).ends.2)) ∨
    (¬ (t.row e).inside ∧ (e.val ∉ F.patch.edges ∨
      F.index.left e.val = 2 ∨ F.index.right e.val = 2))

theorem agree (facts : AtEdges d t F) : Matches d t F := by
  intro e x y
  have sx := skip d x
  have sy := skip d y
  have eq {u v} : num d u = num d v ↔ u = v := ⟨inject d,congrArg (num d)⟩
  rcases facts e with ⟨ins,mem,⟨a,b⟩|⟨a,b⟩⟩|⟨out,h⟩
  · simp only [ins,mem,true_and,Hinge.Pair,a,b,eq]
  · simp only [ins,mem,true_and,Hinge.Pair,a,b,eq]
    grind only
  · unfold Hinge.Pair
    grind only

def numbering (test : Masks.Mask m → Bool) (size : F.N = count d)
    (edges : Matches d t F) : Numbering (body d t test) F where
  num := num d
  inject := inject d
  index v := by
    rw [Bridge.Column.size]
    have hi := bound d v
    rw [← size] at hi
    unfold Frame.N at *
    omega
  skip := skip d
  cover i hi ne := by
    apply cover d i _ ne
    rw [Bridge.Column.size] at hi
    rw [← size]
    unfold Frame.N
    omega
  left := left d
  right := right d
  incidence := edges

end
end Bridge.Sequence
