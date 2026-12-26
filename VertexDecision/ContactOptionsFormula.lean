import VertexDecision.ContactOptionsLayout

namespace VertexDecision.ContactOptions.Printer
open Flare StrictTree ETR

abbrev Slot (F V : Type) := (F × F) ⊕ (F × V) ⊕ (F × F × V)
abbrev Vars (F V : Type) := Names F V ⊕ F ⊕ (F × F) ⊕ (Slot F V × Fin 3)
abbrev Atom (F V : Type) := Term (Vars F V)
abbrev Test (F V : Type) := Formula (Vars F V)

variable {F V : Type}

def project (s : Slot F V) (i : F) (v : V) : Atom F V :=
  .add (.mul (.var (.inr (.inr (.inr (s,0))))) (.var (.inl (.inl (i,v,false)))))
    (.mul (.var (.inr (.inr (.inr (s,1))))) (.var (.inl (.inl (i,v,true)))))

def cut (s : Slot F V) : Atom F V := .var (.inr (.inr (.inr (s,2))))

def separate (s : Slot F V) (i j : F) (a b : List V) : Test F V :=
  .and (allOf a fun v => .lt (project s i v) (cut s))
    (allOf b fun v => .lt (cut s) (project s j v))

def equal (i j : F) (v : V) : Test F V :=
  .and (.eq (.var (.inl (.inl (i,v,false)))) (.var (.inl (.inl (j,v,false)))))
    (.eq (.var (.inl (.inl (i,v,true)))) (.var (.inl (.inl (j,v,true)))))

def height (i : F) : Atom F V := .var (.inr (.inl i))
def flag (i j : F) : Atom F V := .var (.inr (.inr (.inl (i,j))))
def yes (i j : F) : Test F V := .lt (.int 0) (flag i j)
def no (i j : F) : Test F V := .le (flag i j) (.int 0)

variable [DecidableEq F] [DecidableEq V] (fs : List F) (vs : F → List V)

def others (i : F) (v : V) := (vs i).filter (fun w => decide (w ≠ v))
def common (i j : F) := (vs i).filter (fun v => decide (v ∈ vs j))

def slot : Slot F V → Test F V
  | .inl (i,j) => separate (.inl (i,j)) i j (vs i) (vs j)
  | .inr (.inl (i,v)) => separate (.inr (.inl (i,v))) i i (others vs i v) [v]
  | .inr (.inr (i,j,v)) => separate (.inr (.inr (i,j,v))) i j (others vs i v) (vs j)

def vertices : Test F V :=
  allOf fs fun i => allOf (vs i) fun v =>
    .and (.const (decide (others vs i v ≠ []))) (slot vs (.inr (.inl (i,v))))

def pins : Test F V :=
  allOf fs fun i => allOf fs fun j =>
    .or (.const (decide (i = j))) (.or (slot vs (.inl (i,j)))
      (someOf (common vs i j) fun v => .and (equal i j v)
        (.and (slot vs (.inr (.inr (i,j,v)))) (slot vs (.inr (.inr (j,i,v)))))))

def arrows (root : F) : Test F V :=
  .and (allOf fs fun i => .or (.const (decide (i = root))) (someOf fs (yes i)))
    (.and (allOf fs fun i => allOf fs fun j =>
      .or (no i j) (.and (.const (decide (i ≠ root))) (.and (.lt (height j) (height i))
        (someOf (common vs i j) (equal i j)))))
      (.and (allOf fs fun i => allOf fs fun j => allOf fs fun k =>
        .or (no i j) (.or (no i k) (.const (decide (j = k)))))
        (allOf fs fun i => allOf fs fun j => .or (.const (decide (i = j)))
          (.or (yes i j) (.or (yes j i) (slot vs (.inl (i,j))))))))

def extra (points tree : Bool) : Test F V :=
  .and (vertices fs vs) (.and (.or (.const (!points)) (pins fs vs))
    (.or (.const (!tree)) (someOf fs (arrows fs vs))))

def build (pos : V → Point) (root : F) (points tree : Bool) : Test F V :=
  .and ((compile fs vs pos root).mapVars Sum.inl) (extra fs vs points tree)

noncomputable section

def coords (w : Vars F V → ℝ) := g (w ∘ Sum.inl)
def level (w : Vars F V → ℝ) (i : F) := w (.inr (.inl i))
def mark (w : Vars F V → ℝ) (i j : F) := w (.inr (.inr (.inl (i,j))))
def normal (w : Vars F V → ℝ) (s : Slot F V) : V2 :=
  (w (.inr (.inr (.inr (s,0)))),w (.inr (.inr (.inr (s,1)))))
def bound (w : Vars F V → ℝ) (s : Slot F V) := w (.inr (.inr (.inr (s,2))))

def pair (u : F → V → Prop) (z : F → V → V2) : Slot F V → Set V2 × Set V2
  | .inl (i,j) => (StrictTree.corners u z i,StrictTree.corners u z j)
  | .inr (.inl (i,v)) => (rest u z i v,{z i v})
  | .inr (.inr (i,j,v)) => (rest u z i v,StrictTree.corners u z j)

def Holds (sets : Set V2 × Set V2) (n : V2) (t : ℝ) : Prop :=
  (∀ x ∈ sets.1, dot2 n x < t) ∧ (∀ x ∈ sets.2, t < dot2 n x)

def Feasible (u : F → V → Prop) (z : F → V → V2) (s : Slot F V) : Prop :=
  Gap (pair u z s).1 (pair u z s).2

variable (w : Vars F V → ℝ)

omit [DecidableEq F] [DecidableEq V] in
theorem eval_separate (s : Slot F V) (i j : F) (a b : List V) :
    (separate s i j a b).eval w ↔
    (∀ v ∈ a, dot2 (normal w s) (coords w i v) < bound w s) ∧
    (∀ v ∈ b, bound w s < dot2 (normal w s) (coords w j v)) := by
  rw [separate,Formula.eval,eval_all,eval_all]
  rfl

omit [DecidableEq F] in
theorem eval_slot (s : Slot F V) : (slot vs s).eval w ↔
    Holds (pair (uses vs) (coords w) s) (normal w s) (bound w s) := by
  rcases s with ⟨i,j⟩|⟨i,v⟩|⟨i,j,v⟩ <;>
    simp only [slot,eval_separate,pair,Holds,rest,StrictTree.corners,Set.forall_mem_image,
      Set.mem_ofPred_eq,Set.forall_mem_singleton,others,List.mem_filter,decide_eq_true_eq,
      uses,List.forall_mem_singleton]

omit [DecidableEq F] [DecidableEq V] in
theorem eval_equal (i j : F) (v : V) :
    (equal i j v).eval w ↔ coords w i v = coords w j v := by
  simp only [equal,Formula.eval,coords,g,value,Prod.mk.injEq]
  rfl

omit [DecidableEq F] [DecidableEq V] in
theorem eval_yes (i j : F) : (yes i j).eval w ↔ 0 < mark w i j := by
  simp [yes,flag,Formula.eval,Term.eval,mark]

omit [DecidableEq F] [DecidableEq V] in
theorem eval_no (i j : F) : (no i j).eval w ↔ ¬0 < mark w i j := by
  simp [no,flag,Formula.eval,Term.eval,mark]

omit [DecidableEq F] in
theorem eval_common (i j : F) :
    (someOf (common vs i j) (equal i j)).eval w ↔ contact (uses vs) (coords w) i j := by
  simp only [eval_some,common,List.mem_filter,eval_equal,decide_eq_true_eq,contact,uses,and_assoc]

omit [DecidableEq F] in
theorem nonempty (i : F) (v : V) :
    others vs i v ≠ [] ↔ (rest (uses vs) (coords w) i v).Nonempty := by
  have h (l : List V) : l ≠ [] ↔ ∃ x, x ∈ l := by
    cases l with
    | nil => simp
    | cons a l => exact ⟨fun _ => ⟨a,by simp⟩,fun _ => by simp⟩
  rw [h,rest,Set.image_nonempty]
  simp only [others,List.mem_filter,decide_eq_true_eq,uses,Set.Nonempty,Set.mem_ofPred_eq]

def Raw (u : F → V → Prop) (z : F → V → V2) (r : F → ℝ) (b : F → F → ℝ)
    (points tree : Bool) (h : Slot F V → Prop) : Prop :=
  (∀ i v, u i v → (rest u z i v).Nonempty ∧ h (.inr (.inl (i,v)))) ∧
  (points = true → ∀ i j, i ≠ j → h (.inl (i,j)) ∨
    ∃ v, Link u z i j v ∧ h (.inr (.inr (i,j,v))) ∧ h (.inr (.inr (j,i,v)))) ∧
  (tree = true → ∃ root,
    (∀ i, i ≠ root → ∃ j, 0 < b i j) ∧
    (∀ i j, 0 < b i j → i ≠ root ∧ r j < r i ∧ contact u z i j) ∧
    (∀ i j k, 0 < b i j → 0 < b i k → j = k) ∧
    (∀ i j, i ≠ j → 0 < b i j ∨ 0 < b j i ∨ h (.inl (i,j))))

omit [DecidableEq F] [DecidableEq V] in
theorem raw_mono {u : F → V → Prop} {z : F → V → V2} {r : F → ℝ} {b : F → F → ℝ}
    {points tree : Bool} {h k : Slot F V → Prop} (sub : ∀ s, h s → k s)
    (t : Raw u z r b points tree h) : Raw u z r b points tree k := by
  obtain ⟨a,c,d⟩ := t
  refine ⟨fun i v e => ⟨(a i v e).1,sub _ (a i v e).2⟩,?_,?_⟩
  · intro p i j ne
    rcases c p i j ne with f|⟨v,l,m,n⟩
    · exact .inl (sub _ f)
    exact .inr ⟨v,l,sub _ m,sub _ n⟩
  intro tr
  obtain ⟨root,e,f,g,t⟩ := d tr
  exact ⟨root,e,f,g,fun i j ne => (t i j ne).imp_right (Or.imp_right (sub _))⟩

variable (full : ∀ i, i ∈ fs)
include full

omit [DecidableEq F] in
theorem eval_vertices : (vertices fs vs).eval w ↔
    ∀ i v, uses vs i v → (rest (uses vs) (coords w) i v).Nonempty ∧
      (slot vs (.inr (.inl (i,v)))).eval w := by
  simp only [vertices,eval_all,full,true_implies,Formula.eval,decide_eq_true_eq,
    nonempty vs w,uses]

theorem eval_pins : (pins fs vs).eval w ↔
    ∀ i j, i ≠ j → (slot vs (.inl (i,j))).eval w ∨
    ∃ v, Link (uses vs) (coords w) i j v ∧
      (slot vs (.inr (.inr (i,j,v)))).eval w ∧ (slot vs (.inr (.inr (j,i,v)))).eval w := by
  simp only [pins,eval_all,full,true_implies,Formula.eval,decide_eq_true_eq,
    eval_some,common,List.mem_filter,eval_equal,uses,Link,and_assoc,
    ne_eq,or_iff_not_imp_left]

theorem eval_arrows (root : F) : (arrows fs vs root).eval w ↔
    (∀ i, i ≠ root → ∃ j, 0 < mark w i j) ∧
    (∀ i j, 0 < mark w i j → i ≠ root ∧ level w j < level w i ∧
      contact (uses vs) (coords w) i j) ∧
    (∀ i j k, 0 < mark w i j → 0 < mark w i k → j = k) ∧
    (∀ i j, i ≠ j → 0 < mark w i j ∨ 0 < mark w j i ∨ (slot vs (.inl (i,j))).eval w) := by
  simp only [arrows,Formula.eval,eval_all,full,true_implies,eval_yes,eval_no,
    eval_some,common,List.mem_filter,eval_equal,contact,uses,and_assoc,true_and,
    decide_eq_true_eq,or_iff_not_imp_left,
    not_not,ne_eq,height,Term.eval,level]

theorem eval_extra (points tree : Bool) :
    (extra fs vs points tree).eval w ↔
    Raw (uses vs) (coords w) (level w) (mark w) points tree (fun s => (slot vs s).eval w) := by
  simp only [extra,Formula.eval,eval_vertices fs vs w full,eval_pins fs vs w full,eval_some,
    full,true_and,eval_arrows fs vs w full,Raw,Bool.not_eq_true,or_iff_not_imp_left,
    show ∀ x : Bool, ((!x) = false) ↔ x = true from by decide]

end
end VertexDecision.ContactOptions.Printer
