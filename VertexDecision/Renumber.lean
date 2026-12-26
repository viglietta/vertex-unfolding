import VertexDecision.Restrict
import VertexDecision.Forward

namespace VertexDecision.Restrict
open VertexDecision.Array RealSystem

variable {V W I : Type} {m n : ℕ} {s : ℝ}

def rename (p : V → W) : Equation V → Equation W
  | .one a => .one (p a)
  | .add a b c => .add (p a) (p b) (p c)
  | .inv a b => .inv (p a) (p b)

theorem rename_holds (p : V → W) (e : Equation V) (Y : W → ℝ) :
    (rename p e).holds Y ↔ e.holds (Y ∘ p) := by cases e <;> rfl

theorem reindex_iff (E : I → Equation V) (p : V → W) (q : W → V)
    (left : Function.LeftInverse q p) : Satisfiable (rename p ∘ E) ↔ Satisfiable E := by
  constructor
  · rintro ⟨Y,ok,sat⟩
    exact ⟨Y ∘ p,fun j => ok _,fun i => (rename_holds p _ Y).mp (sat i)⟩
  · rintro ⟨X,ok,sat⟩
    refine ⟨X ∘ q,fun j => ok _,?_⟩
    intro i
    apply (rename_holds p _ _).mpr
    have h : (X ∘ q) ∘ p = X := funext fun x => congrArg X (left x)
    rw [h]
    exact sat i

def merge (xs : List V) (ys : List W) : List (V ⊕ W) := xs.map Sum.inl ++ ys.map Sum.inr

def cross (xs : List V) (ys : List W) : List (V × W) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

def covers (xs : List V) := ∀ x, x ∈ xs

theorem covers.merge {xs : List V} {ys : List W} (a : covers xs) (b : covers ys) :
    covers (merge xs ys) := by
  rintro (x|y)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,a x,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,b y,rfl⟩)

theorem covers.cross {xs : List V} {ys : List W} (a : covers xs) (b : covers ys) :
    covers (cross xs ys) := by
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨_,a x,List.mem_map.mpr ⟨_,b y,rfl⟩⟩

theorem merge_size (xs : List V) (ys : List W) :
    (merge xs ys).length = xs.length + ys.length := by simp [merge]

theorem cross_size (xs : List V) (ys : List W) :
    (cross xs ys).length = xs.length * ys.length := by
  unfold cross
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,add_mul,add_comm]

def flags := [false,true]
def sqList := List.finRange 11
def pairList := merge (List.finRange 7) (cross flags sqList)
def auxList : List Aux := none :: (cross flags pairList).map some
def tickList : List Tick := merge flags sqList

def names (xs : List V) (m n : ℕ) : List (Var V m n) :=
  merge (List.finRange 5)
    (merge (cross xs flags)
      (merge (List.finRange (n+1))
        (merge (cross (List.finRange n) tickList) (cross (List.finRange m) auxList))))

theorem names_cover {xs : List V} (a : covers xs) (m n : ℕ) : covers (names xs m n) := by
  have bf : covers flags := by intro z; cases z <;> simp [flags]
  have fr (k : ℕ) : covers (List.finRange k) := by intro i; simp
  have pairs : covers pairList := (fr 7).merge (bf.cross (fr 11))
  have aux : covers auxList := by
    rintro (_|x)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,bf.cross pairs x,rfl⟩)
  exact (fr 5).merge ((a.cross bf).merge ((fr (n+1)).merge
    (((fr n).cross (bf.merge (fr 11))).merge ((fr m).cross aux))))

def columns (v m n : ℕ) := 6+2*v+14*n+59*m

theorem names_size (xs : List V) (m n : ℕ) :
    (names xs m n).length = columns xs.length m n := by
  simp only [names,tickList,auxList,pairList,sqList,merge_size,cross_size,
    List.length_cons,List.length_map,List.length_finRange,flags,List.length_nil,columns]
  ring

def idAt [DecidableEq V] (xs : List V) (a : covers xs) (x : V) : Fin xs.length :=
  ⟨xs.idxOf x,List.idxOf_lt_length_iff.mpr (a x)⟩

theorem idAt_spec [DecidableEq V] (xs : List V) (a : covers xs) :
    Function.LeftInverse xs.get (idAt xs a) := by
  intro x
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (a x))

local instance varEq [DecidableEq V] : DecidableEq (Var V m n) := by
  letI a : DecidableEq Aux := inferInstance
  letI b : DecidableEq Tick := inferInstance
  letI q : DecidableEq ((Fin n × Tick) ⊕ (Fin m × Aux)) := inferInstance
  letI r : DecidableEq (Fin (n+1) ⊕ (Fin n × Tick) ⊕ (Fin m × Aux)) := inferInstance
  unfold Var
  infer_instance

def instances [DecidableEq V] (xs : List V) (a : covers xs) (G : List (Gate V)) (n : ℕ) :
    Fin (compileWith xs G n).length → Equation (Fin (names xs G.length n).length) :=
  rename (idAt _ (names_cover a _ _)) ∘ (compileWith xs G n).get

theorem instances_iff [DecidableEq V] (xs : List V) (a : covers xs) (G : List (Gate V))
    (n : ℕ) (pos : 0 < s) (small : s ≤ 1/10000) :
    (∃ w, Solves G w ∧ Bounded w ((2:ℝ)^(2^n))) ↔
      ∃ F, Passed (instances xs a G n) s (s^4) F := by
  rw [←fixed_scale s pos small,instances]
  rw [reindex_iff _ _ _ (idAt_spec _ _)]
  exact (compileWith_iff a G n).symm

def sideBound (v m n : ℕ) := 24+5*v+56*n+239*m

theorem instances_size (xs : List V) (G : List (Gate V)) (n : ℕ) :
    (names xs G.length n).length + 3*(compileWith xs G n).length ≤
      sideBound xs.length G.length n := by
  rw [names_size]
  unfold columns sideBound
  have := compileWith_length xs G n
  omega

noncomputable def indexed [Fintype V] (G : List (Gate V)) (n : ℕ) :=
  rename (Fintype.equivFin (Var V G.length n)) ∘ (compile G n).get

theorem indexed_iff [Fintype V] (G : List (Gate V)) (n : ℕ)
    (pos : 0 < s) (small : s ≤ 1/10000) :
    (∃ w, Solves G w ∧ Bounded w ((2:ℝ)^(2^n))) ↔
      ∃ F, Passed (indexed G n) s (s^4) F := by
  rw [←fixed_scale s pos small,indexed]
  let e := Fintype.equivFin (Var V G.length n)
  rw [reindex_iff _ e e.symm (fun j => e.symm_apply_apply j)]
  exact (compile_iff G n).symm

theorem indexed_size [Fintype V] (G : List (Gate V)) (n : ℕ) :
    Fintype.card (Var V G.length n) + 3*(compile G n).length ≤
      sideBound (Fintype.card V) G.length n := by
  rw [card]
  unfold sideBound
  have := compile_length G n
  omega

end VertexDecision.Restrict
