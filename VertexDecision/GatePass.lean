import VertexDecision.CircuitPlan

namespace VertexDecision.Restrict
open VertexDecision.Array RealSystem

variable {V : Type} [DecidableEq V]

def probe (x : V) : List V → ℕ × ℕ
  | [] => (0,0)
  | y::ys =>
    let r := probe x ys
    (if y = x then 0 else r.1+1,r.2+1)

theorem probe_eq (x : V) (l : List V) : probe x l = (l.idxOf x,l.length) := by
  induction l with
  | nil => simp [probe]
  | cons y ys ih =>
    rw [probe,ih,List.idxOf_cons,List.length_cons]
    by_cases e : x = y
    · simp [e]
    · simp [e,Ne.symm e]

variable (l : List V) (h : covers l)

def indexOne (x : V) : Fin l.length × ℕ :=
  let t := probe x l
  ⟨⟨t.1,by
    dsimp only [t]
    rw [probe_eq]
    exact List.idxOf_lt_length_of_mem (h x)⟩,t.2⟩

theorem one_eq (x : V) : indexOne l h x = (idAt l h x,l.length) := by
  apply Prod.ext
  · apply Fin.ext
    exact congrArg Prod.fst (probe_eq x l)
  · change (probe x l).2 = l.length
    rw [probe_eq]

def replace : Equation V → Equation (Fin l.length) × ℕ
  | .one x =>
    let a := indexOne l h x
    (.one a.1,a.2)
  | .add x y z =>
    let a := indexOne l h x
    let b := indexOne l h y
    let c := indexOne l h z
    (.add a.1 b.1 c.1,a.2+b.2+c.2)
  | .inv x y =>
    let a := indexOne l h x
    let b := indexOne l h y
    (.inv a.1 b.1,a.2+b.2)

def numberAll : List (Equation V) → List (Equation (Fin l.length)) × ℕ
  | [] => ([],0)
  | e::es =>
    let r := replace l h e
    let t := numberAll es
    (r.1::t.1,r.2+t.2)

theorem replace_ok (e : Equation V) :
    (replace l h e).1 = rename (idAt l h) e ∧ (replace l h e).2 ≤ 3*l.length := by
  cases e <;> simp only [replace,one_eq,rename] <;> exact ⟨trivial,by omega⟩

theorem numberAll_ok (G : List (Equation V)) :
    (numberAll l h G).1 = G.map (rename (idAt l h)) ∧
    (numberAll l h G).2 ≤ G.length*(3*l.length) := by
  induction G with
  | nil => simp [numberAll]
  | cons x xs ih =>
    obtain ⟨e,a⟩ := replace_ok l h x
    simp only [numberAll,e,ih.1,List.map_cons,List.length_cons]
    rw [Nat.succ_mul]
    exact ⟨trivial,by omega⟩

end VertexDecision.Restrict
