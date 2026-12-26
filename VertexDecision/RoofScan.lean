import VertexDecision.TreeSelect
import VertexDecision.Roof

namespace VertexDecision.Scan

open Cap Relation

variable {T : Type} [DecidableEq T]

def rim (next : Side T → Side T) (v : T) :=
  (List.finRange 3).filterMap fun i =>
    let w := next (i,v)
    if w = (i,v) then none else some (Arc.mk w.2 v i)

def dualTable (next : Side T → Side T) (tiles : List T) := tiles.flatMap (rim next)

theorem table_size (next : Side T → Side T) (tiles : List T) :
    (dualTable next tiles).length ≤ tiles.length * 3 := by
  have b (v : T) : (rim next v).length ≤ 3 :=
    by unfold rim; exact (List.length_filterMap_le _ _).trans (by simp)
  induction tiles with
  | nil => simp [dualTable]
  | cons v t ih =>
    rw [dualTable,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    exact (Nat.add_le_add (b v) ih).trans_eq (Nat.add_comm _ _)

variable {V P : Type} (L : Outline V T P) (ts : List T)
  (all : ∀ v, v ∈ ts)

include all
theorem table_spec (x y : T) (j : Fin 3) :
    Arc.mk x y j ∈ dualTable L.mate ts ↔ L.across x y j := by
  constructor
  · intro h
    obtain ⟨v,_,k⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp k
    dsimp only at eq
    split at eq
    · contradiction
    next e =>
      obtain ⟨rfl,rfl,rfl⟩ := Arc.mk.inj (Option.some.inj eq)
      exact ⟨e,rfl⟩
  · rintro ⟨ne,h⟩
    refine List.mem_flatMap.mpr ⟨y,all y,List.mem_filterMap.mpr ⟨j,by simp,?_⟩⟩
    dsimp only
    rw [ite_eq_right ne,h]

variable [Fintype T] [Fintype P] (count : Fintype.card T + 2 = Fintype.card (Option P))

include count
theorem roofTree :
    let E := dualTable L.mate ts
    let G := tree L.root 0 E ts.length
    G.Tree ∧ L.Hits G (tag L.root 0 E ts.length) := by
  have h (v) : ReflTransGen (linked (dualTable L.mate ts)) L.root v := by
    refine ReflTransGen.mono ?_ _ _ (L.dual_connected count v)
    rintro x y ⟨i,m⟩
    exact ⟨i,(table_spec L ts all x y i).mpr m⟩
  have size : Fintype.card T ≤ ts.length := by
    have eq : ts.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
    rw [← Finset.card_univ,← eq]
    exact List.toFinset_card_le ts
  exact ⟨valid L.root 0 (dualTable L.mate ts) ts.length h size,fun i => ⟨rfl,(table_spec L ts all _ _ _).mp
    (selected L.root 0 (dualTable L.mate ts) ts.length h size i).1⟩⟩

end VertexDecision.Scan
