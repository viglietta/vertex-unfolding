import VertexDecision.SearchTime
import VertexDecision.Genealogy

namespace VertexDecision.Scan
open Relation Cap

variable {U K R : Type}

def pins (G : Links U K) (pin : K ⊕ K → R) (es : List K) :=
  es.flatMap fun i =>
  [Arc.mk (G.left i) (G.right i) (pin (.inr i),pin (.inl i)),
   Arc.mk (G.right i) (G.left i) (pin (.inl i),pin (.inr i))]

theorem pins_size (G : Links U K) (pin : K ⊕ K → R) (es : List K) :
    (pins G pin es).length = 2*es.length := by
  induction es with
  | nil => simp [pins]
  | cons i es ih =>
    rw [List.length_cons,Nat.mul_succ,pins,List.flatMap_cons,List.length_append]
    exact (congrArg (2+·) ih).trans (Nat.add_comm _ _)

variable (A : Pins U K R) (o : R) (es : List K)

theorem connected (all : ∀ i, i ∈ es) (v : U) :
    ReflTransGen (linked (pins A.graph A.pin es)) (A.owner o) v := by
  refine ReflTransGen.mono ?_ _ _ (A.tree.1 (A.owner o) v)
  rintro a b ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,List.mem_flatMap.mpr ⟨i,all i,List.mem_cons_self⟩⟩
  · exact ⟨_,List.mem_flatMap.mpr ⟨i,all i,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem tagged {a b : U} {x y : R}
    (m : Arc.mk a b (x,y) ∈ pins A.graph A.pin es) :
    A.owner x = b ∧ A.owner y = a ∧ A.point x = A.point y := by
  obtain ⟨i,_,k⟩ := List.mem_flatMap.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false,Arc.mk.injEq,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨A.second i,A.first i,(A.joint i).symm⟩
  · exact ⟨A.first i,A.second i,A.joint i⟩

variable [DecidableEq U] [Fintype U] [Fintype K]

def pathInfo (x : U) :=
  if x = A.owner o then (0,A.owner o,(o,o))
  else record (A.owner o) (o,o) (pins A.graph A.pin es) (es.length+1) x

theorem rooted (all : ∀ i, i ∈ es) :
    ∃ p : A.Ancestry, p.root = A.owner o ∧
      ∀ x, (p.depth x,p.prev x,p.entry x,p.port x) = pathInfo A o es x := by
  have cover : Fintype.card K ≤ es.length := by
    classical
    have eq : es.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
    rw [← Finset.card_univ,← eq]
    exact List.toFinset_card_le _
  have enough : Fintype.card U ≤ es.length+1 := by
    rw [← A.graph.tree_card (A.owner o) A.tree]
    omega
  let info := pathInfo A o es
  have ok (x) :
      A.owner (info x).2.2.1 = x ∧ A.owner (info x).2.2.2 = (info x).2.1 ∧
      A.point (info x).2.2.1 = A.point (info x).2.2.2 ∧
      (x ≠ A.owner o → (info (info x).2.1).1 < (info x).1) := by
    by_cases e : x = A.owner o
    · subst x
      simp [info,pathInfo]
    let r := A.owner o
    let E := pins A.graph A.pin es
    let n := es.length+1
    have s := selected r (o,o) E n (connected A o es all) enough ⟨x,e⟩
    have t := tagged A es s.1
    have eq : info x = record r (o,o) E n x := by simp [info,pathInfo,e,r,E,n]
    rw [eq]
    refine ⟨t.1,t.2.1,t.2.2,fun _ => ?_⟩
    refine lt_of_le_of_lt ?_ s.2
    unfold info pathInfo
    split
    · exact Nat.zero_le _
    · exact le_rfl
  exact ⟨⟨A.owner o,fun x => (info x).1,fun x => (info x).2.1,
    fun x => (info x).2.2.1, fun x => (info x).2.2.2,
    fun x => (ok x).1,fun x => (ok x).2.1,fun x => (ok x).2.2.1,
    fun x => (ok x).2.2.2⟩,rfl,fun _ => rfl⟩

end VertexDecision.Scan
