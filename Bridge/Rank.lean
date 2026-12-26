import Bridge.Net

namespace Bridge.Rank
open ConvexUnfolding.MaskAdapter

theorem orient (M : Mesh) (h : List Bool) (ok : check M h = true) :
    ∃ (rank child parent : Nat → Nat),
      (∀ e, e < M.edges.length → h.getD e false = true →
        ((child e = (edgeAt M e).face0 ∧ parent e = (edgeAt M e).face1) ∨
         (child e = (edgeAt M e).face1 ∧ parent e = (edgeAt M e).face0)) ∧
        rank (parent e) < rank (child e)) ∧
      ∀ i j, i < M.edges.length → h.getD i false = true →
        j < M.edges.length → h.getD j false = true → child i = child j → i = j := by
  let r := traversal M h
  have hr : RouteValid M h r := ((check_correct (K := Rat) M h).mp ok).2.1
  have inv := hr.2.2.2.2.2.2.1
  have links := hr.2.2.2.2.2.2.2.2.1
  let rank := sourceToOrder r
  let child := fun e =>
    let t := edgeAt M e
    if rank t.face0 < rank t.face1 then t.face1 else t.face0
  let parent := fun e =>
    let t := edgeAt M e
    if rank t.face0 < rank t.face1 then t.face0 else t.face1
  have orientEdge (e : Nat) (he : e < M.edges.length) (onEdge : h.getD e false = true) :
      rank (parent e) < rank (child e) ∧ (visitAt r (rank (child e))).edge = e := by
    obtain ⟨i,hip,hi,edge,_⟩ := route_edge_unique M h r hr e he onEdge
    obtain ⟨lt,_,_,hc⟩ := links i hip hi
    have ic := (inv i hi).2
    have ip := (inv _ (Nat.lt_trans lt hi)).2
    rw [edge] at hc
    rcases hc with ⟨hp,hc,_⟩ | ⟨hp,hc,_⟩
    · simp only [parent,child,rank,hp,hc,ip,ic,lt,↓reduceIte]
      exact ⟨trivial,edge⟩
    · have hn := Nat.not_lt.mpr (Nat.le_of_lt lt)
      simp only [parent,child,rank,hp,hc,ip,ic,hn,↓reduceIte]
      exact ⟨lt,edge⟩
  refine ⟨rank,child,parent,?_,?_⟩
  · intro e he onEdge
    refine ⟨?_, (orientEdge e he onEdge).1⟩
    simp only [child,parent]
    split
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
  · intro i j hi onI hj onJ eq
    have left := (orientEdge i hi onI).2
    rw [eq] at left
    exact left.symm.trans (orientEdge j hj onJ).2

end Bridge.Rank
