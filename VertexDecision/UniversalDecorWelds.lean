import VertexDecision.UniversalExclusive

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

def pair (p : Pin F) := (p.src,p.dst)

def Aligned (P : List (Pin F)) (W : List (F × F)) :=
  ∃ L : List (Pin F), L.Sublist P ∧ L.map pair = W ∧ ∀ p ∈ L, p.left = p.right

variable {P P' : List (Pin F)} {W W' : List (F × F)}

theorem Aligned.empty (P : List (Pin F)) : Aligned P [] :=
  ⟨[],List.nil_sublist _,rfl,fun _ e => (List.not_mem_nil e).elim⟩

theorem Aligned.full (P : List (Pin F)) (f : ∀ p ∈ P, p.left = p.right) :
    Aligned P (P.map pair) := ⟨P,List.Sublist.refl _,rfl,f⟩

theorem Aligned.append (a : Aligned P W) (b : Aligned P' W') :
    Aligned (P++P') (W++W') := by
  obtain ⟨L,k,g,d⟩ := a
  obtain ⟨M,l,r,t⟩ := b
  exact ⟨L++M,k.append l,by rw [List.map_append,g,r],fun p h => (List.mem_append.mp h).elim (d p) (t p)⟩

theorem Aligned.push (a : Aligned P W) (f : F → G) :
    Aligned (P.map (Pin.map f)) (W.map (Prod.map f f)) := by
  obtain ⟨L,k,r,t⟩ := a
  refine ⟨L.map (Pin.map f),k.map _,?_,?_⟩
  · rw [← r,List.map_map,List.map_map]; rfl
  intro p hp
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp hp
  exact t _ g

theorem Aligned.packet {I : Type} (f : I → List (Pin F)) (g : I → List (F × F))
    (t : ∀ i, Aligned (f i) (g i)) (l : List I) :
    Aligned (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact Aligned.empty _
  | cons a l ih => exact (t a).append ih

theorem Aligned.order (a : Aligned P W) : W.Sublist (P.map pair) := by
  obtain ⟨L,k,r,_⟩ := a
  exact r ▸ k.map pair

theorem Aligned.pin (a : Aligned P W) (q : F × F) (b : q ∈ W) :
    ∃ p ∈ P, pair p = q ∧ p.left = p.right := by
  obtain ⟨L,k,r,t⟩ := a
  rw [← r] at b
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp b
  exact ⟨p,k.subset hp,rfl,t _ hp⟩

theorem socket {s : ℤ} {k : ℝ} (r : Bar.Mark s k) (v : XY) :
    Aligned (SocketBlock.board r v).pins (SocketBlock.board r v).welds := by
  let L := Bar.links.map (SocketBlock.seam s v false) ++ Bar.links.map (SocketBlock.seam s v true)
  refine ⟨L,((List.Sublist.refl L).cons _).cons _,?_,?_⟩
  · simp only [L,List.map_append,List.map_map]
    rfl
  intro p hp
  rcases List.mem_append.mp hp with a|a <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp a <;> rfl

theorem station (h : 0 < u) (z : Trace.Slot) (i : Fin 8) (t : Device) :
    let S := (Lattice.station u h z i t).data
    Aligned S.pins S.welds := by
  cases t with
  | check => exact Aligned.empty _
  | hinge => exact Aligned.empty _
  | bar l => exact socket (Bar.rhombus (if l then 10000000 else 0) (u^4) (by positivity)) _

theorem aligned (h : 0 < u) (Q : Fin n → Equation (Fin m)) :
    Aligned (Wire.route u h Q).board.pins (Wire.route u h Q).board.welds := by
  have a : Aligned (Wire.frame u h Q).pins (Wire.frame u h Q).welds := by
    have e : ((Wire.frame u h Q).pins.map pair) = (Wire.frame u h Q).welds := by
      simp only [Wire.frame,Wire.backbone,Trunk.board,List.map_append,List.map_map]
      rfl
    rw [← e]
    exact Aligned.full _ Outlet.same
  have b : Aligned (Lattice.layoutData u h Q).pins (Lattice.layoutData u h Q).welds :=
    Aligned.packet (Lattice.pinset u h) (Lattice.seamset u h) (fun p =>
      (station h p.val.port.slot p.val.port.num p.val.dev).push (Lattice.insertAt p)) (Lattice.jobs Q)
  apply ((a.push Sum.inl).append (b.push Sum.inr)).append
  let l := (Wire.route u h Q)
  let p := (faces (Lattice.LeadsOf u h Q)).map l.pin
  have x : ∀ t ∈ p, t.left = t.right := by
    intro t ht
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    rfl
  have w := Aligned.full p x
  simp only [p,List.map_map] at w
  exact w

end VertexDecision.Universal.Decor
