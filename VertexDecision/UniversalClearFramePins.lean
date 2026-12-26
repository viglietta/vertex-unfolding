import VertexDecision.UniversalClearFrameCells

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

theorem step_mid {g k l t : Pt} (a : step g k) (b : step l t) (eq : g+k = l+t) :
    g = l ∧ k = t ∨ g = t ∧ k = l := by
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [step,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,Prod.ext_iff] at a b x y ⊢
  omega

theorem Rail.middle {e f : Rail u h Q}
    (a : Rail.start e + Rail.stop e = Rail.start f + Rail.stop f) : e = f := by
  rcases step_mid (Rail.adj e) (Rail.adj f) a with ⟨p,q⟩|⟨p,q⟩
  · apply Rail.injective (c:=false) (d:=false)
    simp only [Rail.tip,Bool.false_eq_true,ite_false,p,q]
  apply Rail.injective (c:=false) (d:=true)
  simp only [Rail.tip,Bool.false_eq_true,ite_false,ite_true,p,q]

theorem lattice_pin (h : 0 < u) (Q : Fin m → Equation (Fin n)) (t : Trunk.Tie (n+3*m)) :
    (Trunk.tie u t).map (Sum.inl) ∈ (Wire.frame u h Q).pins :=
  List.mem_append_left _ (List.mem_map_of_mem (Trunk.tie_mem u (Trunk.mouths Q) t).1)

theorem extra_pin (e : Wire.Extra u h Q) :
    Wire.tie u h e ∈ (Wire.frame u h Q).pins :=
  List.mem_append_right _ (List.mem_map_of_mem (show e ∈ faces (Wire.Extra u h Q) by simp [faces]))

theorem Rail.from_pin (e : Rail u h Q) {v : Block Q} (a : Block.cell v = Rail.start e) :
    Wire.contact (Block.face u h v) (Rail.face e) (Rail.tip e false) ∈ (Wire.frame u h Q).pins := by
  rcases e with k|s|l
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl (trunk k) : Block Q) from a)
    exact lattice_pin h Q (k,false)
  · have d : Block.face u h v = Wire.support u h s := by
      rw [Wire.support]
      split
      next hs =>
        have b : Rail.start (.inr (.inl s) : Rail u h Q) = Trunk.place s.1.host := by
          change Wire.fromAt s = s.1.port.point 46
          simp only [Wire.fromAt,Wire.orig,hs,ite_true,Wire.at_zero]
        obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl s.1.host : Block Q)
          from a.trans b)
        rfl
      next hs =>
        obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.up s hs) : Block Q)
          from a.trans (Wire.before s hs))
        rfl
    rw [d]
    exact extra_pin (.inl (s,false) : Wire.Extra u h Q)
  obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr (Wire.mouth l) : Block Q) from a)
  exact extra_pin (.inr l : Wire.Extra u h Q)

theorem Rail.to_pin (e : Rail u h Q) {v : Block Q} (a : Block.cell v = Rail.stop e) :
    Wire.contact (Rail.face e) (Block.face u h v) (Rail.tip e true) ∈ (Wire.frame u h Q).pins := by
  rcases e with k|s|l
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inl (crown k) : Block Q) from a)
    exact lattice_pin h Q (k,true)
  · obtain rfl := Block.injective (show Block.cell v = Block.cell (.inr s : Block Q) from a)
    exact extra_pin (.inl (s,true) : Wire.Extra u h Q)
  rcases v with g|t
  · exact (Outlet.off_grid (.inr l : Outlet.Joint u h Q) g a.symm).elim
  exact (Outlet.no_end t l a).elim

end VertexDecision.Universal.Distance
