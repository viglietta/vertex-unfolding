import VertexDecision.UniversalExclusiveList

noncomputable section
namespace VertexDecision.Universal.Exclusive
open Flare Bar Bar.Node SocketBlock SocketBlock.Piece

variable {s : ℤ} {k : ℝ} {p q : XY} {r : Mark s k}

theorem rails : Function.Injective joint := by
  suffices h : ∀ i j, joint i = joint j → i = j from fun i j => h i j
  decide +kernel

theorem axis_free (i : Node) : joint i ≠ (0,0) := by
  revert i
  decide +kernel

theorem posts (up : Bool) : Function.Injective (post up) := by
  cases up
  · exact rails
  intro i j h
  apply rails
  simp [post,upside] at h
  exact Prod.ext h.1 h.2

theorem zoom_inj (hs : 0 < s) (p : XY) : Function.Injective (point s p) := by
  intro a b e
  simp only [point,Prod.mk.injEq,add_right_inj,mul_right_inj' hs.ne'] at e
  exact Prod.ext e.1 e.2

def bank (s : ℤ) (p : XY) (b : Bool) := links.map (seam s p b)

theorem bank_ok (hs : 0 < s) (p : XY) (b : Bool) : Clear (bank s p b) := by
  apply homogeneous
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rfl
  · intro v hv e
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hv
    have f : parent i = i := (rack.inj e).2
    have lt := desc i ((member i).mp h)
    rw [f] at lt
    exact lt_irrefl _ lt
  rw [bank,List.map_map]
  have inj : Function.Injective (Pin.left ∘ seam s p b) :=
    (zoom_inj hs (center s p b)).comp (posts b)
  exact List.Nodup.map inj (by decide +kernel)

theorem slot_bank (s : ℤ) (p : XY) (b : Bool) (x : Piece × XY)
    (w : x ∈ slots (bank s p b)) :
    (∃ j, x.1 = rack b j) ∧
    (∃ i, i ≠ stem ∧ x.2 = point s (center s p b) (post b i)) := by
  obtain ⟨v,h,a⟩ := slot_iff.mp w
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rcases a with rfl|rfl <;> exact ⟨⟨_,rfl⟩,⟨i,(member i).mp hi,rfl⟩⟩

theorem bank_sep (s : ℤ) (p : XY) (x : Piece × XY)
    (w : x ∈ slots (bank s p false)) (v : x ∈ slots (bank s p true)) : False := by
  obtain ⟨i,h⟩ := (slot_bank _ _ _ x w).1
  obtain ⟨j,k⟩ := (slot_bank _ _ _ x v).1
  exact Bool.false_ne_true (rack.inj (h.symm.trans k)).1

theorem stick_ne (hs : 0 < s) (r : Mark s k) : r.origin ≠ r.tip := by
  intro e
  have h := r.length
  rw [e,sub_self] at h
  have pos : 0 < units s := by unfold units; positivity
  have v : 0 < units s ^ 2 * (10000+k^2) := by positivity
  rw [← h] at v
  simp [sq2,dot2] at v

theorem ends_free (hs : 0 < s) (r : Mark s k) (p : XY) :
    Clear [base r p,tip r] := by
  simp [Clear,slots,ends,base,tip,stick_ne hs r]

theorem avoids_bank (hs : 0 < s) (r : Mark s k) (p : XY) (b : Bool)
    (x : Piece × XY) (w : x ∈ slots [base r p,tip r]) (v : x ∈ slots (bank s p b)) : False := by
  obtain ⟨⟨j,h⟩,⟨i,_,e⟩⟩ := slot_bank _ _ _ x v
  simp [slots,ends,base,tip] at w
  rcases w with rfl|rfl|rfl|rfl <;> try contradiction
  obtain rfl := (rack.inj h).1
  have eq : point s (center s p false) (0,0) = p := by simp [point,center]
  exact axis_free i (zoom_inj hs _ (e.symm.trans eq.symm))

theorem socket (hs : 0 < s) (r : Mark s k) (p : XY) : Clear (board r p).pins := by
  apply Clear.append (ends_free hs r p)
    ((bank_ok hs p false).append (bank_ok hs p true) (bank_sep s p))
  intro x w v
  rw [slots,List.flatMap_append] at v
  rcases List.mem_append.mp v with a|a
  · exact avoids_bank hs r p false x w a
  exact avoids_bank hs r p true x w a

theorem free_post (hs : 0 < s) (r : Mark s k) (p : XY) (b : Bool) :
    (rack b stem,point s (center s p b) (post b stem)) ∉ slots (board r p).pins := by
  intro h
  change _ ∈ slots ([base r p,tip r] ++ (bank s p false ++ bank s p true)) at h
  simp only [slots,List.flatMap_append,List.mem_append] at h
  have ok (a : Bool) : (rack b stem,point s (center s p b) (post b stem)) ∉
      slots (bank s p a) := by
    intro w
    obtain ⟨⟨j,i⟩,⟨t,k,e⟩⟩ := slot_bank _ _ _ _ w
    obtain rfl := (rack.inj i).1
    exact k (posts _ (zoom_inj hs _ e.symm))
  rcases h with z|z|z
  · simp [ends,base,tip] at z
  · exact ok false z
  exact ok true z

end VertexDecision.Universal.Exclusive
