import VertexDecision.UniversalFabricRim

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Tilt

variable {p q : Pt} {e : step p q} {flip : Bool} {L : ℚ} {u : ℤ}

def rev (b : Bool) (i : Fin 10) := if b then Fin.rev i else i

theorem rev_twice (b : Bool) (i : Fin 10) : rev b (rev b i) = i := by
  cases b <;> simp [rev]

def spot (p q : Pt) (flip : Bool) (L : ℚ) (i : Fin 10) :=
  coord p q flip L (Stock.base L (rev flip i))

theorem spot_real (e : step p q) (flip : Bool) (big : (40000:ℚ) ≤ L) (i : Fin 10) :
    real2 (spot p q flip L i) = shape e flip L i := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  rw [spot,coord_real e,Stock.base_real]
  change image e flip flip (offset p q) L (peg L (rev flip i)) = _
  rw [shift _ _ _ b]
  exact congrArg _ (rev_twice flip i)

theorem spot_mem (p q : Pt) (flip : Bool) (L : ℚ) (i : Fin 10) :
    spot p q flip L i ∈ rim p q flip L :=
  List.mem_map.mpr ⟨_,List.mem_reverse.mpr
    (List.mem_map.mpr ⟨rev flip i,List.mem_finRange _,rfl⟩),rfl⟩

theorem distinct (e : step p q) (flip : Bool) {L : ℝ} (big : 40000 ≤ L) :
    Function.Injective (shape e flip L) := by
  intro i j h
  have u := unique (T:=view e flip false) (o:=center p q (offset p q) false)
    (factor_pos big) (a₁:=peg L i) (a₂:=peg L j) h
  exact (Connector.vertical big).1 (congrArg Prod.snd u)

theorem ten (e : step p q) (flip : Bool) (big : (40000:ℚ) ≤ L) :
    (Lock.Plate.corners ((rim p q flip L).map real2)).ncard = 10 := by
  rw [coords e flip big,Set.ncard_range_of_injective (distinct e flip (by exact_mod_cast big))]
  simp

abbrev Seat := Bool × Option Bool

def seat : Seat → Fin 10
  | (far,none) => rev far 2
  | (far,some j) => rev far (if j then 3 else 1)

theorem separate : Function.Injective seat := by
  intro i j h
  exact (show ∀ x y, seat x = seat y → x = y by decide) i j h

def pin (p q : Pt) (flip : Bool) (L : ℚ) := spot p q flip L ∘ seat

theorem assigned (p q : Pt) (flip : Bool) (L : ℚ) (i : Seat) :
    pin p q flip L i ∈ rim p q flip L :=
  spot_mem _ _ _ _ _

theorem once (e : step p q) (flip : Bool) (big : (40000:ℚ) ≤ L) :
    Function.Injective (pin p q flip L) := by
  intro i j h
  have r := congrArg real2 h
  simp only [pin,Function.comp_apply,spot_real e flip big] at r
  exact separate (distinct e flip (by exact_mod_cast big) r)

def control (u : ℤ) (p q : Pt) (far : Bool) :=
  if far then Trunk.post u q p else Trunk.post u p q

theorem main (e : step p q) (flip far : Bool) (big : (40000:ℚ) ≤ L) (hu : 0 < u) :
    real2 (pin p q flip L (far,none)) =
      atCorner (offset p q) (unit u)⁻¹ (control u p q far) := by
  rw [pin,Function.comp_apply,spot_real e flip big]
  cases far
  · exact (front hu).symm
  exact (rear hu (by exact_mod_cast big)).symm

theorem row (e : step p q) (flip far j : Bool) (big : (40000:ℚ) ≤ L) :
    real2 (pin p q flip L (far,some j)) =
      image e flip far (offset p q) L (real2 (Stock.sidePin L j)) := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  rw [pin,Function.comp_apply,spot_real e flip big,Stock.sidePin,Stock.base_real]
  exact (shift e flip far b _).symm

theorem center_main (e : step p q) (flip far : Bool) (big : (40000:ℚ) ≤ L) :
    real2 (pin p q flip L (far,none)) = center p q (offset p q) far := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  rw [pin,Function.comp_apply,spot_real e flip big,← origin (e:=e) (flip:=flip)
    (L:=L) (r:=long L) (t:=short L)]
  exact (shift e flip far b 2).symm

theorem retained (e : step p q) (flip : Bool) (big : (40000:ℚ) ≤ L) (hu : 0 < u) :
    ∀ z ∈ Trunk.link u p q, atCorner (offset p q) (unit u)⁻¹ z ∈
      convexHull ℝ (Lock.Plate.corners ((rim p q flip L).map real2)) := by
  rw [coords e flip big]
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  exact link hu (design b).1 (convex_convexHull ℝ _)
    (e:=e) (flip:=flip) (fun i => subset_convexHull ℝ _ ⟨i,rfl⟩)

end VertexDecision.Universal.Fabric

