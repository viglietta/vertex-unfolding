import VertexDecision.UniversalFabricChart
import VertexDecision.UniversalRunKit

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Tilt Lock.Plate

variable {p q : Pt} {e : step p q} {flip : Bool} {L : ℚ} {o : V2}
    {S : Set V2} {T : Pose} {a : ℝ}

theorem strict (ha : 0 < a) (orient : 0 < Lock.det T.u T.v) (o : V2) {l : List V2}
    (h : Perimeter l) : Perimeter (l.map (embed T o a)) := by
  obtain ⟨g,x,hx,f⟩ := h
  constructor
  · intro u v
    obtain ⟨z,hz,l,r⟩ := g (undo T o a u) (undo T o a v)
    refine ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,?_,?_⟩
    · intro eq
      exact l (by rw [← eq,unpack ha])
    intro eq
    exact r (by rw [← eq,unpack ha])
  refine ⟨embed T o a x,by simp [hx],Trail.map _ ?_ f⟩
  intro u v uv z hz
  obtain ⟨z,hz₀,rfl⟩ := List.mem_map.mp hz
  rcases uv z hz₀ with rfl|rfl|d
  · exact .inl rfl
  · exact .inr (.inl rfl)
  right
  right
  rw [area]
  exact mul_pos (mul_pos (sq_pos_of_pos ha) orient) d

theorem projection (T : Pose) (o : V2) (a : ℝ) (n x y : V2) :
    dot2 n (embed T o a x - embed T o a y) = a * dot2 (T.dual n) (x-y) := by
  simp [embed,dot2,Pose.dual,Lock.place]
  ring

theorem width (ha : 0 < a) (T : Pose) (o : V2) {w : ℝ} (h : ExceedsWidth S w) :
    ExceedsWidth (embed T o a '' S) (a*w) := by
  intro n hn
  obtain ⟨x,hx,y,hy,f⟩ := h (T.dual n) ((T.dual_sq _).trans hn)
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  rw [projection]
  exact mul_lt_mul_of_pos_left f ha

def offset (p q : Pt) := -tip p q false

def coord (p q : Pt) (flip : Bool) (L : ℚ) (z : P2) : P2 :=
  let x : ℚ := (q-p).1
  let y : ℚ := (q-p).2
  let a : ℚ := 1/(10*L)
  if flip then (x/4+a*(z.1*y+z.2*x),y/4+a*(-z.1*x+z.2*y))
  else (a*(-z.1*y-z.2*x),a*(z.1*x-z.2*y))

theorem coord_real (e : step p q) (flip : Bool) (L : ℚ) (z : P2) :
    real2 (coord p q flip L z) = image e flip flip (offset p q) L (real2 z) := by
  cases flip <;> ext <;> simp [coord,real2,image,embed,center,offset,tip,hand,view,Lock.place,
    across,shaft,realPt,Trunk.transverse,factor] <;> ring

def rim (p q : Pt) (flip : Bool) (L : ℚ) :=
  (((List.finRange 10).map (Stock.base L)).reverse).map (coord p q flip L)

theorem size (p q : Pt) (flip : Bool) (L : ℚ) : (rim p q flip L).length = 10 := by
  simp [rim]

theorem actual (e : step p q) (flip : Bool) (L : ℚ) :
    (rim p q flip L).map real2 =
      (Stock.rim L 0 (.inl false)).map (image e flip flip (offset p q) L) := by
  have eq : real2 ∘ coord p q flip L = image e flip flip (offset p q) L ∘ real2 :=
    funext (coord_real e flip L)
  rw [rim,List.map_map,eq]
  simp only [List.map_map,Stock.rim,Stock.vertices,List.map_reverse,Function.comp_assoc]

theorem direction (e : step p q) (flip : Bool) :
    Lock.det (view e flip flip).u (view e flip flip).v = 1 := by
  have h := Trunk.axis e
  simp only [sq2,dot2] at h
  cases flip <;> simp [view,Lock.det,hand,across,shaft,Trunk.transverse,realPt] <;>
    simp [realPt] at h <;> linarith only [h]

theorem precise (e : step p q) (flip : Bool) (big : (40000:ℚ) ≤ L) :
    Perimeter ((rim p q flip L).map real2) := by
  rw [actual e]
  exact strict (factor_pos (by exact_mod_cast big)) (by rw [direction]; norm_num) _
    (Stock.rich big 0 (.inl false))

def peg (L : ℝ) := plate L (long L) (short L)

def shape (e : step p q) (flip : Bool) (L : ℝ) :=
  marks e flip (offset p q) L (long L) (short L)

theorem shift (e : step p q) (flip far : Bool) {L : ℝ} (big : 40000 ≤ L) (i : Fin 10) :
    image e flip far (offset p q) L (peg L i) =
      shape e flip L (if far then Fin.rev i else i) := by
  cases far
  · rfl
  exact ends big _

theorem coords (e : step p q) (flip : Bool) (big : (40000:ℚ) ≤ L) :
    Lock.Plate.corners ((rim p q flip L).map real2) = Set.range (shape e flip L) := by
  have b : (40000:ℝ) ≤ L := by exact_mod_cast big
  have f (i : Fin 10) :
      real2 (coord p q flip L (Stock.base L i)) =
      shape e flip L (if flip then Fin.rev i else i) := by
    rw [coord_real e,Stock.base_real]
    exact shift e flip flip b _
  ext z
  simp only [Lock.Plate.corners,Set.mem_ofPred_eq,rim,List.map_map,List.mem_map,
    List.mem_reverse,List.mem_finRange,true_and,Function.comp_apply,Set.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,(f i).symm⟩
  rintro ⟨i,rfl⟩
  refine ⟨_,⟨if flip then Fin.rev i else i,rfl⟩,?_⟩
  rw [f]
  cases flip <;> simp

theorem zero (e : step p q) (flip : Bool) (L : ℝ) : shape e flip L 2 = 0 := by
  change image e flip false _ L (plate _ _ _ 2) = 0
  rw [origin]
  exact neg_add_cancel _

end VertexDecision.Universal.Fabric

