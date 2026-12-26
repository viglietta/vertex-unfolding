import VertexDecision.UniversalBeam
import VertexDecision.PlankAxis

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}
open Trace.Build (Leads follow)
open Lock.Plate (thin)
open scoped Classical


def r : ℝ := 625000000000
def axis : V2 := ((r^2-1)/(r^2+1), (2*r)/(r^2+1))
def limit : ℝ := 190*thin
def pt (k : ℝ) (i : Fin 6) := shapeAt (k,100) (pattern i)
variable {k : ℝ}

theorem length : sq2 axis = 1 := by norm_num [axis,sq2,dot2,r]
theorem exact_axis : rational2 axis := by
  unfold axis r
  scalar_closure

theorem tall (k : ℝ) : ExceedsWidth (Lock.Plate.corners (body (k,100))) limit := by
  let S := ({0,Lock.E,Lock.Plate.upper thin,Lock.Plate.lower thin} : Set V2)
  have g : ExceedsWidth S (19*thin/10) := by
    apply Lock.Plate.diamond_width (k:=thin) <;> norm_num [S,thin]
  have w : ExceedsWidth (lens (k,-100) '' S) limit := by
    apply Lens.width g (by norm_num [thin]) (by norm_num [limit,thin])
    norm_num [limit,thin,sq2,dot2]
    nlinarith [sq_nonneg k]
  have f : lens (k,-100) '' S ⊆ Lock.Plate.corners (body (k,100)) := by
    obtain ⟨a,b,c,d⟩ := point (k,100)
    rintro _ ⟨y,hy,rfl⟩
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · convert a using 1
      ext <;> simp [lens,Plane.det,dot2]
    · convert b using 1
      ext <;> simp [lens,Plane.det,dot2,Lock.E]
    · convert c using 1
      ext <;> norm_num [lens,Plane.det,dot2,Lock.Plate.upper,thin,edge] <;> ring
    convert d using 1
    ext <;> norm_num [lens,Plane.det,dot2,Lock.Plate.lower,thin,edge] <;> ring
  intro n hn
  obtain ⟨x,hx,y,hy,a⟩ := w n hn
  exact ⟨x,f hx,y,f hy,a⟩

theorem span (lo : 0 ≤ k) (hi : k ≤ 1/10^30) (i : Fin 6) :
    |dot2 axis (pt k i)-dot2 axis (pt k (i+1))| < limit := by
  fin_cases i <;> norm_num [pt,shapeAt,pattern,axis,dot2,limit,r,thin,abs_lt,Fin.reduceFinMk,
    Fin.reduceAdd] <;> constructor <;> linarith only [lo,hi]

end VertexDecision.Universal.Beam
