import VertexDecision.TwinRows

noncomputable section
namespace VertexDecision.DiskSection
open Flare Flare.Sections Separation
open scoped Classical

variable {s : Seeds} {n : ℕ} {a b : V3}

def testPlane (p : V3) (x y z : ℝ) := (Form.mk x y 1 z).atPt p

theorem Mirror.back (h : Twin3 s n a b) :
    Mirror s n (fun x y z => testPlane a x y z ≤ 0) (fun x y z => testPlane b x y z ≤ 0) := by
  refine (weak h.1.neg h.2.1.neg (Twin.one _).neg h.2.2.neg).reform ?_ ?_ <;> intro x y z <;>
    simp only [testPlane,Form.atPt,neg_mul,one_mul] <;> constructor <;> intro t <;> linarith only [t]

theorem Mirror.front (h : Twin3 s n a b) (p : Prop) :
    Mirror s n
      (fun x y z => 0 ≤ testPlane a x y z ∧ (testPlane a x y z = 0 → p))
      (fun x y z => 0 ≤ testPlane b x y z ∧ (testPlane b x y z = 0 → p)) := by
  by_cases e : p
  · refine (weak h.1 h.2.1 (Twin.one _) h.2.2).reform ?_ ?_ <;> intro x y z <;>
      simp [testPlane,Form.atPt,e] <;> constructor <;> intro t <;> linarith only [t]
  · refine (strict h.1 h.2.1 (Twin.one _) h.2.2).reform ?_ ?_ <;> intro x y z <;>
      simp only [testPlane,Form.atPt,one_mul,e,imp_false] <;>
      constructor
    · intro t
      exact ⟨by linarith only [t],by intro u; linarith only [t,u]⟩
    · rintro ⟨t,u⟩
      linarith only [lt_of_le_of_ne t (Ne.symm u)]
    · intro t
      exact ⟨by linarith only [t],by intro u; linarith only [t,u]⟩
    · rintro ⟨t,u⟩
      linarith only [lt_of_le_of_ne t (Ne.symm u)]

variable {I : Type} [Finite I] {M : ℝ} {p p' : I → V3} {r r' : Fin 3 → V3}

theorem move_screen (mp : 0 ≤ M) (cost : SmallRat n M)
    (e : Agrees s (1000*(n+7))) (f : ∀ i, Twin3 s n (p i) (p' i))
    (g : ∀ i, Twin3 s n (r i) (r' i)) (screen : Screen M (Set.range p) (Set.range r)) :
    Screen M (Set.range p') (Set.range r') := by
  have forty : SmallRat 6 40 := by simpa using SmallRat.nat 40 (n:=6) (by decide)
  have t : Twin s (n+6) (40*M) (40*M) := (Twin.fixed (forty.mul cost)).mono (by omega)
  have pp : 0 ≤ 40*M := by positivity
  have a := (Mirror.horizontal t pp pp).both (Mirror.vertical t pp pp)
  have b := Mirror.all (fun i => Mirror.back ((f i).mono (show n ≤ n+6 by omega)))
  have c := Mirror.all (fun i => Mirror.front ((g i).mono (show n ≤ n+6 by omega)) (r i ∈ Set.range p))
  obtain ⟨⟨x,y,v,z⟩,⟨hv,hx,hy⟩,left,right⟩ := screen
  change v = 1 at hv
  subst v
  obtain ⟨u,w,d,⟨hu,hw⟩,l,k⟩ := (a.both (b.both c)).solve e
    ⟨x,y,z,⟨hx,hy⟩,fun i => left _ ⟨i,rfl⟩,fun i => right _ ⟨i,rfl⟩⟩
  refine ⟨⟨u,w,1,d⟩,⟨rfl,hu,hw⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact l i
  · rintro _ ⟨i,rfl⟩
    refine ⟨(k i).1,fun q => ?_⟩
    obtain ⟨j,hj⟩ := (k i).2 q
    exact ⟨j,((f j).eq (g i) e (by omega)).mp hj⟩

end VertexDecision.DiskSection
