import VertexDecision.Parents
import VertexDecision.PlaneTest
import Flare.Surface

noncomputable section
namespace VertexDecision
open Flare Relation

variable {V F : Type} (pos : V → V3) (uses : F → V → Prop)

def corners (g : F → V → V2) (f : F) := g f '' {i | uses f i}

def contact (g : F → V → V2) (f h : F) :=
  ∃ i, uses f i ∧ uses h i ∧ g f i = g h i

def Conditions (root : F) (g : F → V → V2) (r : F → ℝ) :=
  (∀ f i j, uses f i → uses f j →
    sq2 (g f i - g f j) = sq3 (pos i - pos j)) ∧
  (∀ f h, f ≠ h → Apart (corners uses g f) (corners uses g h)) ∧
  Parents (contact uses g) root r

variable {pos uses}

private theorem points {face : F → V3 → Prop} (eq : face = FaceOn pos uses)
    (g : F → V → V2) (G : F → V3 → V2)
    (agrees : ∀ f i, G f (pos i) = g f i) (f : F) :
    polygon (face f) (G f) = convexHull ℝ (corners uses g f) := by
  unfold polygon
  congr 1
  rw [eq]
  ext x
  constructor
  · rintro ⟨p,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,(agrees f i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,agrees f i⟩

theorem development_iff [Fintype F] {face : F → V3 → Prop}
    (eq : face = FaceOn pos uses) (inj : Function.Injective pos) (root : F) :
    (∃ D : Development face, D.connected) ↔ ∃ g r, Conditions pos uses root g r := by
  classical
  constructor
  · rintro ⟨D,h⟩
    let g := fun f i => D.place f (pos i)
    have compat : D.retained ≤ contact uses g := by
      intro f k fk
      obtain ⟨p,a,b,e⟩ := D.contact f k fk
      rw [eq] at a b
      obtain ⟨i,u,rfl⟩ := a
      obtain ⟨j,v,y⟩ := b
      obtain rfl := inj y
      exact ⟨_,u,v,e⟩
    obtain ⟨r,par⟩ := exists_parents (contact uses g) root
      (fun y => ReflTransGen.mono compat _ _ (h root y))
    refine ⟨g,r,?_,?_,par⟩
    · intro f i j a b
      exact D.rigid f (pos i) (pos j) (by rw [eq]; exact ⟨i,a,rfl⟩)
        (by rw [eq]; exact ⟨j,b,rfl⟩)
    · intro f k ne
      apply (separation_iff _ _).mp
      rw [← points eq g D.place (fun _ _ => rfl) f, ← points eq g D.place (fun _ _ => rfl) k]
      exact D.apart f k ne
  · rintro ⟨g,r,rigid,apart,par⟩
    let G : F → V3 → V2 := fun f p => if e : ∃ i, pos i = p then g f e.choose else 0
    have ok (f : F) (i : V) : G f (pos i) = g f i := by
      have e : ∃ j, pos j = pos i := ⟨i,rfl⟩
      simp only [G,dite_eq_left e,inj (Classical.choose_spec e)]
    have rigidG : ∀ f x y, face f x → face f y →
        sq2 (G f x-G f y) = sq3 (x-y) := by
      intro f x y h k
      rw [eq] at h k
      obtain ⟨i,a,rfl⟩ := h
      obtain ⟨j,b,rfl⟩ := k
      rw [ok,ok]
      exact rigid f i j a b
    have apartG : ∀ f k, f ≠ k → Disjoint (interior (polygon (face f) (G f)))
        (interior (polygon (face k) (G k))) := by
      intro f k ne
      rw [points eq g G ok,points eq g G ok]
      exact (separation_iff _ _).mpr (apart f k ne)
    have keep : ∀ f k, contact uses g f k →
        ∃ p, face f p ∧ face k p ∧ G f p = G k p := by
      rintro f k ⟨i,a,b,z⟩
      rw [eq]
      exact ⟨pos i,⟨i,a,rfl⟩,⟨i,b,rfl⟩,by rw [ok,ok,z]⟩
    refine ⟨⟨G,rigidG,apartG,contact uses g,keep⟩,?_⟩
    apply connected_of_parents (contact uses g) _ par
    rintro f k ⟨i,a,b,z⟩
    exact ⟨i,b,a,z.symm⟩

theorem sphere_iff [Fintype V] [Fintype F] {face : F → V3 → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere face pos uses adj) (root : F) :
    (∃ D : Development face, D.connected) ↔ ∃ g r, Conditions pos uses root g r :=
  development_iff P.corners P.distinct root

end VertexDecision
