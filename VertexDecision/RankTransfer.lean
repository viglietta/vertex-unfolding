import VertexDecision.RankLaw

noncomputable section
namespace VertexDecision.DiskSection
open Flare DiskArms
open scoped Classical

variable {D : Type} [Fintype D] {u v : D → Fin 3 → V3} {r : D → ℝ}
    {M : ℝ} {s : Seeds} {n : ℕ}

theorem SortedBy.move (g : SortedBy M u r)
    (t : ∀ d i, Twin3 s n (u d i) (v d i)) (m : SmallRat n M)
    (q : SmallRat n (slots D)) (cost : ∀ d, SmallRat n (r d))
    (mp : 0 ≤ M) (e : Agrees s (1000*(8*n+12))) :
    SortedBy M v r := by
  let I := {x : D × D // r x.1 + 1 ≤ r x.2}
  have qp : 0 ≤ slots D := zero_le_one.trans (slots_one D)
  have c : SmallRat 7 120 := by simpa using SmallRat.nat 120 (n:=7) (by decide)
  have p : Twin s (8*n+10) (120*M*slots D) (120*M*slots D) :=
    (Twin.fixed ((c.mul m).mul q)).mono (by omega)
  have pos : 0 ≤ 120*M*slots D := by positivity
  have test := (Mirror.horizontal p pos pos).both (Mirror.all (fun j : I =>
    (Mirror.order (SmallRat.zero (4*n+6)) (t j.val.1 0) (t j.val.2 0)).both
      (Mirror.all (fun a => Mirror.all (fun b => Mirror.order (barrier_cost q (cost j.val.1))
        (t j.val.1 a) (t j.val.2 b))))))
  obtain ⟨k,b,a⟩ := g.view
  obtain ⟨z,_,_,w,x⟩ := test.solve (e.mono (by omega)) ⟨k,0,0,b,fun j => a _ _ j.property⟩
  exact ⟨g.index,g.unique,z,w,fun i j l => x ⟨(i,j),l⟩⟩

end VertexDecision.DiskSection
