import VertexDecision.TwinRows

noncomputable section
namespace VertexDecision.DiskSection
open Flare Flare.Sections DiskArms

variable {s : Seeds} {n : ℕ}

theorem barrier_cost {q i : ℝ} (a : SmallRat n q) (b : SmallRat n i) :
    SmallRat (4*n+6) (barrier q i) :=
  (((((SmallRat.two.mul b).sub a).sub (SmallRat.one 0)).div (SmallRat.two.mul a)).add
    ((SmallRat.one 0).div (SmallRat.two.mul a))).mono (by omega)

theorem Mirror.order {a b a' b' : V3} {r : ℝ} (c : SmallRat (4*n+6) r)
    (p : Twin3 s n a a') (q : Twin3 s n b b') :
    Mirror s (8*n+10)
      (fun k _ _ => (divider k r).atPt a < (divider k r).atPt b)
      (fun k _ _ => (divider k r).atPt a' < (divider k r).atPt b') := by
  have h := q.sub p
  have t : Twin s (4*n+6) r r := Twin.fixed c
  have f := strict (h.1.mono (show _ ≤ 8*n+10 by omega)) (Twin.zero _) (Twin.zero _)
    ((h.2.1.sub (t.mul h.2.2)).mono (by omega))
  refine f.reform ?_ ?_ <;> intro k x y <;>
    simp only [Prod.fst_sub, Prod.snd_sub,divider, Form.atPt] <;>
    constructor <;> intro l <;> linarith only [l]

variable {M q i : ℝ} {u v u' v' : Fin 3 → V3}

def Separated (M q i : ℝ) (u v : Fin 3 → V3) :=
  ∃ k, 120*M*q*|k| ≤ 1 ∧ ∀ a b,
    let l := divider k (barrier q i)
    l.atPt (u a) < l.atPt (v b)

theorem move_separated (m : SmallRat n M) (r : SmallRat n q) (b : SmallRat n i)
    (mp : 0 ≤ M) (qp : 0 ≤ q) (e : Agrees s (1000*(8*n+11)))
    (p : ∀ j, Twin3 s n (u j) (u' j)) (t : ∀ j, Twin3 s n (v j) (v' j))
    (a : Separated M q i u v) : Separated M q i u' v' := by
  have cost : SmallRat 7 120 := by simpa using SmallRat.nat 120 (n:=7) (by decide)
  have k : Twin s (8*n+10) (120*M*q) (120*M*q) :=
    (Twin.fixed ((cost.mul m).mul r)).mono (by omega)
  have pos : 0 ≤ 120*M*q := by positivity
  have test := (Mirror.horizontal k pos pos).both (Mirror.all (fun j => Mirror.all
    (fun l => Mirror.order (barrier_cost r b) (p j) (t l))))
  obtain ⟨x,ok⟩ := a
  obtain ⟨y,_,_,h⟩ := test.solve e ⟨x,0,0,ok⟩
  exact ⟨y,h⟩

end VertexDecision.DiskSection
