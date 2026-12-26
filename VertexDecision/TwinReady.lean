import VertexDecision.TwinRows

noncomputable section
namespace VertexDecision.DiskSection
open Flare Flare.Sections Separation DiskArms

variable {s : Seeds} {n : ℕ} {a b a' b' : V3}

theorem Mirror.rise (h : Twin3 s n a a') (k : Twin3 s n b b') :
    Mirror s (n+n+1)
      (fun x y _ => b.2.2-a.2.2 = x*(b.1-a.1)+y*(b.2.1-a.2.1))
      (fun x y _ => b'.2.2-a'.2.2 = x*(b'.1-a'.1)+y*(b'.2.1-a'.2.1)) := by
  have l := k.sub h
  refine ((weak l.1 l.2.1 (Twin.zero _) l.2.2.neg).both
    (weak l.1.neg l.2.1.neg (Twin.zero _) l.2.2)).reform ?_ ?_ <;>
    intro x y z <;> simp only [Prod.fst_sub,Prod.snd_sub,zero_mul,add_zero] <;>
    constructor
  · rintro ⟨t,u⟩
    linarith only [t,u]
  · intro t
    constructor <;> linarith only [t]
  · rintro ⟨t,u⟩
    linarith only [t,u]
  · intro t
    constructor <;> linarith only [t]

theorem twinArea {c c' : V3} (h : Twin3 s n a a') (k : Twin3 s n b b') (l : Twin3 s n c c') :
    Twin s (8*n+5) (orient a b c) (orient a' b' c') :=
  (((k.1.sub h.1).mul (l.2.1.sub h.2.1)).sub
    ((k.2.1.sub h.2.1).mul (l.1.sub h.1))).mono (by omega)

variable {u v : Fin 3 → V3} {M q : ℝ}

theorem move_ready (m : SmallRat n M) (r : SmallRat n q) (mp : 0 ≤ M) (qp : 0 ≤ q)
    (e : Agrees s (1000*(2*n+12))) (p : ∀ i, Twin3 s n (u i) (v i))
    {g : V2} (a : Ready M q u g) : ∃ g', Ready M q v g' := by
  have thousand : SmallRat 10 1000 := by simpa using SmallRat.nat 1000 (n:=10) (by decide)
  have hundred : SmallRat 7 100 := by simpa using SmallRat.nat 100 (n:=7) (by decide)
  have sign : 0 ≤ 1000*M*q := by positivity
  have k : Twin s ((n+5)+(n+5)+1) (1000*M*q) (1000*M*q) :=
    (Twin.fixed ((thousand.mul m).mul r)).mono (by omega)
  have f := (Mirror.horizontal k sign sign).both (Mirror.vertical k sign sign)
  have g' := Mirror.all (fun i => Mirror.all (fun j =>
    Mirror.rise ((p i).mono (show n ≤ n+5 by omega)) ((p j).mono (show n ≤ n+5 by omega))))
  obtain ⟨x,y,z,⟨h1,h2⟩,rise⟩ := (f.both g').solve (e.mono (by omega))
    ⟨g.1,g.2,0,⟨a.shear.x,a.shear.y⟩,a.rise⟩
  refine ⟨(x,y),?_,?_,?_,rise,h1,h2⟩
  · intro i j eq
    exact a.distinct (((p i).1.eq (p j).1 e (by omega)).mpr eq)
  · exact ((twinArea (p 0) (p 1) (p 2)).ne (Twin.zero 0) e (by omega)).mp a.area
  · intro i j
    have c : Twin s (7+n+n) (100*M*q) (100*M*q) := Twin.fixed ((hundred.mul m).mul r)
    exact ((c.mul ((p j).2.1.sub (p i).2.1).abs).le
      ((p j).1.sub (p i).1).abs e (by omega)).mp (a.narrow i j)

end VertexDecision.DiskSection
