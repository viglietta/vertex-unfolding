import VertexDecision.TrialPrice
import VertexDecision.TrialCost

namespace VertexDecision.DiskSection.Alg
open Flare VertexDecision.Dilation

variable {V : Type} {n : ℕ}

def canon (r : ℚ) : Fraction := ⟨r.num,r.den,r.den_pos⟩

theorem canon_real (r : ℚ) : (canon r).real = r := by
  simp [canon,Fraction.real,Rat.cast_def]

theorem canon_bound {r : ℚ} (h : SmallRat n r) :
    |(canon r).num| ≤ 2^n ∧ (canon r).den ≤ 2^n := by
  obtain ⟨u,v,e,a,b,f⟩ := h
  have eq : r = Rat.divInt u v := Rat.cast_injective (α:=ℝ) (by rw [Rat.cast_divInt]; exact f)
  obtain ⟨c,sc,t⟩ := Rat.num_den_mk e eq
  have cp : 1 ≤ |c| := by
    refine Int.add_one_le_of_lt (a := 0) ?_
    apply abs_pos.mpr
    rintro rfl
    simp at t
    exact e t
  rw [sc,abs_mul] at a
  rw [t,abs_mul,Int.abs_natCast] at b
  constructor
  · exact (le_mul_of_one_le_left (abs_nonneg _) cp).trans a
  · have m := (le_mul_of_one_le_left (Int.natCast_nonneg _) cp).trans b
    exact_mod_cast m

def encode (x : V → P) (v : V) (i : Fin 3) : Fraction :=
  if i = 0 then canon (x v).1 else if i = 1 then canon (x v).2.1 else canon (x v).2.2

theorem encode_real (x : V → P) : positions (encode x) = embed ∘ x := by
  funext v
  exact Prod.ext (canon_real _) (Prod.ext (canon_real _) (canon_real _))

theorem encode_bound {x : V → P} (h : ∀ v, SmallRat3 n (embed (x v))) :
    ∀ v i, |(encode x v i).num| ≤ 2^n ∧ (encode x v i).den ≤ 2^n := by
  intro v i
  fin_cases i
  · exact canon_bound (h v).1
  · exact canon_bound (h v).2.1
  · exact canon_bound (h v).2.2

def outputInt (x : V → P) (vs : List V) :=
  let d := (vs.map (fun v => (x v).1.den*(x v).2.1.den*(x v).2.2.den)).prod
  integer (encode x) d

theorem outputInt_eq [Fintype V] (x : V → P) {vs : List V} (once : vs.Nodup)
    (all : ∀ v, v ∈ vs) : outputInt x vs = integer (encode x) (common (encode x)) := by
  classical
  have h : vs.toFinset = Finset.univ := by ext; simp [all]
  unfold outputInt common
  dsimp only
  rw [← List.prod_toFinset _ once,h,Fintype.prod_prod_type]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [Fin.prod_univ_three]
  rfl

end VertexDecision.DiskSection.Alg
