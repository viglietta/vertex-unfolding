import VertexDecision.Dilation

namespace VertexDecision.Dilation
open Flare

structure Fraction where
  num : ℤ
  den : ℕ
  pos : 0 < den

abbrev Input (V : Type) := V → Fin 3 → Fraction

variable {V F : Type}

noncomputable def Fraction.real (x : Fraction) := (x.num:ℝ)/x.den

noncomputable def positions (p : Input V) (i : V) : V3 :=
  ((p i 0).real,(p i 1).real,(p i 2).real)

def Fraction.int (x : Fraction) (d : ℕ) : ℤ := (d / x.den : ℕ) * x.num

def integer (p : Input V) (d : ℕ) (i : V) : ETR.Point :=
  ((p i 0).int d,(p i 1).int d,(p i 2).int d)

theorem Fraction.scaled (x : Fraction) (d : ℕ) (h : x.den ∣ d) :
    ((x.int d : ℤ) : ℝ) = d * x.real := by
  have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have w : ((d / x.den : ℕ) : ℝ) * x.den = d := by exact_mod_cast Nat.div_mul_cancel h
  simp only [Fraction.int,Fraction.real,Int.cast_mul,Int.cast_natCast]
  field_simp
  linear_combination (x.num:ℝ)*w

variable [Fintype V]

def common (p : Input V) : ℕ := ∏ a : V × Fin 3, (p a.1 a.2).den

theorem positive (p : Input V) : 0 < common p :=
  Finset.prod_pos fun a _ => (p a.1 a.2).pos

theorem cleared (p : Input V) :
    ETR.spatial ∘ integer p (common p) = mul (common p : ℝ) (positions p) := by
  have divides (i : V) (k : Fin 3) : (p i k).den ∣ common p :=
    Finset.dvd_prod_of_mem (fun a : V × Fin 3 => (p a.1 a.2).den) (Finset.mem_univ (i,k))
  funext i
  simp only [Function.comp,ETR.spatial,integer,mul,positions,Prod.smul_mk,smul_eq_mul,
    Fraction.scaled _ _ (divides _ _)]

def outputBits (V : Type) [Fintype V] (l : ℕ) := l*(Fintype.card V*3)+l

theorem bit_bound (p : Input V) (l : ℕ) (b : ∀ i k, |(p i k).num| ≤ 2^l ∧ (p i k).den ≤ 2^l) :
    ETR.CoordBound (integer p (common p)) (outputBits V l) := by
  have d : common p ≤ 2^(l*(Fintype.card V*3)) := by
    calc
      _ ≤ ∏ _ : V × Fin 3, (2:ℕ)^l := Finset.prod_le_prod
        (fun a _ => (b a.1 a.2).2)
      _ = _ := by simp [Fintype.card_prod,pow_mul]
  have e (i k) : |(p i k).int (common p)| ≤ 2^outputBits V l := by
    rw [Fraction.int,abs_mul,Int.abs_natCast,outputBits,pow_add]
    have r : common p / (p i k).den ≤ 2^(l*(Fintype.card V*3)) :=
      (Nat.div_le_self _ _).trans d
    exact mul_le_mul (by exact_mod_cast r) (b i k).1 (abs_nonneg _) (by positivity)
  exact fun i => ⟨e i 0,e i 1,e i 2⟩

theorem normalize [Fintype F] (p : Input V) (root : F)
    {uses : F → V → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere (FaceOn (positions p) uses) (positions p) uses adj) :
    let q := ETR.spatial ∘ integer p (common p)
    PolyhedralSphere (FaceOn q uses) q uses adj ∧
    ((∃ d : Development (FaceOn (positions p) uses), d.connected) ↔
      ∃ d : Development (FaceOn q uses), d.connected) := by
  have h : 0 < (common p : ℝ) := by exact_mod_cast positive p
  dsimp only
  rw [cleared]
  exact ⟨sphere h P,equivalent root h P.distinct⟩

end VertexDecision.Dilation
