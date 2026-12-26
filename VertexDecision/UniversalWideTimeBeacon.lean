import VertexDecision.UniversalWideTimeDraw

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}


open Branches

def exponent (b N : ℕ) := b+b+N+24

theorem margins {b N : ℕ} {M t L : ℝ} (n : 1 ≤ N) (m : 10000 ≤ M) (a : SmallRat b M)
    (u : SmallRat b t) (l : 8*(1+L) ≤ t) (p : 0 < L) :
    let h := (2:ℝ)^exponent b N
    t ≤ h ∧ 4*M*(1+N*L) ≤ h ∧ 1000000*N*M ≤ h := by
  intro h
  have e : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have v : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
  have q : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have z : 1 ≤ M := by linarith only [m]
  have bound : M ≤ 2^b := (le_abs_self _).trans a.le
  have f : t ≤ 2^b := (le_abs_self _).trans u.le
  have high : L ≤ 2^b := by linarith only [l,f,p]
  have near : 1 ≤ (N:ℝ)*(2:ℝ)^b := one_le_mul_of_one_le_of_one_le q e
  have eq : h = 2^b*2^b*2^N*(16777216:ℝ) := by
    unfold h exponent
    rw [pow_add,pow_add,pow_add]
    norm_num
  have last : 1000000*N*M ≤ h := by
    rw [eq]
    calc
      _ ≤ 16777216*(2:ℝ)^N*((2:ℝ)^b*2^b) := by
        have h' := bound.trans (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^b) e)
        gcongr
        norm_num
      _ = _ := by ring
  refine ⟨?_,?_,last⟩
  · exact f.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
      (show b ≤ exponent b N from by unfold exponent;omega))
  rw [eq]
  have mpos : 0 ≤ M := by linarith only [m]
  have hh : 1 + (N:ℝ)*L ≤ 2*(2:ℝ)^N*2^b := by
    have s : (N:ℝ)*L ≤ 2^N * (2:ℝ)^b := by gcongr
    have r : (N:ℝ)*2^b ≤ 2^N * (2:ℝ)^b := by gcongr
    linarith only [near,s,r]
  calc
    _ ≤ 16777216 * (2:ℝ)^b / 2 * (2*2^N*2^b) := by
      apply mul_le_mul _ hh (by positivity) (by positivity)
      linarith only [bound,e]
    _ = _ := by ring

def quota {X Y D E F : Type} (d : Alg.Data X Y D E F) :=
  d.faces.length+56*d.net.nodes.length+1

def beacons {X Y D E F : Type} [DecidableEq D] [DecidableEq E] (d : Alg.Data X Y D E F) (i : D) :=
  (2:ℚ)^ (exponent d.bits (quota d) * (d.net.depth i+1))

theorem beaconsT {I : Type} {w : I → Word} {X Y D E F : I → Type}
    [∀ x, DecidableEq (D x)] [∀ x, DecidableEq (E x)]
    {a : ∀ x, Alg.Data (X x) (Y x) (D x) (E x) (F x)}
    {c : ∀ x, X x → Word} {p : ∀ x, Y x → Word} {d : ∀ x, D x → Word}
    {e : ∀ x, E x → Word} {f : ∀ x, F x → Word}
    (s : Print.Data w a c p d e f) {i : ∀ x, D x}
    (t : Fast w fun x => d x (i x)) : Qval w fun x => beacons (a x) (i x) := by
  have l := ((Rows.size s.faces).add ((Len.const 56).mul (Rows.size s.net.nodes))).add (Len.const 1)
  exact Param.twoQ ((((s.bits.add s.bits).add l).add (Len.const 24)).mul
    ((s.net.depth t).add (Len.const 1)))

end

end VertexDecision.Universal.WideTime
