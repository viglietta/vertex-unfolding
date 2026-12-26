import VertexDecision.OrientedSphereBase
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace VertexDecision.Direction
open Flare Relation
open scoped Classical

variable {V F : Type} {u : F → V → Prop} {a : V → V → Prop}

structure Flux (u : F → V → Prop) (a : V → V → Prop) where
  value : F → V → V → ℝ
  off : ∀ f i j, ¬(a i j ∧ u f i ∧ u f j) → value f i j = 0
  on : ∀ {f i j}, a i j → u f i → u f j → value f i j ≠ 0
  skew : ∀ f i j, a i j → value f i j = -value f j i
  turn : ∀ {f i j k}, j ≠ k → a i j → a i k → u f i → u f j → u f k →
    value f i j = -value f i k

namespace Flux
variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
  (h : PolyhedralSphere s p u a)

abbrev Dart (a : V → V → Prop) := {e : V × V // a e.1 e.2}

def selected (e : Dart a) : Prop := (Fintype.equivFin V) e.val.1 < (Fintype.equivFin V) e.val.2

abbrev Edge (a : V → V → Prop) := {e : Dart a // selected e}

def back (e : Dart a) : Dart a := ⟨e.val.swap,h.both _ _ e.property⟩

theorem earlier (e : Dart a) : selected (back h e) ↔ ¬ selected e := by
  have n : (Fintype.equivFin V) e.val.1 ≠ (Fintype.equivFin V) e.val.2 := by
    apply (Fintype.equivFin V).injective.ne
    intro m
    exact h.simple _ (m ▸ e.property)
  exact ⟨fun b => (show (Fintype.equivFin V) e.val.2 < _ from b).not_gt,
    fun m => lt_of_le_of_ne (le_of_not_gt m) n.symm⟩

include h in
theorem edge_count : Fintype.card (Edge a) + 2 = Fintype.card V + Fintype.card F := by
  let e : Edge a ≃ {i : Dart a // ¬ selected i} :=
    { toFun := fun x => ⟨back h x.val,fun m => (earlier h _).mp m x.property⟩
      invFun := fun x => ⟨back h x.val,(earlier h _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq := Fintype.card_congr e
  rw [Fintype.card_subtype_compl] at eq
  change Fintype.card (Edge a) = Fintype.card (Dart a) - Fintype.card (Edge a) at eq
  have q : 2 * (Fintype.card V + Fintype.card F) = Fintype.card (Dart a) + 4 := h.euler
  omega

variable (b : Flux u a)

def total (z : F → ℝ) (i j : V) : ℝ := ∑ f, z f * b.value f i j

omit [Fintype V] in
theorem total_skew (z : F → ℝ) {i j} (e : a i j) : b.total z i j = -b.total z j i := by
  simp only [total,b.skew _ _ _ e,mul_neg,Finset.sum_neg_distrib]

def system (r : V) : ((V → ℝ) × (F → ℝ)) →ₗ[ℝ] ((Edge a → ℝ) × ℝ) where
  toFun x := (fun e => x.1 e.val.val.1 - x.1 e.val.val.2 +
    b.total x.2 e.val.val.1 e.val.val.2,x.1 r)
  map_add' x y := by
    apply Prod.ext
    · funext e
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,total,add_mul,Finset.sum_add_distrib]
      ring
    rfl
  map_smul' l x := by
    apply Prod.ext
    · funext e
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,total,smul_eq_mul,mul_assoc,
        RingHom.id_apply,mul_add,mul_sub,Finset.mul_sum]
    rfl

include h in
theorem kernel (r : V) :
    ∃ x : (V → ℝ) × (F → ℝ), x ≠ 0 ∧ x.1 r = 0 ∧
      ∀ i j, a i j → x.1 i - x.1 j + b.total x.2 i j = 0 := by
  have dim : Module.finrank ℝ ((Edge a → ℝ) × ℝ) <
      Module.finrank ℝ ((V → ℝ) × (F → ℝ)) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
      Module.finrank_pi,Module.finrank_self]
    have e := edge_count h
    omega
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=b.system r) dim)
  have eq := LinearMap.mem_ker.mp hx
  have test (e : Edge a) : x.1 e.val.val.1 - x.1 e.val.val.2 +
      b.total x.2 e.val.val.1 e.val.val.2 = 0 := congrFun (congrArg Prod.fst eq) e
  refine ⟨x,ne,congrArg Prod.snd eq,?_⟩
  intro i j ij
  let e : Dart a := ⟨(i,j),ij⟩
  by_cases m : selected e
  · exact test ⟨e,m⟩
  have y : x.1 j - x.1 i + b.total x.2 j i = 0 := test ⟨back h e,(earlier h e).mpr m⟩
  rw [b.total_skew _ ij]
  linarith only [y]

end Flux
end VertexDecision.Direction
