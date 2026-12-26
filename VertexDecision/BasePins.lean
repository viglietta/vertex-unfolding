import VertexDecision.PlateSurface

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Relation

variable {U K R : Type} {A : Pins U K R} {b : A.Bottom → V3}

theorem pin_forced (inj : Function.Injective b) (d : Development (FaceOn b A.plates.uses))
    (connected : d.connected) (k : K) :
    d.place (A.graph.left k) (b (A.point (A.pin (.inl k)))) =
      d.place (A.graph.right k) (b (A.point (A.pin (.inl k)))) := by
  by_contra lost
  apply A.tree.2 k
  have step (u v : U) (edge : d.retained u v) :
      ReflTransGen (A.graph.erase k).Adj u v := by
    by_cases e : u = v
    · subst v
      exact .refl
    obtain ⟨p,hu,hv,contact⟩ := d.contact u v edge
    obtain ⟨x,rfl,hx⟩ := (base_corner (A:=A) (b:=b) _ _).mp hu
    obtain ⟨y,rfl,hy⟩ := (base_corner (A:=A) (b:=b) _ _).mp hv
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ :=
      A.pair x y (fun h => e (congrArg A.owner h)) (inj (hx.trans hy.symm))
    · by_cases h : i = k
      · subst i
        rw [A.first,A.second,← hx] at contact
        exact (lost contact).elim
      exact .single ⟨⟨i,h⟩,.inl ⟨(A.first i).symm,(A.second i).symm⟩⟩
    · by_cases h : i = k
      · subst i
        rw [A.first,A.second,← hy] at contact
        exact (lost contact.symm).elim
      exact .single ⟨⟨i,h⟩,.inr ⟨(A.first i).symm,(A.second i).symm⟩⟩
  have path (u v : U) : ReflTransGen (A.graph.erase k).Adj u v := by
    induction connected u v with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (step _ _ e)
  exact path _ _

theorem original_connected {V T : Type} {r : T} {sel : Nonroot r → Fin 3}
    {pos : CoreV V A.plates.Label A.Bottom sel → V3} (inj : Function.Injective (outlineFloor pos)) :
    A.Original sel pos ↔ ∃ d : Development (FaceOn (outlineFloor pos) A.plates.uses), d.connected := by
  exact ⟨fun ⟨d,c,_⟩ => ⟨d,c⟩,fun ⟨d,c⟩ => ⟨d,c,pin_forced inj d c⟩⟩

end VertexDecision.Cap.Pins
