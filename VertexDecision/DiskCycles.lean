import VertexDecision.DiskMap

namespace VertexDecision
open Flare Relation

structure Circuit {A : Type} (p : A → Prop) (R : A → A → Prop) : Prop where
  occupied : ∃ x, p x
  two : ∀ x, p x → ExactlyTwo (fun y => R x y ∧ p y)
  boundary : ∀ x y, p x → p y → ReflTransGen (fun a b => R a b ∧ p a ∧ p b) x y

namespace Circuit

variable {A B : Type} {p : A → Prop} {q : B → Prop}
    {R : A → A → Prop} {S : B → B → Prop}

theorem map (h : Circuit p R) (f : A → B) (inj : Function.Injective f)
    (face : ∀ b, q b ↔ ∃ a, p a ∧ f a = b)
    (edge : ∀ x y, S (f x) (f y) ↔ R x y) : Circuit q S := by
  have own (x : A) (e : p x) : q (f x) := (face _).mpr ⟨x,e,rfl⟩
  constructor
  · obtain ⟨x,u⟩ := h.occupied
    exact ⟨_,own x u⟩
  · intro x hx
    obtain ⟨a,pa,rfl⟩ := (face x).mp hx
    obtain ⟨u,v,uv,all⟩ := h.two a pa
    refine ⟨f u,f v,inj.ne uv,?_⟩
    intro y
    constructor
    · rintro ⟨e,m⟩
      obtain ⟨b,pb,rfl⟩ := (face y).mp m
      exact ((all b).mp ⟨(edge _ _).mp e,pb⟩).imp (congrArg f) (congrArg f)
    · rintro (rfl|rfl)
      · obtain ⟨e,g⟩ := (all u).mpr (.inl rfl)
        exact ⟨(edge _ _).mpr e,own _ g⟩
      · obtain ⟨e,g⟩ := (all v).mpr (.inr rfl)
        exact ⟨(edge _ _).mpr e,own _ g⟩
  · intro x y hx hy
    obtain ⟨a,pa,rfl⟩ := (face x).mp hx
    obtain ⟨b,pb,rfl⟩ := (face y).mp hy
    exact ReflTransGen.lift (p := fun x y => S x y ∧ q x ∧ q y)
      f (fun _ _ h => ⟨(edge _ _).mpr h.1,own _ h.2.1,own _ h.2.2⟩) _ _ (h.boundary a b pa pb)

variable {a b c d : A}

theorem triangle (simple : ∀ x, ¬R x x) (symm : ∀ x y, R x y → R y x)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x : R a b) (y : R b c) (z : R c a)
    (all : ∀ v, p v ↔ v = a ∨ v = b ∨ v = c) : Circuit p R := by
  have pa := (all a).mpr (.inl rfl)
  have pb := (all b).mpr (.inr (.inl rfl))
  have pc := (all c).mpr (.inr (.inr rfl))
  have back := symm a b x
  have back' := symm b c y
  have back'' := symm c a z
  have walk (u : A) (hu : p u) : ReflTransGen (fun i j => R i j ∧ p i ∧ p j) a u := by
    rcases (all u).mp hu with rfl|rfl|rfl
    · exact .refl
    · exact .single ⟨x,pa,pb⟩
    · exact .single ⟨back'',pa,pc⟩
  refine ⟨⟨a,pa⟩,?_,?_⟩
  · intro v hv
    rcases (all v).mp hv with rfl|rfl|rfl
    · refine ⟨b,c,bc,?_⟩; grind
    · refine ⟨a,c,ac,?_⟩; grind
    · refine ⟨a,b,ab,?_⟩; grind
  · intro v w hv hw
    rcases (all v).mp hv with rfl|rfl|rfl
    · exact walk w hw
    · exact .head ⟨back,pb,pa⟩ (walk w hw)
    · exact .head ⟨z,pc,pa⟩ (walk w hw)

theorem quad (simple : ∀ x, ¬R x x) (symm : ∀ x y, R x y → R y x)
    (ac : a ≠ c) (bd : b ≠ d) (x : R a b) (y : R b c) (z : R c d) (w : R d a)
    (u : ¬R a c) (v : ¬R b d)
    (all : ∀ i, p i ↔ i = a ∨ i = b ∨ i = c ∨ i = d) : Circuit p R := by
  have pa := (all a).mpr (.inl rfl)
  have pb := (all b).mpr (.inr (.inl rfl))
  have pc := (all c).mpr (.inr (.inr (.inl rfl)))
  have pd := (all d).mpr (.inr (.inr (.inr rfl)))
  have bx := symm _ _ x
  have by' := symm _ _ y
  have bz := symm _ _ z
  have bw := symm _ _ w
  have walk (j : A) (hj : p j) : ReflTransGen (fun i j => R i j ∧ p i ∧ p j) a j := by
    rcases (all j).mp hj with rfl|rfl|rfl|rfl
    · exact .refl
    · exact .single ⟨x,pa,pb⟩
    · exact .tail (.single ⟨x,pa,pb⟩) ⟨y,pb,pc⟩
    · exact .single ⟨bw,pa,pd⟩
  refine ⟨⟨a,pa⟩,?_,?_⟩
  · intro i hi
    rcases (all i).mp hi with rfl|rfl|rfl|rfl
    · refine ⟨b,d,bd,?_⟩; grind
    · refine ⟨a,c,ac,?_⟩; grind
    · refine ⟨b,d,bd,?_⟩; grind
    · refine ⟨a,c,ac,?_⟩; grind
  · intro i j hi hj
    rcases (all i).mp hi with rfl|rfl|rfl|rfl
    · exact walk j hj
    · exact .head ⟨bx,pb,pa⟩ (walk j hj)
    · exact .head ⟨by',pc,pb⟩ (.head ⟨bx,pb,pa⟩ (walk j hj))
    · exact .head ⟨w,pd,pa⟩ (walk j hj)

end Circuit

namespace DiskMap
open DiskSection

theorem irreflexive (x : Pt) : ¬edge x x := by
  have no (x : Pt) (a : Arc x x) : False := by
    cases x with
    | inl k => cases a; contradiction
    | inr i =>
      cases i with
      | none => cases a
      | some j =>
        have h : ∀ u v, Arc u v → u = band j → v = band j → False := by
          intro u v h
          cases h <;> simp [base,band,tip]
          rintro rfl
          exact next_ne _
        exact h _ _ a rfl rfl
  exact fun e => e.elim (no x) (no x)

theorem reverseEdge (x y : Pt) : edge x y → edge y x := Or.symm

private theorem base_band {i : Index} {k : Fin 3} (e : edge (base k) (band i)) :
    k = orig i := by
  rcases e with h|h
  · have u : ∀ x y, Arc x y → x = base k → y = band i → k = orig i := by
      intro x y h
      cases h <;> simp [base,band,tip]
      grind
    exact u _ _ h rfl rfl
  · cases h

theorem circuit (f : Panel) : Circuit (has f) edge := by
  rcases f with ⟨b,i⟩
  have n : band i ≠ band (next i) := by simp [band,(next_ne i).symm]
  cases b
  · by_cases e : orig i = orig (next i)
    · refine Circuit.triangle irreflexive reverseEdge
        (a := base (orig i)) (b := band i) (c := band (next i))
        (by simp [base,band]) (by simp [base,band]) n (.inl (.spoke _)) (.inl (.ledge _))
        (by rw [e]; exact .inr (.spoke _)) ?_
      intro v
      simp [← cycle_has,cycle,seq,e]
    · refine Circuit.quad irreflexive reverseEdge
        (a := base (orig i)) (b := band i) (c := band (next i)) (d := base (orig (next i)))
        (by simp [base,band]) (by simp [base,band])
        (.inl (.spoke _)) (.inl (.ledge _)) (.inr (.spoke _)) (.inr (.boundary _ _ e))
        (fun h => e (base_band h)) (fun h => e (base_band (reverseEdge _ _ h)).symm) ?_
      intro v
      simp [← cycle_has,cycle,seq,e]
  · refine Circuit.triangle irreflexive reverseEdge
      (a := tip) (b := band (next i)) (c := band i)
      (by simp [tip,band]) (by simp [tip,band]) n.symm
      (.inl (.peak _)) (.inr (.ledge _)) (.inr (.peak _)) ?_
    intro v
    simp [← cycle_has,cycle]

end DiskMap
end VertexDecision
