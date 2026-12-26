import ValidEnumerate
import VertexMachine.SourceRows
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {P Q : A → Prop}
  {I J : A → Type} {n : ℕ} {r t : A → Rule n}

def key4 (r : Rule 4) := pairWords (ratWord (r.coeff 0)) (pairWords (ratWord (r.coeff 1))
  (pairWords (ratWord (r.coeff 2)) (pairWords (ratWord (r.coeff 3)) [decide r.strict])))

def vec (l : Form) : Fin 4 → ℝ := ![l.a,l.b,l.c,l.d]

def System (w : A → Word) (P : A → Form → Prop) : Prop :=
  ∃ l : A → List (Rule 4), Rows w l (fun _ => key4) ∧
    ∀ x f, P x f ↔ ∀ r ∈ l x, Between r.strict 0 (r.eval (vec f))

namespace System

variable {D E : A → Form → Prop}

theorem read {v : A → Rule 4} (t : Fast w fun x => key4 (v x)) : Timed w v := by
  unfold key4 at t
  constructor
  · intro i
    fin_cases i
    · exact left t
    · exact left (right t)
    · exact left (right (right t))
    · exact left (right (right (right t)))
  exact right (right (right (right t)))

theorem solve (h : System w D) : Test w fun x => ∃ f, D x f := by
  obtain ⟨l,p,r⟩ := h
  refine (feasible (Enum.fin (Rows.size p)) (s:=fun x i => (l x).get i) ?_).iff fun x => ?_
  · intro B v j i e q
    exact read (Rows.pick (Rows.via p j e) i q)
  constructor
  · rintro ⟨y,d⟩
    let f : Form := ⟨y 0,y 1,y 2,y 3⟩
    have vf : vec f = y := by funext k; fin_cases k <;> rfl
    refine ⟨f,(r x f).mpr ?_⟩
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    rw [vf]
    exact d i
  rintro ⟨f,u⟩
  exact ⟨vec f,fun i => (r x f).mp u _ (List.get_mem _ i)⟩

theorem and (p : System w D) (q : System w E) : System w fun x f => D x f ∧ E x f := by
  obtain ⟨l,s,a⟩ := p
  obtain ⟨m,t,b⟩ := q
  exact ⟨_,Source.append s t,fun x f => by simp only [a,b,List.forall_mem_append]⟩

theorem iff (p : System w D) (e : ∀ x f, D x f ↔ E x f) : System w E :=
  (funext (fun x => funext (fun f => propext (e x f))) : D = E) ▸ p

theorem guard (t : Test w P) (p : System w D) : System w fun x f => P x → D x f := by
  obtain ⟨l,r,h⟩ := p
  refine ⟨fun x => if P x then l x else [],(t.branch r (Fast.const [])).change ?_,?_⟩
  · intro x
    by_cases q : P x <;> simp [q,encodeList]
  intro x f
  by_cases q : P x <;> simp [q,h]

theorem all (h : Enum w I) {d : (x : A) → I x → Form → Prop}
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      System v (fun x f => d (j x) (i x) f)) :
    System w fun x f => ∀ i, d x i f := by
  let input : (Σ x, I x) → Word := fun t => pairWords (w t.1) (h.code t.1 t.2)
  obtain ⟨g,p,e⟩ := s (v:=input) Sigma.fst Sigma.snd (left (Fast.self input)) (right (Fast.self input))
  let l (x : A) (i : I x) := g ⟨x,i⟩
  refine ⟨_,Source.bind (f:=l) h.read (d:=fun _ => key4)
    (fun j i m q => Rows.via p (fun x => ⟨j x,i x⟩) (m.pair q)),?_⟩
  intro x f
  constructor
  · intro r b hb
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hb
    exact (e ⟨x,i⟩ f).mp (r i) b hi
  exact fun r i => (e ⟨x,i⟩ f).mpr fun b hb => r b (List.mem_flatMap.mpr ⟨i,h.cover x i,hb⟩)

variable {p : A → ETR.Point}

def row (a : ETR.Point) (k : ℚ) (s : Prop) : Rule 4 :=
  ⟨![k * a.1,k * a.2.1,k * a.2.2,k],s⟩

theorem single (h : XYZ w p) (k : ℚ) (s : Prop) :
    System w fun x f => Between s 0 (k * f.atPt (spatial (p x))) := by
  have l := (mulQ (Param.constant k) h.x).pair ((mulQ (Param.constant k) h.y).pair
    ((mulQ (Param.constant k) h.z).pair ((Param.constant k).pair (Fast.const [decide s]))))
  refine ⟨fun x => [row (p x) k s],l.pair (Fast.const []),?_⟩
  intro x f
  have v : (row (p x) k s).eval (vec f) = k * f.atPt (spatial (p x)) := by
    simp [row,vec,Rule.eval,Fin.sum_univ_succ,Form.atPt,spatial]
    ring
  simp only [List.forall_mem_singleton,v]
  rfl

theorem nonneg (h : XYZ w p) : System w fun x f => 0 ≤ f.atPt (spatial (p x)) :=
  (single h 1 False).iff fun x f => by simp [Between]

theorem nonpos (h : XYZ w p) : System w fun x f => f.atPt (spatial (p x)) ≤ 0 :=
  (single h (-1) False).iff fun x f => by simp [Between]

theorem zero (h : XYZ w p) : System w fun x f => f.atPt (spatial (p x)) = 0 :=
  ((nonpos h).and (nonneg h)).iff fun _ _ => le_antisymm_iff.symm

theorem positive (h : XYZ w p) : System w fun x f => 0 < f.atPt (spatial (p x)) :=
  (single h 1 True).iff fun x f => by simp [Between]; exact le_of_lt

end System

end
end VertexMachine.Check
