import VertexDecision.EmitBounds

namespace VertexDecision.Emitter
open ETR

def sq (x : Arith) : Arith := .mul x x
def delta (b : Bool) : Arith :=
  .sub (.atom (.xy false false b)) (.atom (.xy false true b))

def gap (k : Fin 3) : Arith :=
  .sub (.atom (.coord false k)) (.atom (.coord true k))

def lock : Code :=
  .eq (.add (sq (delta false)) (sq (delta true)))
    (.add (.add (sq (gap 0)) (sq (gap 1))) (sq (gap 2)))

def ray (b : Bool) : Arith :=
  .add (.mul (.atom (.line 0)) (.atom (.xy b false false)))
       (.mul (.atom (.line 1)) (.atom (.xy b false true)))

def level : Arith := .atom (.line 2)

def separate : Code :=
  .and (.lt (.atom .zero) (.add (sq (.atom (.line 0))) (sq (.atom (.line 1)))))
    (.or (.row false false false (.eq (ray false) level))
      (.or (.row false true false (.eq (ray true) level))
        (.and (.row false false false (.le (ray false) level))
          (.row false true false (.le level (ray true))))))

def matchAt (b : Bool) : Code :=
  .eq (.atom (.xy false false b)) (.atom (.xy true true b))

def attach : Code :=
  .and (.lt (.atom (.rank true)) (.atom (.rank false)))
    (.row true false false (.row true true true (.and .meet (.and (matchAt false) (matchAt true)))))

def shield : Code := .or .same separate

def program : Code :=
  .faces false false
    (.and (.row false false false (.row false false true lock))
      (.and (.faces false true shield)
        (.or .root (.faces true true attach))))

theorem program_degree : program.degree ≤ 2 := by decide

variable {F V : Type} [DecidableEq F] [DecidableEq V] (p : Input F V) (s : State F V)
    (w : Names F V → ℝ)

theorem lock_eval :
    ((lock.run p s).1.eval w ↔ (rigid p.coord s.f s.i s.j).eval w) := by
  simp only [lock,Code.run,Arith.read,Atom.read,sq,delta,gap,Formula.eval,Term.eval,
    State.face,State.node,axis,rigid,xy,dot,diff,distSq]
  simp [pow_two]

theorem separate_eq :
    (separate.run p s).1 = lines (p.row s.f) (p.row s.h) s.f s.h := by
  simp only [separate,Code.run,collect_eval]
  rfl

theorem attach_eval :
    ((attach.run p s).1.eval w ↔
      (parent ((p.row s.f).filter (fun i => decide (i ∈ p.row s.h))) s.h s.f).eval w) := by
  simp only [attach,matchAt,Code.run,collect_eval,ite_true,Formula.eval,eval_some,
    decide_eq_true_eq,State.setV,State.node,State.face,Arith.read,Atom.read,Term.eval,
    parent,List.mem_filter,rnk,xy]
  constructor
  · rintro ⟨r,i,a,j,b,e,x,y⟩
    subst j
    exact ⟨r,i,⟨a,b⟩,x,y⟩
  · rintro ⟨r,i,⟨a,b⟩,x,y⟩
    exact ⟨r,i,a,i,b,rfl,x,y⟩

theorem separate_eval :
    ((shield.run p s).1.eval w ↔
      (if s.f = s.h then Formula.const true else lines (p.row s.f) (p.row s.h) s.f s.h).eval w) := by
  change (decide (s.f = s.h) = true ∨ (separate.run p s).1.eval w) ↔ _
  rw [separate_eq,decide_eq_true_eq]
  by_cases h : s.f = s.h <;> simp [h,Formula.eval]

theorem program_eval :
    ((program.run p p.start).1.eval w ↔ (compile p.faces p.row p.coord p.root).eval w) := by
  simp only [program,Code.run,collect_eval,ite_true,Bool.false_eq_true,ite_false,Formula.eval,
    eval_all,eval_some,compile,lock_eval,attach_eval,separate_eval]
  rfl

end VertexDecision.Emitter
