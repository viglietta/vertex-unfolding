import Blooming.SearchAtoms

namespace Bloom.Search
open Spatial
variable {n : Nat}

def normalize (f : Face n) : Block n :=
  [⟨.lt,.zero,factor f⟩, ⟨.eq,inner (unitForm f) (unitForm f),.one⟩]

def setting (s : Pose n) (i : Fin n) (during : Bool) (j : Fin n) : Term n :=
  if during && j == i then (if s i then .sub .one (clock n) else clock n)
  else if s j then .one else .zero

def cayleyBlock (a b : Triple n) (r : Term n) (x y : Triple n) :=
  equal (scale (.add .one (inner a b)) (minus y x))
    (scale r (wedge (wedge a b) (plus y x)))

def hingeBlock (tr : Tree n) (s : Pose n) (i : Fin n) (during side : Bool) (j : Fin n) :=
  cayleyBlock (unitForm j.succ) (unitForm (tr.parent j)) (setting s i during j)
    (minus (localPt during side j.succ) (pin j))
    (minus (localPt during side (tr.parent j)) (pin j))

noncomputable section

variable {r : Packet n} {D : Solid n}
def Calibrated (r : Packet n) (D : Solid n) (v : Env n) :=
  ∀ f, vec r.data v (unitForm f) = D.plane f ∧ eval r.data v (unitOffset f) = D.offset f

theorem norm_scale (t : ℝ) (x : V) : Spatial.sq (t • x) = t^2 * Spatial.sq x := by
  simp [Spatial.sq,dot]; ring

theorem calibrate (rep : Represents r D) (v : Env n)
    (h : Holds r.data v (every normalize)) : Calibrated r D v := by
  rw [all_iff] at h
  intro f
  obtain ⟨k,hk,e,z⟩ := rep.form f
  have fml := h f
  simp [Holds,normalize,Cmp.holds] at fml
  let a := v (.inr (.inl f))
  change 0 < a ∧ Spatial.sq (a • fromTable r.data f) = 1 at fml
  have u := D.unit f
  rw [← e,norm_scale] at u
  have non : Spatial.sq (fromTable r.data f) ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at u
    exact zero_ne_one u
  have eq : a^2 = k^2 :=
    mul_right_cancel₀ non (((norm_scale a _).symm.trans fml.2).trans u.symm)
  have same : a = k := by nlinarith [fml.1]
  change a • fromTable r.data f = _ ∧ a * fromOffset r.data f = _
  rw [same]
  exact ⟨e,z⟩

theorem normalize_put (rep : Represents r D) (t : ℝ) (p : Positions n) :
    ∃ k, Holds r.data (put t k p) (every normalize) := by
  choose k hk using rep.form
  refine ⟨k,(all_iff _ _ _).mpr ?_⟩
  intro f
  simp [Holds,normalize,Cmp.holds]
  change 0 < k f ∧ Spatial.sq (k f • fromTable r.data f) = 1
  rw [(hk f).2.1]
  exact ⟨(hk f).1,D.unit f⟩

def schedule (s : Pose n) (i : Fin n) (t : Time) (during : Bool) :=
  if during then time.sweep s i t else time.rest s

theorem setting_eval (d : Table n) (v : Env n) (s : Pose n) (i : Fin n)
    (t : Time) (h : eval d v (clock n) = t.val) (b : Bool) (j : Fin n) :
    eval d v (setting s i b j) = (schedule s i t b j).val := by
  cases b <;> by_cases e : j = i
  · subst j; cases u : s i <;> simp [setting,schedule,Clock.rest,u]; all_goals rfl
  · cases u : s j <;> simp [setting,schedule,Clock.rest,u]; all_goals rfl
  · subst j; cases u : s i <;> simp [setting,schedule,Clock.sweep,u]
    · exact h
    · exact congrArg (fun x => 1-x) h
  · cases u : s j <;> simp [setting,schedule,Clock.sweep,Clock.rest,u,e]; all_goals rfl

theorem clear_denom (a b x y : V) (t : ℝ) (pos : 0 < 1 + dot a b) :
    (1+dot a b) • (y-x) = t • cross (cross a b) (y+x) ↔ y = turn (vector a b) t x := by
  have ax : t • cross (vector a b) (y+x) =
      (1+dot a b)⁻¹ • (t • cross (cross a b) (y+x)) := by
    ext <;> simp [vector,cross] <;> ring
  have eq : Equation (vector a b) t x y ↔ y = turn (vector a b) t x :=
    ⟨fun h => unique h (cayley ..),fun h => h.symm ▸ cayley ..⟩
  rw [←eq,Equation,ax]
  exact (eq_inv_smul_iff₀ pos.ne').symm

theorem cayley_eval (d : Table n) (v : Env n) (a b : Triple n) (t : Term n)
    (x y : Triple n) (pos : 0 < 1 + dot (vec d v a) (vec d v b)) :
    Holds d v (cayleyBlock a b t x y) ↔
      vec d v y = turn (vector (vec d v a) (vec d v b)) (eval d v t) (vec d v x) := by
  rw [cayleyBlock,equal_iff,vec_scale,vec_minus,vec_scale,vec_wedge,vec_wedge,vec_plus]
  exact clear_denom _ _ _ _ _ pos

theorem hinge_eval (rep : Represents r D) (v : Env n) (c : Calibrated r D v)
    (s : Pose n) (i : Fin n) (t : Time) (h : eval r.data v (clock n) = t.val)
    (b l : Bool) (j : Fin n) :
    Holds r.data v (hingeBlock r.tree s i b l j) ↔
      positions r.data v b l (D.tree.parent j) =
        D.action.act j (schedule s i t b j) (positions r.data v b l j.succ) := by
  rw [hingeBlock,rep.tree,cayley_eval]
  · rw [(c _).1,(c _).1,setting_eval _ _ _ _ _ h,vec_minus,vec_minus]
    change positions r.data v b l (D.tree.parent j) - fromPin r.data j =
      turn _ _ (positions r.data v b l j.succ - fromPin r.data j) ↔ _
    rw [rep.pin, sub_eq_iff_eq_add']
    rfl
  · rw [(c _).1,(c _).1]
    exact D.adjacent j

end
end Bloom.Search
