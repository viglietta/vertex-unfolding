import VertexDecision.PolicyAtomCost

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

variable {F V : Type} {bits m k : ℕ}

def corners (fs : List F) (vs : F → List V) : ℕ := (fs.flatMap vs).length

def rowCost (n total amount : ℕ) := (amount+1)*total + 2*n + 1

def pairCost (n total k amount : ℕ) := rowCost n total (times k amount)

def parentCost (n total k : ℕ) := (times k 7+1)*total + 4*n + 1

def charge (use : Bool) (size : ℕ) : ℕ := if use then size else 1

def localCost (p : Policy) (n total k : ℕ) :=
  merge (pairCost n total k 15) (merge (parentCost n total k)
    (merge (charge p.faceUp (times n 17))
      (merge (charge p.surface (pairCost n total k (times k (times k 19))))
        (merge (charge p.fan (pairCost n total k (times k 185)))
          (charge p.planar (pairCost n total k (pairCost n total k 377)))))))

def cost (p : Policy) (n total m k : ℕ) :=
  merge (ContactOptions.Printer.totalCost n m) (localCost p.canonical n total k)

theorem bound_charge (h : Bool) {f : Unit → Clause F V}
    (e : Bound (f ()) bits m) : Bound (testIf (h = true) f) bits (charge h m) := by
  cases h
  · exact Bound.const _
  exact e

variable (fs : List F) (vs : F → List V) (d : Frame F V)

theorem bound_rows (g : F → V → Clause F V) (h : ∀ a v, Bound (g a v) bits m) :
    Bound (allOf fs fun a => allOf (vs a) (g a)) bits
      (rowCost fs.length (corners fs vs) m) := by
  refine ⟨quad_all fun a => quad_all fun v => (h a v).quad,?_⟩
  induction fs with
  | nil => simp [rowCost,corners,allOf,Formula.size]
  | cons a fs ih =>
    have q := size_all (vs a) (g a) m (fun v => (h a v).small)
    change (allOf (vs a) (g a)).size + (allOf fs fun b => allOf (vs b) (g b)).size + 1 ≤ _
    simp only [rowCost,corners,List.length_cons,List.flatMap_cons,List.length_append,
      Nat.mul_add,Nat.mul_one] at ih ⊢
    omega

variable [DecidableEq F] [DecidableEq V]
    (degree : ∀ v, (star fs vs v).length ≤ k)
include degree

omit [DecidableEq F] in
theorem bound_pair (g : V → F → F → Clause F V)
    (h : ∀ v a b, Bound (g v a b) bits m) :
    Bound (everyPair fs vs g) bits (pairCost fs.length (corners fs vs) k m) :=
  bound_rows fs vs _ (fun a v => Bound.all (degree v) (h v a))

omit [DecidableEq F] in
theorem bound_locate :
    Bound (locate fs vs) bits (pairCost fs.length (corners fs vs) k 15) :=
  bound_pair fs vs degree _ bound_match

theorem bound_paths (root : F) :
    Bound (paths fs vs root) bits (parentCost fs.length (corners fs vs) k) := by
  let step := fun a v => someOf (star fs vs v) fun b =>
    Formula.and (.lt (depth b) (depth a)) (together v b a)
  have small (a : F) (v : V) : Bound (step a v) bits (times k 7) :=
    Bound.some (degree v) (bound_depth v a)
  have costs (ls : List F) :
      Bound (allOf ls fun a => Formula.or (.const (decide (a = root))) (someOf (vs a) (step a)))
        bits (parentCost ls.length (corners ls vs) k) := by
    refine ⟨quad_all fun a => ⟨trivial,quad_some fun v => (small a v).quad⟩,?_⟩
    induction ls with
    | nil => simp [parentCost,corners,allOf,Formula.size]
    | cons a ls ih =>
      have q := size_some (vs a) (step a) (times k 7) (fun v => (small a v).small)
      change 1 + (someOf (vs a) (step a)).size + 1 +
        (allOf ls fun b => Formula.or (.const (decide (b = root))) (someOf (vs b) (step b))).size
        + 1 ≤ _
      simp only [parentCost,corners,List.length_cons,List.flatMap_cons,List.length_append,
        Nat.mul_add,Nat.mul_one] at ih ⊢
      omega
  exact costs fs

omit [DecidableEq F] in
theorem bound_surface : Bound (surface fs vs d) bits
    (pairCost fs.length (corners fs vs) k (times k (times k 19))) := by
  refine bound_pair fs vs degree _ fun v a c => Bound.all (degree v) fun b =>
    Bound.all (degree v) fun i => bound_testIf ?_ (by decide)
  exact bound_ifTogether _ _ _ (bound_ifTogether _ _ _ (bound_together _ _ _))

omit [DecidableEq F] in
theorem bound_fans : Bound (fans fs vs d) bits
    (pairCost fs.length (corners fs vs) k (times k 185)) := by
  refine bound_pair fs vs degree _ fun v a b => Bound.all (degree v) fun c =>
    bound_testIf ?_ (by decide)
  exact bound_ifTogether _ _ _ (bound_ifTogether _ _ _ (bound_ccw _ _ _ _ _ _ _))

theorem bound_plane : Bound (plane fs vs d) bits
    (pairCost fs.length (corners fs vs) k (pairCost fs.length (corners fs vs) k 377)) :=
  bound_pair fs vs degree _ fun v a c =>
    bound_pair fs vs degree _ fun t b i => bound_branch d v t a c b i

theorem bound_local (root : F) (p : Policy) : Bound (localTests fs vs d root p) bits
    (localCost p fs.length (corners fs vs) k) := by
  refine (bound_locate fs vs degree).and ((bound_paths fs vs degree root).and ?_)
  exact (bound_charge _ (Bound.all le_rfl (bound_oriented d))).and
    ((bound_charge _ (bound_surface fs vs d degree)).and
      ((bound_charge _ (bound_fans fs vs d degree)).and
        (bound_charge _ (bound_plane fs vs d degree))))

variable (pos : V → Point) (root : F) (p : Policy)

theorem bound_build {l : ℕ} (arity : ∀ i, (vs i).length ≤ m) (bound : CoordBound pos l) :
    Bound (build fs vs d pos root p) (2*l+4) (cost p fs.length (corners fs vs) m k) := by
  refine Bound.and ?_ (bound_local fs vs d degree root p.canonical)
  have h := ContactOptions.Printer.cap_build fs vs arity pos root p.points p.tree bound
  have e := Formula.mapVars_preserve (Sum.inl : ContactOptions.Printer.Vars F V → Vars F V)
    (ContactOptions.Printer.build fs vs pos root p.points p.tree) (2*l+4)
  exact ⟨e.2.mpr h.1,e.1.trans_le h.2⟩

theorem upper [Fintype F] [Fintype V] {l : ℕ} (arity : ∀ i, (vs i).length ≤ m)
    (bound : CoordBound pos l) (full : ∀ i, i ∈ fs)
    {face : F → V3 → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj) :
    (build fs vs d pos root p).size ≤ cost p fs.length (corners fs vs) m k ∧
    (build fs vs d pos root p).quadratic (2*l+4) ∧
    ((∃ w, (build fs vs d pos root p).eval w) ↔ Unfolds p d (spatial ∘ pos) (uses vs)) := by
  have h := bound_build fs vs d degree pos root p arity bound
  exact ⟨h.small,h.quad,correct fs vs d pos root full p P⟩

omit degree in
theorem universal [Fintype F] [Fintype V] {l : ℕ} (arity : ∀ i, (vs i).length ≤ m)
    (bound : CoordBound pos l) (full : ∀ i, i ∈ fs)
    {face : F → V3 → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere face (spatial ∘ pos) (uses vs) adj) :
    (build fs vs d pos root p).size ≤ cost p fs.length (corners fs vs) m fs.length ∧
    (build fs vs d pos root p).quadratic (2*l+4) ∧
    ((∃ w, (build fs vs d pos root p).eval w) ↔ Unfolds p d (spatial ∘ pos) (uses vs)) :=
  upper fs vs d (fun _ => List.length_filter_le _ _) pos root p arity bound full P

end VertexDecision.PolicyPrint
