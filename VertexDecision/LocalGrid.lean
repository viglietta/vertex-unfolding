import VertexDecision.Carriers
namespace VertexDecision.Trace
open Rail

def Slot.unbring (s : Slot) (p : Pt) := if s.swap then (p-s.origin).swap else p-s.origin

theorem Slot.image (s : Slot) (p : Pt) (U : Set Pt) :
    p ∈ s.bring '' U ↔ s.unbring p ∈ U := by
  constructor
  · rintro ⟨x,m,rfl⟩
    cases h : s.swap <;> simpa [unbring,bring,h]
  · intro m
    exact ⟨_,m,by cases h : s.swap <;> simp [unbring,bring,h]⟩

instance (p : Pt) : Decidable (line p) := by unfold line; infer_instance
instance (p : Pt) (r : Pole) : Decidable (r.lead p) := by unfold Pole.lead; dsimp; infer_instance

def upperTest (b : Plan) (p : Pt) : Bool :=
  decide (line p) || (List.finRange 8).any fun i =>
    match b i with
    | none => false
    | some r => decide (r.lead (p-a i))

theorem upperTest_iff (b : Plan) (p : Pt) :
    upperTest b p = true ↔ p ∈ upper b := by
  simp only [upperTest,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_finRange,
    true_and,upper,Set.mem_ofPred_eq]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  cases b i <;> simp

def joinTest (s : Slot) (b : Plan) (v : Node) (p : Pt) :=
  let x := s.unbring p
  (decide (v = s.left) && upperTest b x) ||
  (decide (v = s.right) && upperTest (Rail.reverse b) (-x))

theorem joinTest_iff (s : Slot) (b : Plan) (v : Node) (p : Pt) :
    joinTest s b v p = true ↔ s.joins b v p := by
  simp only [joinTest,Slot.joins,Slot.image,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,upperTest_iff,Rail.lower,Set.mem_ofPred_eq]

def around : Node → List Slot
  | .main i j => [.across i j,.rise i j,.diagonal i j,.lower i j,
    .across (i-1) j,.rise 0 (j-1),.link (i-1) (j-1),.diagonal (i-1) (j-1),
    .upper (i-2) (j-1)]
  | .aux i j => [.link i j,.upper i j,.rise (i+1) j,.lower i j]

theorem around_mem {s : Slot} {b : Plan} {v : Node} {p : Pt} (m : s.joins b v p) :
    s ∈ around v := by
  rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
  · cases s <;> simp [Slot.left,around]
  · cases s with
    | rise i j => cases i <;> simp [Slot.right,around]
    | _ => simp [Slot.right,around]

instance (L : ℕ) (s : Slot) : Decidable (s.used L) := by
  cases s <;> unfold Slot.used <;> infer_instance

instance (p : Pt) (v : Node) : Decidable (v.foot 160 p) := by
  cases v <;> simp only [Node.foot,regular,wing,middle,branch] <;> infer_instance

def pathTest (L : ℕ) (A : Plans) (v : Node) (p : Pt) :=
  decide (v.foot 160 p) || (around v).any fun s => decide (s.used L) && joinTest s (A s) v p

theorem pathTest_iff (L : ℕ) (A : Plans) (v : Node) (p : Pt) :
    pathTest L A v p = true ↔ p ∈ paths L A v := by
  simp only [pathTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    joinTest_iff,paths,Set.mem_ofPred_eq]
  exact or_congr Iff.rfl ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h,g⟩ =>
    ⟨s,around_mem g,h,g⟩⟩

instance (x y : ℤ) : Decidable (offset x y) := by unfold offset; infer_instance

def coarseSources (x : ℤ) := [x/4,x/4+1]

theorem coarseSources_mem {x y : ℤ} (h : |x-4*y| ≤ 2) : y ∈ coarseSources x := by
  rw [abs_le] at h
  simp only [coarseSources,List.mem_cons,List.not_mem_nil,or_false]
  omega

def cellTest (L : ℕ) (A : Plans) (v : Node) (q : Pt) : Bool :=
  (coarseSources q.1).any fun i => (coarseSources q.2).any fun j =>
    decide (offset (q.1-4*i) (q.2-4*j)) && pathTest L A v (i,j)

theorem cellTest_iff (L : ℕ) (A : Plans) (v : Node) (q : Pt) :
    cellTest L A v q = true ↔ q ∈ carrier L A v := by
  simp only [cellTest,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,pathTest_iff]
  constructor
  · rintro ⟨i,_,j,_,o,h⟩
    exact ⟨(i,j),h,o⟩
  · rintro ⟨⟨i,j⟩,h,o⟩
    have z := bound_stamp o
    exact ⟨i,coarseSources_mem z.1,j,coarseSources_mem z.2,o,h⟩

end VertexDecision.Trace
