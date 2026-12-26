import VertexDecision.UniversalWireSize

noncomputable section
namespace VertexDecision.Universal.Exclusive

variable {F G A : Type} {P Q : List (Pin F)} {f : F → G} {x : F × XY} {y : G × XY}

def ends (p : Pin F) := [(p.src,p.left),(p.dst,p.right)]
def slots (P : List (Pin F)) := P.flatMap ends
def Clear (P : List (Pin F)) := (slots P).Nodup

def incidence (P : List (Pin F)) (a : Fin P.length × Bool) : F × XY :=
  let p := P.get a.1
  if a.2 then (p.src,p.left) else (p.dst,p.right)

theorem ends_mem {p : Pin F} : x ∈ ends p ↔ x = (p.src,p.left) ∨ x = (p.dst,p.right) := by
  simp [ends]

theorem slot_iff : x ∈ slots P ↔ ∃ p ∈ P, x = (p.src,p.left) ∨ x = (p.dst,p.right) := by
  simp only [slots,List.mem_flatMap,ends_mem]

theorem Clear.injective (h : Clear P) : Function.Injective (incidence P) := by
  obtain ⟨one,two⟩ := List.nodup_flatMap.mp h
  have mem (i : Fin P.length) (b : Bool) : incidence P (i,b) ∈ ends (P.get i) := by
    cases b <;> simp [incidence,ends]
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  rcases lt_trichotomy i j with l|rfl|g
  · exact ((List.pairwise_iff_get.mp two i j l) (mem i a) (eq.symm ▸ mem j b)).elim
  · have ne := one _ (List.get_mem _ i)
    simp only [ends,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at ne
    cases a <;> cases b
    · rfl
    · exact (ne.1 eq.symm).elim
    · exact (ne.1 eq).elim
    rfl
  exact ((List.pairwise_iff_get.mp two j i g) (mem j b) (eq ▸ mem i a)).elim

theorem Clear.append (a : Clear P) (b : Clear Q)
    (d : ∀ x ∈ slots P, x ∉ slots Q) : Clear (P ++ Q) := by
  rw [Clear,slots,List.flatMap_append]
  exact List.Nodup.append a b (fun {_} => d _)

theorem slots_map (P : List (Pin F)) (f : F → G) :
    slots (P.map (Pin.map f)) = (slots P).map (Prod.map f id) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [slots,List.map_cons,List.flatMap_cons,List.map_append] at *
    rw [ih]
    rfl

theorem mapped : y ∈ slots (P.map (Pin.map f)) ↔
    ∃ x ∈ slots P, (f x.1,x.2) = y := by
  rw [slots_map,List.mem_map]
  rfl

theorem Clear.map (a : Clear P) (inj : Function.Injective f) : Clear (P.map (Pin.map f)) := by
  rw [Clear,slots_map]
  exact List.Nodup.map (fun x y h => Prod.ext (inj (congrArg Prod.fst h))
    (congrArg (@Prod.snd G XY) h)) a

theorem packet {l : List A} {g : A → List (Pin F)} (h : l.Nodup)
    (a : ∀ i, Clear (g i)) (d : ∀ i j, i ≠ j → ∀ x ∈ slots (g i), x ∉ slots (g j)) :
    Clear (l.flatMap g) := by
  rw [Clear,slots,List.flatMap_assoc]
  apply List.nodup_flatMap.mpr
  exact ⟨fun i _ => a i,h.imp (fun {i j} ne {_} => d i j ne _)⟩

theorem homogeneous (same : ∀ p ∈ P, p.left = p.right)
    (ne : ∀ p ∈ P, p.src ≠ p.dst) (d : (P.map Pin.left).Nodup) : Clear P := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p hp => ?_,?_⟩
  · simp [ends,ne p hp]
  rw [List.Nodup,List.pairwise_map] at d
  apply (List.Pairwise.and_mem.mp d).imp
  intro p q h z i j
  obtain ⟨hp,hq,neq⟩ := h
  simp only [ends_mem,← same p hp,← same q hq] at i j
  rcases i with rfl|rfl <;> rcases j with e|e <;> exact neq (congrArg Prod.snd e)

end VertexDecision.Universal.Exclusive
