import Blooming.SearchPacket
import Blooming.Target

namespace Bloom.Search.Binary
open Target
variable {n : Nat}

theorem scalar_length (q : ℚ) : (rational q).length + 2 = (Target.scalar q).length := by
  simp [rational,natural_length,Target.scalar,Target.natural]
  omega

theorem split_product {α β : Type} (xs : List α) (ys : List β) (f : α × β → Word) :
    ((xs.product ys).flatMap f).length =
      (xs.flatMap (fun x => ys.flatMap (fun y => f (x,y)))).length := by
  simp only [List.product,List.flatMap_assoc,List.flatMap_map]

theorem replace {α : Type} (xs : List α) (f g : α → Word)
    (h : ∀ i, (f i).length ≤ (g i).length) :
    (xs.flatMap f).length ≤ (xs.flatMap g).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    exact Nat.add_le_add (h x) ih

theorem replace_scalars {α : Type} (xs : List α) (f : α → ℚ) :
    (xs.flatMap (fun x => rational (f x))).length ≤
      (xs.flatMap (fun x => Target.scalar (f x))).length :=
  replace xs _ _ (fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (scalar_length _)))

theorem share {α : Type} (xs : List α) (f g : α → Word) :
    (xs.flatMap f).length + (xs.flatMap g).length =
      (xs.flatMap (fun x => f x ++ g x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    omega

def normals (r : Packet n) (f : Face n) :=
  (List.finRange 3).flatMap (fun i => Target.scalar (r.data (.inl (f,i))))
def offsets (r : Packet n) (f : Face n) := Target.scalar (r.data (.inr (.inl f)))
def supports (r : Packet n) := (List.finRange (n+1)).flatMap (fun f => normals r f ++ offsets r f)
def hinges (r : Packet n) := (List.finRange n).flatMap (fun j =>
  Target.natural (r.tree.parent j).val ++
    (List.finRange 3).flatMap (fun i => Target.scalar (r.data (.inr (.inr (j,i))))))

theorem values_bound (r : Packet n) :
    n + (values r.data (fields n)).length ≤ (supports r).length + (hinges r).length := by
  simp only [values,fields,List.flatMap_append,List.length_append,List.flatMap_map,
    split_product]
  have a := replace (List.finRange (n+1))
    (fun f => (List.finRange 3).flatMap (fun i => rational (r.data (.inl (f,i)))))
    (normals r) (fun f => replace_scalars (List.finRange 3) (fun i => r.data (.inl (f,i))))
  have b := replace_scalars (List.finRange (n+1)) (fun f => r.data (.inr (.inl f)))
  have c := replace (List.finRange n)
    (fun j => (List.finRange 3).flatMap (fun i => rational (r.data (.inr (.inr (j,i))))))
    (fun j => (List.finRange 3).flatMap (fun i => Target.scalar (r.data (.inr (.inr (j,i))))))
    (fun j => replace_scalars (List.finRange 3) (fun i => r.data (.inr (.inr (j,i)))))
  have e : n ≤ ((List.finRange n).flatMap
      (fun j => Target.natural (r.tree.parent j).val)).length := by
    suffices ∀ xs : List (Fin n), xs.length ≤ (xs.flatMap
        (fun j => Target.natural (r.tree.parent j).val)).length by
      simpa only [List.length_finRange] using this (List.finRange n)
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons j xs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      have h : 1 ≤ (Target.natural (r.tree.parent j).val).length := by
        simp [Target.natural]; omega
      omega
  rw [supports,←share,hinges,←share (List.finRange n)
    (fun j => Target.natural (r.tree.parent j).val)]
  have combine {i j k l p q a b : Nat} (u : i ≤ j) (v : k ≤ l) (w : p ≤ q) (z : a ≤ b) :
      a+(i+k+p) ≤ j+l+(b+q) := by omega
  exact combine a b c e

theorem drawing_header (d : Drawing n) :
    n ≤ (header d.packet.data).length ∧ (header d.packet.data).length ≤ d.word.length := by
  have a := values_bound d.packet
  have h : 1 ≤ (Target.natural n).length := by simp [Target.natural]; omega
  rw [header,List.length_append,unary_length]
  change _ ∧ _ ≤ (Target.natural n ++ Target.natural d.vertices.length ++
    d.vertices.flatMap point ++ supports d.packet ++ hinges d.packet).length
  simp only [List.length_append]
  omega

theorem drawing_size (d : Drawing n) (m : Mode) (s : Pose n) (i : Fin n)
    (b : Block n) (hb : b ∈ query d.packet.tree m s i) :
    (question d.packet.data b).length ≤ queryLimit d.word.length := by
  obtain ⟨f,g,rfl⟩ := (query_mem ..).mp hb
  have h := branch_cost d.packet.tree m s i f g
  obtain ⟨a,e⟩ := drawing_header d
  rw [question,List.length_append]
  exact Nat.add_le_add e (Nat.le_trans (block_cost _) (Nat.mul_le_mul (by omega) (by omega)))

end Bloom.Search.Binary
