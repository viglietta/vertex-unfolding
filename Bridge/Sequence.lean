import Bridge.Padded

namespace Bridge.Sequence
open SingleCut Plan Padded
noncomputable section

def interleave {X : Type} : List X → List (List X) → List X
  | ps, [] => ps
  | [], gs => gs.flatten
  | p::ps, g::gs => p :: (g ++ interleave ps gs)

theorem interleave_perm {X : Type} (ps : List X) (gs : List (List X)) :
    (interleave ps gs).Perm (ps ++ gs.flatten) := by
  induction gs generalizing ps with
  | nil => simp [interleave]
  | cons g gs ih =>
    cases ps with
    | nil => simp [interleave]
    | cons p ps =>
      simp only [interleave,List.cons_append,List.flatten_cons]
      exact List.Perm.cons p (((ih ps).append_left g).trans
        (List.perm_append_comm_assoc g ps gs.flatten))

variable {ι : Type} (d : Problem ι)

def groups : List (List (Point d)) :=
  d.labels.map (fun l => [.P l,.Q l,.Y l]) ++
    (Slots.items d.cnf).map (fun j => [.ordinary j])

def middle := interleave (pads d) (groups d)
def order : List (Point d) := .first :: (middle d ++ [.last])

theorem separators : (groups d).length + 1 ≤ (pads d).length := by
  simp only [groups,List.length_append,List.length_map,pads,List.length_finRange]
  exact (sizes d).1

private theorem collect {X Y : Type} (f g k : X → Y) (l : List X) :
    (l.map (fun x => [f x,g x,k x])).flatten.Perm (l.map f ++ (l.map g ++ l.map k)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append]
    apply List.Perm.cons
    refine (List.Perm.cons _ (List.Perm.cons _ ih)).trans ?_
    apply List.Perm.trans _ List.perm_middle.symm
    apply List.Perm.cons
    rw [← List.append_assoc,← List.append_assoc (l.map f)]
    exact List.perm_middle.symm

theorem middle_perm : (middle d).Perm (rest d) := by
  unfold middle
  apply List.Perm.trans (interleave_perm _ _)
  simp only [rest,Inventory.items,groups,List.flatten_append,List.append_assoc]
  apply List.Perm.append_left
  have ones (xs : List (Slots.Item d.cnf)) :
      (xs.map (fun j => [(Vertex.ordinary j : Point d)])).flatten = xs.map Vertex.ordinary := by
    induction xs with
    | nil => rfl
    | cons j xs ih => simp [ih]
  rw [ones]
  refine ((collect Vertex.P Vertex.Q Vertex.Y d.labels).append_right _).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

theorem order_perm : (order d).Perm (.first :: .last :: rest d) := by
  apply List.Perm.cons
  exact (List.perm_append_comm).trans (List.Perm.cons _ (middle_perm d))

theorem length : (order d).length = count d := by
  rw [(order_perm d).length_eq,List.length_cons,List.length_cons]
  have := rest_length d
  omega

private theorem injective_map {X Y : Type} (f : X → Y) (inj : ∀ x y, f x = f y → x = y)
    (l : List X) (nd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,other⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih other⟩
    rintro h
    obtain ⟨j,p,eq⟩ := List.mem_map.mp h
    exact fresh ((inj j x eq) ▸ p)

theorem full : (Vertex.left :: Vertex.right :: order d).Nodup := by
  apply ((order_perm d).cons .right |>.cons .left).nodup_iff.mpr
  have hp := injective_map (Vertex.P : ι × Bool → Point d)
    (fun _ _ => Vertex.P.inj) d.labels d.label_nd
  have hq := injective_map (Vertex.Q : ι × Bool → Point d)
    (fun _ _ => Vertex.Q.inj) d.labels d.label_nd
  have hy := injective_map (Vertex.Y : ι × Bool → Point d)
    (fun _ _ => Vertex.Y.inj) d.labels d.label_nd
  have hs := injective_map (Vertex.spacer : Fin (s d) → Point d)
    (fun _ _ => Vertex.spacer.inj) _ (List.nodup_finRange _)
  have ho := injective_map (Vertex.ordinary : Slots.Item d.cnf → Point d)
    (fun _ _ => Vertex.ordinary.inj) _ (Slots.nodup d.cnf)
  simp only [rest,pads,Inventory.items,Problem.hardware,List.nodup_append,hp,hq,hy,hs,ho,
    List.nodup_cons,List.mem_append,List.mem_map,List.mem_cons,true_and]
  repeat' apply And.intro
  all_goals grind only

theorem listed (v : Point d) : v ∈ Vertex.left :: Vertex.right :: order d := by
  apply ((order_perm d).cons .right |>.cons .left).mem_iff.mpr
  cases v <;> simp [rest,pads,Inventory.items,Problem.hardware,d.label_mem,Slots.allItems]

end
end Bridge.Sequence
