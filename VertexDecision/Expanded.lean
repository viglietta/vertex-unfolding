import VertexDecision.Peg
import VertexDecision.Skeleton

noncomputable section
namespace VertexDecision.Trace.Build.Skeleton
open Flare Cap Lock Lock.Plate
open scoped Classical

variable {U K : Type} (G : Skeleton U K)

abbrev Arm := K ⊕ Tags G.kind
abbrev Panels := U ⊕ Tags G.kind

def extended : Links G.Panels G.Arm := G.graph.attach (fun t => t.val.1)

theorem extended_tree [Fintype U] [Fintype K] [Nonempty U] : G.extended.Tree := by
  apply G.extended.tree (G.graph.attach_connected _ G.tree.1)
  obtain ⟨u⟩ := ‹Nonempty U›
  have e := G.graph.tree_card u G.tree
  simp only [Arm,Panels,Fintype.card_sum]
  omega

def joint (s : ℝ) : G.Arm ⊕ G.Arm → V2
  | .inl (.inl i) => (G.kind (G.graph.left i)).atFlag s (G.socket (.inl i)).flag
  | .inr (.inl i) => (G.kind (G.graph.right i)).atFlag s (G.socket (.inr i)).flag
  | .inl (.inr t) => (G.kind t.val.1).atFlag s (markAt t)
  | .inr (.inr _) => 0

theorem active (i : K ⊕ K) :
    (G.kind (G.graph.endAt i)).required (G.socket i).flag = true := by
  rw [Descriptor.required_flag]
  cases i with
  | inl i => exact (G.paired i).both.1
  | inr i => exact (G.paired i).both.2

theorem belongs (s : ℝ) (i : G.Arm ⊕ G.Arm) :
    G.joint s i ∈ Lock.Plate.corners (sheet G.kind s (G.extended.endAt i)) := by
  rcases i with (i|t)|(i|t)
  · exact Descriptor.flag_mem s (G.active (.inl i))
  · exact Descriptor.flag_mem s (marking t)
  · exact Descriptor.flag_mem s (G.active (.inr i))
  · exact List.mem_cons_self ..

variable {s : ℝ}

theorem own_unique (h : Tiny s) (i j : K ⊕ K)
    (a : G.graph.endAt i = G.graph.endAt j)
    (b : (G.kind (G.graph.endAt i)).atFlag s (G.socket i).flag =
      (G.kind (G.graph.endAt j)).atFlag s (G.socket j).flag) : i = j := by
  have g := G.active i
  rw [a] at b g
  exact G.unique _ _ a (Socket.injective (Descriptor.flag_unique h g (G.active j) b))

theorem tag_diff (h : Tiny s) (i : K ⊕ K) (t : Tags G.kind)
    (a : G.graph.endAt i = t.val.1)
    (b : (G.kind (G.graph.endAt i)).atFlag s (G.socket i).flag =
      (G.kind t.val.1).atFlag s (markAt t)) : False := by
  have g := G.active i
  rw [a] at b g
  have k := Descriptor.flag_unique h g (marking t) b
  generalize G.socket i = w at k
  cases w <;> unfold markAt at k <;> split at k <;> contradiction

theorem tag_unique (h : Tiny s) (t u : Tags G.kind) (a : t.val.1 = u.val.1)
    (b : (G.kind t.val.1).atFlag s (markAt t) =
      (G.kind u.val.1).atFlag s (markAt u)) : t = u := by
  have g := marking t
  rw [a] at g b
  have k := Descriptor.flag_unique h g (marking u) b
  obtain ⟨⟨x,y,z⟩,_⟩ := t
  obtain ⟨⟨r,p,q⟩,_⟩ := u
  cases z <;> cases q <;> simp [markAt] at a k ⊢ <;> exact ⟨a,k⟩

theorem distinct (h : Tiny s) (i j : G.Arm ⊕ G.Arm)
    (e : G.extended.endAt i = G.extended.endAt j) (b : G.joint s i = G.joint s j) : i = j := by
  rcases i with (i|t)|(i|t) <;> rcases j with (j|u)|(j|u)
  all_goals simp only [extended,Links.endAt,Links.attach,Sum.elim_inl,Sum.elim_inr] at e
  all_goals try contradiction
  · have k := G.own_unique h (.inl i) (.inl j) (Sum.inl.inj e) b
    rw [Sum.inl.inj k]
  · exact (G.tag_diff h (.inl i) u (Sum.inl.inj e) b).elim
  · cases G.own_unique h (.inl i) (.inr j) (Sum.inl.inj e) b
  · exact (G.tag_diff h (.inl j) t (Sum.inl.inj e).symm b.symm).elim
  · rw [G.tag_unique h t u (Sum.inl.inj e) b]
  · exact (G.tag_diff h (.inr j) t (Sum.inl.inj e).symm b.symm).elim
  · cases G.own_unique h (.inr i) (.inl j) (Sum.inl.inj e) b
  · exact (G.tag_diff h (.inr i) u (Sum.inl.inj e) b).elim
  · have k := G.own_unique h (.inr i) (.inr j) (Sum.inl.inj e) b
    rw [Sum.inr.inj k]
  · rw [show t = u from Sum.inr.inj e]

variable [Fintype U] [Fintype K] [Nonempty U]

def kit (h : Tiny s) : Kit G.Panels G.Arm :=
  ⟨G.extended,G.extended_tree,sheet G.kind s,sheet_ring h G.valid,
   G.joint s,G.belongs s,G.distinct h,factor G.kind s⟩

theorem installed (h : Tiny s) (f : G.Panels → V2 → V2) :
    (G.kit h).Placed f ↔ Installed G.kind s G.graph G.socket f := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun i => c (.inl i),fun t => c (.inr t)⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,b,?_⟩
    rintro (i|t)
    · exact c i
    · exact d t

theorem bounded (h : Tiny s) (u : G.Panels) :
    Flags.mass ((G.kit h).pins.plates.uses u) ≤ 18 :=
  ((G.kit h).sides u).trans (sheet_bound s G.valid u)

end VertexDecision.Trace.Build.Skeleton
