import VertexDecision.FrameRecoverBinary

namespace VertexDecision.FrameRecover
open Flare Scan VertexDecision.Topology

variable {F V : Type} (fs : Index F) (vs : Index V) (u : F → V → Prop) (a : V → V → Prop)
    [∀ f i, Decidable (u f i)] [DecidableRel a]
    [Fintype F] [Fintype V] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)

omit [Fintype F] [Fintype V] in
theorem nodup (hf : fs.entries.Nodup) (hv : vs.entries.Nodup) :
    (darts fs vs u a).Nodup :=
  List.Nodup.filter _ (hf.product (hv.product hv))

include h

theorem dart_count (hf : fs.entries.Nodup) (hv : vs.entries.Nodup) :
    (darts fs vs u a).length = 2 * Flags.size u := by
  let q : F × V → V → Prop := fun z i => a z.2 i ∧ u z.1 z.2 ∧ u z.1 i
  have twice : Flags.size q = Flags.size u * 2 := by
    apply Flags.twice (fun z : F × V => u z.1 z.2) q _ (fun _ _ e => e.2.1)
    intro z e
    simpa only [q,e,true_and] using h.twoSides _ _ e
  have agree : Flags.mass (Good u a) = Flags.size q := by
    apply Flags.image _ _ (fun z => (z.1.1,z.1.2,z.2))
    · exact fun x y t => congrArg (fun w : Dart F V => ((w.1,w.2.1),w.2.2)) t
    intro d
    exact ⟨fun m => ⟨((d.1,d.2.1),d.2.2),m,rfl⟩,by rintro ⟨z,m,rfl⟩; exact m⟩
  rw [← Flags.list (Good u a) _ (nodup fs vs u a hf hv)
    (fun d => (mem_darts fs vs u a d).symm),agree,twice,mul_comm]

variable [DecidableEq F] [DecidableEq V]

omit h [DecidableEq F] [DecidableEq V] in
theorem product_length {X : Type} (xs ys : List X) (p : X → X → Prop) [DecidableRel p]
    (k : ℕ) (h : ∀ x ∈ xs, (ys.filter (fun y => decide (p x y))).length ≤ k) :
    (((xs.product ys).filter (fun z => decide (p z.1 z.2))).length) ≤ xs.length * k := by
  induction xs with
  | nil => simp [List.product]
  | cons x xs ih =>
    have t := ih (fun y w => h y (List.mem_cons_of_mem _ w))
    simp only [List.product,List.flatMap_cons,List.filter_append,List.length_append,
      List.length_cons,Nat.succ_mul,List.filter_map,List.length_map]
    exact (Nat.add_le_add (h x (.head _)) t).trans_eq (Nat.add_comm _ _)

omit h [Fintype F] [Fintype V] in
theorem arc_length (l : List (Dart F V × Dart F V)) :
    (l.flatMap fun t => if Switch t.1 t.2 then
      [Arc.mk (t.1,true) (t.2,false) (),Arc.mk (t.1,false) (t.2,true) ()] else []).length =
      2 * (l.filter fun t => decide (Switch t.1 t.2)).length := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    by_cases b : Switch d.1 d.2 <;> simp [b,ih]
    omega

omit [DecidableEq F] [DecidableEq V] h in
theorem second {X : Type} {p : X → Prop} {x : X} (e : ExactlyTwo p) (m : p x) :
    ∃ y, ∀ z, p z → x ≠ z → z = y := by
  obtain ⟨i,j,_,t⟩ := e
  rcases (t _).mp m with rfl|rfl
  · exact ⟨j,fun z w k => ((t _).mp w).resolve_left k.symm⟩
  exact ⟨i,fun z w k => ((t _).mp w).resolve_right k.symm⟩

theorem arc_bound (hf : fs.entries.Nodup) (hv : vs.entries.Nodup) :
    (arcs fs vs u a).length ≤ 12 * Flags.size u := by
  let l := darts fs vs u a
  have few (d : Dart F V) (e : d ∈ l) :
      (l.filter (fun y => decide (Switch d y))).length ≤ 3 := by
    obtain ⟨f,i,j⟩ := d
    obtain ⟨ij,fi,fj⟩ := (mem_darts _ _ _ _ _).mp e
    obtain ⟨g,kg⟩ := second (h.closed i j ij) (x:=f) ⟨fi,fj⟩
    obtain ⟨w,kw⟩ := second (h.twoSides i f fi) (x:=j) ⟨ij,fj⟩
    have sub : l.filter (fun y => decide (Switch (f,i,j) y)) ⊆ [(f,j,i),(f,i,w),(g,i,j)] := by
      rintro ⟨k,b,c⟩ m
      obtain ⟨m,q⟩ := List.mem_filter.mp m
      have t := (mem_darts _ _ _ _ _).mp m
      have z := of_decide_eq_true q
      simp only [Switch] at z
      rcases z with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,n⟩|⟨n,rfl,rfl⟩
      · exact .head _
      · have r := kw c ⟨t.1,t.2.2⟩ n
        simp [r]
      have r := kg k t.2 n
      simp [r]
    exact List.Nodup.length_le_of_subset (List.Nodup.filter _ (nodup fs vs u a hf hv)) sub
  have t := product_length l l Switch 3 few
  unfold arcs
  rw [arc_length]
  refine (Nat.mul_le_mul_left 2 t).trans_eq ?_
  unfold l
  rw [dart_count fs vs u a h hf hv]
  ring

theorem scan_bound (hf : fs.entries.Nodup) (hv : vs.entries.Nodup) :
    let r := (start fs vs u a,true)
    let es := arcs fs vs u a
    let k := budget fs vs u a
    (run r es k).1 = search r es k ∧ (run r es k).2 ≤ 384 * (Flags.size u)^3 := by
  refine ⟨(run_spec _ _ _).1,(run_spec _ _ _).2.trans ?_⟩
  refine (Nat.mul_le_mul_right _ (arc_bound fs vs u a h hf hv)).trans_eq ?_
  unfold budget
  rw [dart_count fs vs u a h hf hv]
  ring

omit h in
theorem linear (t : Table) (good : t.valid) :
    Flags.size t.includes + 4 = 2 * (t.rows.length + t.coordinates.length) := by
  have z := table_sphere t good
  rw [← Flags.darts t.includes (Rim.byRows t.includes) z.closed z.twoSides,← z.euler]
  simp [Table.Faces,add_comm]

omit h in
theorem count_le (t : Table) (good : t.valid) : Flags.size t.includes ≤ 2*t.size := by
  have := linear t good
  unfold Table.size
  omega

end VertexDecision.FrameRecover
