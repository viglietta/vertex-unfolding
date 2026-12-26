import VertexDecision.DiskTrimBounds

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Patch
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    {G : Links T (Nonroot r)}

private theorem wall_cells (hit : L.Hits G sel) (p : P) (ne : p ≠ special) :
    ∃ u : Fin 8 → Ordinary P sel, Function.Injective u ∧
      ∀ i, L.uses special (u i).val (.inr (hub (L.wall (some p)))) := by
  let s := L.wall (some p)
  let l : List (Raw T P) := [.inl s,.inl (turn s),.inr (.inl s),.inr (.inr (0,true,p)),
    .inr (.inr (1,false,p)),.inr (.inr (1,true,p)),.inr (.inr (2,false,p)),.inr (.inr (2,true,p))]
  have nd : l.Nodup := by simp [l,(turn_ne s).symm]
  have avoid (e : Nonroot r) : (sel e,e.val) ≠ s :=
    fun h => (hit e).2.1 ((L.fixed _).mpr ⟨some p,h.symm⟩)
  have free (i : Fin 8) : l.get i ∉ Set.range (chosen sel) := by
    rintro ⟨j,eq⟩
    have a := eq.symm ▸ l.get_mem i
    change chosen sel j ∈ l at a
    rcases j with e|q
    · simp [l,chosen,avoid] at a
    · simp [l,chosen] at a
  refine ⟨fun i => ⟨_,free i⟩,fun _ _ h => nd.get_inj_iff.mp (congrArg Subtype.val h),?_⟩
  suffices ∀ x ∈ l, L.uses special x (.inr (hub (L.wall (some p)))) from
    fun i => this (l.get i) (l.get_mem i)
  intro x a
  simp only [l,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · left
    simp only [roof,sector,prev_turn,s]
  · change (L.roof special (.inr (.inl (L.wall (some p))))).has _
    rw [L.roof_wall]
    exact .inl rfl
  all_goals right; right; simp [roof,notch,entryFan,host,ne]

private theorem two_rows_at (c : Ordinary P sel) (x : Corner V T P)
    (h : L.uses special c.val x) :
    ∃ f : Bool → Row, Function.Injective f ∧
      ∀ b, L.holds special sel order (.inr (f b,c)) (corner x) := by
  obtain ⟨i,rfl⟩ := (orig_iff (L.roof special c.val) (order c) x).mpr h
  have rows : ∀ i : Fin 3, ∃ j k : Row, j ≠ k ∧ .inl i ∈ Patch.cycle j ∧
      .inl i ∈ Patch.cycle k := by decide
  obtain ⟨j,k,ne,a,d⟩ := rows i
  refine ⟨fun b => if b then j else k,?_,?_⟩
  · intro b c h
    cases b <;> cases c <;> simp [ne,ne.symm] at *
  · intro b
    exact ⟨.inl i,by cases b; exact d; exact a,rfl⟩

theorem wall_seventeen (hit : L.Hits G sel) (p : P) (ne : p ≠ special) :
    ∃ f : Option (Fin 8 × Bool) → Piece P sel, Function.Injective f ∧
      ∀ j, L.holds special sel order (f j) (corner (.inr (hub (L.wall (some p))))) := by
  obtain ⟨u,inj,old⟩ := L.wall_cells special sel hit p ne
  choose row good h using fun i => L.two_rows_at special sel order (u i) _ (old i)
  let f : Option (Fin 8 × Bool) → Piece P sel
    | none => .inl (.inr p)
    | some (i,b) => .inr (row i b,u i)
  refine ⟨f,?_,?_⟩
  · rintro (_|⟨i,b⟩) (_|⟨k,c⟩) e <;> try rfl
    · contradiction
    · contradiction
    obtain ⟨a,d⟩ := Prod.mk.inj (Sum.inr.inj e)
    obtain rfl := inj d
    rw [good i a]
  rintro (_|⟨i,b⟩)
  · refine ⟨_,?_,rfl⟩
    change (L.roof special (.inr (.inr (0,false,p)))).has _
    rw [L.roof_start]
    exact .inl rfl
  exact h i b

variable [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "use26" => L.trimUses special sel order chart C count g

private theorem core_seventeen (hit : L.Hits G sel) (p : P) (ne : p ≠ special) :
    let s := L.wall (some p)
    ∃ f : Option (Fin 8 × Bool) → CoreF U P sel, Function.Injective f ∧
      ∀ j, L.coreUses special sel order C count (f j)
        (socket sel (along (interior s.2)) s.1) := by
  obtain ⟨f,inj,h⟩ := L.wall_seventeen special sel order hit p ne
  let e := shellEquiv (U:=U) special sel
  have pieces (x : Piece P sel) : ∃ z, e (.inl (.inl x)) = .inl z := by
    rcases x with (a|p)|⟨k,c⟩ <;> exact ⟨_,rfl⟩
  choose k eq using fun j => pieces (f j)
  refine ⟨k,?_,?_⟩
  · intro i j same
    exact inj (Sum.inl.inj (Sum.inl.inj (e.injective (by rw [eq i,eq j,same]))))
  intro i
  unfold coreUses shellUses
  rw [show (shellEquiv (U:=U) special sel).symm (.inl (k i)) = .inl (.inl (f i)) from
    e.symm_apply_eq.mpr (eq i).symm]
  exact h i

theorem wall_trim_lower (hit : L.Hits G sel) (p : P) (ne : p ≠ special)
    (d : UnitDisk P sel) (i : Fin 3)
    (ed : along (interior (L.wall (some p)).2) = d) (ei : (L.wall (some p)).1 = i)
    {n : ℕ} (q : Few (fun f => use26 f (.inl (socket sel d i))) n) :
    17 + (Trim.capacity (g d) ((chart d).symm i) + 2) ≤ n := by
  subst d i
  let s := L.wall (some p)
  let d : UnitDisk P sel := along (interior s.2)
  let i := (chart d).symm s.1
  let t := Finset.univ.filter (fun j => Trim.sees (g d) j i)
  obtain ⟨f,inj,h⟩ := L.core_seventeen special sel order C count hit p ne
  let a : Option (Fin 8 × Bool) ⊕ (↥t) → TrimF U P sel
    | .inl u => .inl (f u)
    | .inr j => .inr (d,Trim.side j.val)
  have one : Function.Injective a := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (inj (Sum.inl.inj e))
    · contradiction
    · contradiction
    exact congrArg Sum.inr (Subtype.ext (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj e)).2).2)
  obtain ⟨b,k,m⟩ := q
  have all (x) : a x ∈ b := by
    apply m
    rcases x with x|j
    · exact h x
    refine ⟨.inl i,⟨rfl,(Finset.mem_filter.mp j.property).2⟩,?_⟩
    simp only [trimPoint,i,Equiv.apply_symm_apply]
    rfl
  have le := Fintype.card_le_of_injective (fun x => (⟨a x,all x⟩ : b))
    (fun _ _ e => one (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    show t.card = _ from Trim.rim_size (g d) i] at le
  exact le.trans k

theorem pair_blocks_26 (hit : L.Hits G sel) (p q : P) (np : p ≠ special)
    (nq : q ≠ special) (neq : p ≠ q) (tile : (L.wall (some p)).2 = (L.wall (some q)).2) :
    let d : UnitDisk P sel := along (interior (L.wall (some q)).2)
    ∃ i, ¬Few (fun f => use26 f (.inl (socket sel d i))) 26 := by
  let d : UnitDisk P sel := along (interior (L.wall (some q)).2)
  let i := (L.wall (some p)).1
  let j := (L.wall (some q)).1
  have ne : i ≠ j := fun e => neq (Option.some.inj (L.wall_injective (Prod.ext e tile)))
  have lim := L.wall_trim_lower special sel order chart C count g hit
  have small : ∀ a b, 17 + (Trim.capacity a b + 2) ≤ 26 → a = b := by decide
  change ∃ i, ¬Few (fun f => use26 f (.inl (socket sel d i))) 26
  by_contra! bad
  have x := small _ _ (lim p np d i (by rw [tile]) rfl (bad i))
  have y := small _ _ (lim q nq d j rfl rfl (bad j))
  exact ne ((chart d).symm.injective (x.symm.trans y))

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Blocks.Cycles
open scoped Classical
variable {Z F V W : Type} {D : Blocks Z F V W} (C : D.Cycles)

private theorem quad_strip (f : F) (a b c d : Z)
    (sa : D.seed f = a) (ab : D.next a = b) (bc : D.next b = c)
    (cd : D.next c = d) (da : D.next d = a) :
    (C.border b).2 = (C.border c).2 := by
  have bl : D.block a = f := sa ▸ D.inside f
  have ha : D.hub a = a := (congrArg D.seed bl).trans sa
  have hb : D.hub b = a := by rw [← ab,D.hub_next,ha]
  have hc : D.hub c = a := by rw [← bc,D.hub_next,hb]
  have nd : d ≠ a := fun e => D.no_loop d (da.trans e.symm)
  have ra : C.rank a = 0 := (C.zero_iff _).mpr ha.symm
  have rb : C.rank b = 1 := by
    rw [← ab,C.increment _ (by rw [ha]; exact D.no_loop _),ra]
  have rc : C.rank c = 2 := by
    rw [← bc,C.increment _ (by rw [hb,← ab]; exact D.long _),rb]
  have rd : C.rank d = 3 := by
    rw [← cd,C.increment _ (by rw [hc,cd]; exact nd),rc]
  have size : C.size f = 4 := by
    unfold size
    rw [sa,show D.next.symm a = d from (D.next.eq_symm_apply.mpr da).symm,rd]
  obtain ⟨t,blk,num⟩ := C.chip (f:=f) (k:=1) (by omega)
  have one : C.vertex (0,t) = b := by
    change D.atRank _ _ = b
    rw [show C.area t = 4 from (congrArg C.size blk).trans size,num,blk]
    change D.next (D.seed f) = b
    rw [sa,ab]
  have two : C.vertex (1,t) = c := by
    change D.atRank _ _ = c
    rw [show C.area t = 4 from (congrArg C.size blk).trans size,num,blk]
    change D.next (D.next (D.seed f)) = c
    rw [sa,ab,bc]
  have three : C.vertex (2,t) = d := by
    change D.atRank _ _ = d
    rw [show C.area t = 4 from (congrArg C.size blk).trans size,num,blk]
    change D.next (D.next (D.next (D.seed f))) = d
    rw [sa,ab,bc,cd]
  have left : C.border b = (0,t) := C.edge_inj ((C.border_vertex _).trans one.symm)
    ((C.border_turn _).trans (bc.trans two.symm))
  have right : C.border c = (1,t) := C.edge_inj ((C.border_vertex _).trans two.symm)
    ((C.border_turn _).trans (cd.trans three.symm))
  rw [left,right]

end VertexDecision.Cap.Blocks.Cycles

namespace VertexDecision.Cap.Pins
open Outline Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 550000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    (g : UnitDisk A.WallIndex sel → Fin 3) {G : Links A.Tile (Nonroot r)}

include A in
omit [Fintype K] in
private theorem large : 3 * Fintype.card U ≤ Fintype.card R := by
  choose c h using A.plates.occupied
  let p (u : U) (i : Fin 3) := if i = 0 then c u else
    if i = 1 then A.along (c u) else A.along (A.along (c u))
  have own (u i) : A.owner (p u i) = u := by
    have z : A.owner (c u) = u := h u
    unfold p
    split_ifs <;> simp [A.stays,z]
  have uniq (u) : Function.Injective (p u) := by
    have t : A.along (c u) ≠ c u := A.plates.next_ne _
    have a : A.along (A.along (c u)) ≠ A.along (c u) := A.along.injective.ne t
    have b := A.long (c u)
    intro i j e
    rcases Short.three i with rfl|rfl|rfl <;> rcases Short.three j with rfl|rfl|rfl <;>
      first | rfl | simp [p,t,t.symm,a,a.symm,b,b.symm] at e
  rw [← Fintype.card_fin 3,← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun x : Fin 3 × U => p x.2 x.1)
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  change p u i = p v j at e
  have eq : u = v := by rw [← own u i,e,own]
  subst v
  exact Prod.ext (uniq u e) rfl

private theorem free_spare (y z : R) :
    ∃ x, x ≠ y ∧ x ≠ z ∧ ∀ e, A.pin e ≠ A.along x := by
  by_contra! bad
  let f : ((K ⊕ K) ⊕ Bool) → R := Sum.elim (fun e => A.along.symm (A.pin e))
    (fun b => if b then y else z)
  have onto : Function.Surjective f := by
    intro x
    by_cases a : x = y
    · exact ⟨.inr true,a.symm⟩
    by_cases b : x = z
    · exact ⟨.inr false,b.symm⟩
    obtain ⟨e,h⟩ := bad x a b
    exact ⟨.inl e,A.along.symm_apply_eq.mpr h⟩
  have card := Fintype.card_le_of_surjective _ onto
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_bool] at card
  have low := A.large
  have eq := A.graph.tree_card (A.owner A.root) A.tree
  omega

omit [Fintype K] [Fintype U] in
private theorem single_ring (x : R) (free : ∀ e, A.pin e ≠ A.along x) :
    A.plates.primary A.visible (.inr (A.point (A.along x))) = (x,1) ∧ A.plates.twin x = x := by
  have one (y : R) (eq : A.point (A.along y) = A.point (A.along x)) : y = x := by
    by_contra ne
    obtain ⟨e,⟨_,h⟩|⟨_,h⟩⟩ := A.pair _ _ (A.along.injective.ne ne) eq <;>
      exact free _ h.symm
  refine ⟨?_,one _ ?_⟩
  · let f : U ⊕ A.Bottom := .inr (A.point (A.along x))
    have ok := A.plates.probe_hits A.visible f
    have tag : (A.plates.primary A.visible f).2 = 1 := by
      unfold Plates.primary
      rw [dite_eq_left ok]
      rfl
    have h := A.plates.primary_loc A.visible f
    change A.plates.primary A.visible f = (x,1)
    generalize A.plates.primary A.visible f = z at tag h ⊢
    obtain ⟨y,i⟩ := z
    change i = 1 at tag
    subst i
    change (Sum.inr (A.point (A.along y)) : U ⊕ A.Bottom) = .inr (A.point (A.along x)) at h
    exact Prod.ext (one y (Sum.inr.inj h)) rfl
  exact (congrArg A.point (A.plates.next_twin x)).trans (A.plates.hop_point _)

theorem strip_pair :
    ∃ p q : A.WallIndex, p ≠ special ∧ q ≠ special ∧ p ≠ q ∧
      (A.strip.wall (some p)).2 = (A.strip.wall (some q)).2 := by
  obtain ⟨x,ns,nt,free⟩ := A.free_spare A.plates.start special.val.1
  obtain ⟨sa,tw⟩ := A.single_ring x free
  let p : A.WallIndex := ⟨(x,2),fun h => ns (congrArg Prod.fst h)⟩
  let q : A.WallIndex := ⟨(x,3),fun h => ns (congrArg Prod.fst h)⟩
  refine ⟨p,q,fun h => nt (congrArg (fun z : A.WallIndex => z.val.1) h),
    fun h => nt (congrArg (fun z : A.WallIndex => z.val.1) h),
    fun h => (by decide : (2:Fin 4) ≠ 3) (congrArg (fun z : A.WallIndex => z.val.2) h),?_⟩
  exact (A.plates.blocksCyclic A.visible).quad_strip _ (x,1) (x,2) (x,3) (x,5) sa
    rfl rfl (Prod.ext tw rfl) rfl

theorem strip_high_sharp (hit : A.strip.Hits G sel) :
    ∃ d i, ¬Few (fun f => A.strip.trimUses special sel order chart A.stripBase A.tile_count g f
      (.inl (socket sel d i))) 26 := by
  obtain ⟨p,q,np,nq,ne,eq⟩ := A.strip_pair special
  exact ⟨_,A.strip.pair_blocks_26 special sel order chart A.stripBase A.tile_count g hit
    p q np nq ne eq⟩

local notation "uses" => A.strip.trimUses special sel order chart A.stripBase A.tile_count g
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom sel

theorem strip_degree_sharp (hit : A.strip.Hits G sel)
    (pr : A.strip.Priority special sel order chart g)
    {p : Pt → Flare.V3} {s : TrimF U A.WallIndex sel → Flare.V3 → Prop}
    {adj : Pt → Pt → Prop} (h : PolyhedralSphere s p uses adj) :
    ∃ d i, Flags.mass (adj (.inl (socket sel d i))) = 27 := by
  obtain ⟨d,i,low⟩ := A.strip_high_sharp special sel order chart g hit
  refine ⟨d,i,?_⟩
  rw [neighbors h]
  have upper := A.strip.trim_high special sel order chart A.stripBase A.tile_count g pr i d
  exact le_antisymm (Few.mass.mp upper) (Nat.succ_le_of_lt (lt_of_not_ge (mt Few.mass.mpr low)))

end VertexDecision.Cap.Pins
