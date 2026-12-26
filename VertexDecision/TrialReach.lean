import VertexDecision.DiskHeight

namespace VertexDecision.DiskSection.Alg

open Cap Cap.Links Relation Branches
variable {D E : Type} [DecidableEq D] [DecidableEq E]

structure Network (D E : Type) where
  nodes : List D
  edges : List E
  G : Links D E
  s : E

namespace Network
variable (N : Network D E) {u : End E} {d : D}

def atEnd (u : End E) := if u.2 then N.G.right u.1 else N.G.left u.1

def ends := N.edges.flatMap (fun e => [(e,false),(e,true)])

def enlarge (e : E) (r : List D) : List D :=
  N.nodes.filter (fun d => decide (d ∈ r) ||
    N.ends.any (fun v => decide (v.1 ≠ e ∧ N.atEnd v ∈ r ∧
      (if v.2 then N.G.left v.1 else N.G.right v.1) = d)))

def flood (u : End E) : ℕ → List D
  | 0 => [N.atEnd u]
  | k+1 => N.enlarge u.1 (flood u k)

def zone (u : End E) := N.flood u N.nodes.length

def inner (u : End E) :=
  let r := N.zone u
  decide ((N.G.left N.s ∈ r → (N.s,false) = u) ∧
    (N.G.right N.s ∈ r → (N.s,true) = u))

def depth (d : D) :=
  match N.ends.find? (fun u => decide (N.atEnd u = d) && N.inner u) with
  | none => 1
  | some v => (N.zone v).length

structure Complete : Prop where
  all : ∀ d, d ∈ N.nodes
  links : ∀ e, e ∈ N.edges
  once : N.nodes.Nodup

variable {N} (h : N.Complete)

omit [DecidableEq D] [DecidableEq E] in
include h in
theorem Complete.mem (v : End E) : v ∈ N.ends := by
  cases v with
  | mk e b =>
    cases b <;> exact List.mem_flatMap.mpr ⟨e,h.links e,by simp⟩

include h in
theorem Complete.enlarge (r : List D) (e : E) (d : D) :
    d ∈ N.enlarge e r ↔ d ∈ r ∨ ∃ v : End E,
      v.1 ≠ e ∧ N.G.port v ∈ r ∧ N.G.port (opp v) = d := by
  have ext (v : End E) :
      (if v.2 then N.G.left v.1 else N.G.right v.1) = N.G.port (opp v) := by
    rcases v with ⟨e,_|_⟩ <;> rfl
  simp only [Network.enlarge,List.mem_filter,h.all,true_and,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,ext,h.mem]
  rfl

include h in
theorem Complete.inside (u : End E) (k : ℕ) {d : D} (p : d ∈ N.flood u k) :
    d ∈ N.G.region u := by
  induction k generalizing d with
  | zero =>
    obtain rfl := List.mem_singleton.mp p
    exact N.G.here _
  | succ k ih =>
    rw [flood,h.enlarge] at p
    rcases p with old|⟨v,ne,m,rfl⟩
    · exact ih old
    · exact (N.G.same u v ne).mp (ih m)

include h in
theorem Complete.monotone (u : End E) (k : ℕ) :
    N.flood u k ⊆ N.flood u (k+1) :=
  fun _ h' => (h.enlarge _ _ _).mpr (.inl h')

include h in
theorem Complete.start (u : End E) (k : ℕ) : N.G.port u ∈ N.flood u k := by
  induction k with
  | zero => exact List.mem_singleton_self _
  | succ k ih => exact h.monotone _ _ ih

include h in
theorem Complete.total (u : End E) (k : ℕ) (closed : N.flood u (k+1) ⊆ N.flood u k)
    {d : D} (p : d ∈ N.G.region u) : d ∈ N.flood u k := by
  change ReflTransGen (N.G.erase u.1).Adj (N.G.port u) d at p
  induction p with
  | refl => exact h.start _ _
  | @tail a b path step ih =>
    obtain ⟨⟨j,ne⟩,pair⟩ := step
    apply closed
    rw [flood,h.enlarge]
    change (N.G.left j = a ∧ N.G.right j = b) ∨ (N.G.left j = b ∧ N.G.right j = a) at pair
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨(j,false),ne,ih,rfl⟩
    · exact .inr ⟨(j,true),ne,ih,rfl⟩

include h in
theorem Complete.growth (u : End E) (k : ℕ) :
    k < (N.flood u k).toFinset.card ∨ ∀ d ∈ N.G.region u, d ∈ N.flood u k := by
  induction k with
  | zero => simp [flood]
  | succ k ih =>
    rcases ih with a|done
    · by_cases b : N.flood u (k+1) ⊆ N.flood u k
      · exact .inr fun _ p => h.monotone _ _ (h.total _ _ b p)
      have lt : (N.flood u k).toFinset ⊂ (N.flood u (k+1)).toFinset := by
        exact ⟨fun d p => List.mem_toFinset.mpr (h.monotone _ _ (List.mem_toFinset.mp p)),
          fun s => b fun d p => List.mem_toFinset.mp (s (List.mem_toFinset.mpr p))⟩
      exact .inl (Nat.lt_of_le_of_lt a (Finset.card_lt_card lt))
    · exact .inr fun d p => h.monotone _ _ (done d p)

include h in
theorem Complete.zone (u : End E) (d : D) : d ∈ N.zone u ↔ d ∈ N.G.region u := by
  refine ⟨h.inside _ _,?_⟩
  rcases h.growth u N.nodes.length with a|done
  · have s : N.zone u ⊆ N.nodes := fun x _ => h.all x
    have b : (N.zone u).toFinset.card ≤ N.nodes.toFinset.card := Finset.card_le_card
      (fun d p => List.mem_toFinset.mpr (s (List.mem_toFinset.mp p)))
    exact (not_le.mpr a (b.trans (List.toFinset_card_le _))).elim
  · exact done d

include h in
theorem Complete.count (u : End E) : (N.zone u).length = (N.G.region u).ncard := by
  have eq : (↑(N.zone u).toFinset : Set D) = N.G.region u := by
    ext d
    simp [h.zone]
  have nodup (k) : (N.flood u k).Nodup := by
    cases k with
    | zero => simp [flood]
    | succ k => exact h.once.filter _
  rw [← eq,Set.ncard_coe_finset]
  exact (List.toFinset_card_of_nodup (nodup _)).symm

include h in
theorem Complete.inner (m : Dock D E) (g : N.G = m.G) (s : N.s = m.s)
    (u : End E) : N.inner u = true ↔ m.away u := by
  simp only [Network.inner,decide_eq_true_eq,h.zone,g,s]
  constructor
  · rintro ⟨a,b⟩ ⟨e,r⟩ rfl
    cases r
    · exact a
    · exact b
  · exact fun a => ⟨a (m.s,false) rfl,a (m.s,true) rfl⟩

include h in
theorem Complete.agrees (m : Dock D E) (g : N.G = m.G) (s : N.s = m.s) (d : D) :
    N.depth d = m.depth d := by
  unfold depth
  have ok (u) : (decide (N.atEnd u = d) && N.inner u) = true ↔
      m.G.port u = d ∧ m.away u := by
    rw [Bool.and_eq_true,decide_eq_true_eq,h.inner m g s]
    change (N.G.port _ = _ ∧ _) ↔ _
    rw [g]
  split
  · rename_i l
    have no : ¬∃ u, m.away u ∧ m.G.port u = d := by
      rintro ⟨u,a,b⟩
      exact List.find?_eq_none.mp l _ (h.mem u) ((ok u).mpr ⟨b,a⟩)
    simp [Dock.depth,no]
  · rename_i v l
    have p := (ok v).mp (List.find?_some (p := fun u =>
      decide (N.atEnd u = d) && N.inner u) l)
    rw [h.count,g,← p.1,m.depth_eq p.2]

end Network
end VertexDecision.DiskSection.Alg
