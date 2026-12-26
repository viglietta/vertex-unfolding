import VertexDecision.Shell

noncomputable section
namespace VertexDecision.LinkGuard
open Flare Cap Shell
open scoped Classical

variable {F : Type} {shape : F → V3 → Prop}

def PairAt (d : Development shape) (p : V3) (a b : F) : Prop :=
  a ≠ b ∧ shape a p ∧ shape b p ∧ d.place a p = d.place b p

def FourAt (d : Development shape) (p : V3) (f : Fin 4 ↪ F) : Prop :=
  PairAt d p (f 0) (f 2) ∧ PairAt d p (f 1) (f 3)

def NoFour (d : Development shape) (p : V3) : Prop :=
  ∀ f, ¬ FourAt d p f

theorem NoFour.noninterleaving {d : Development shape} {p : V3} (h : NoFour d p)
    (join : F → F → Prop) (ok : ∀ a b, a ≠ b → join a b →
      shape a p ∧ shape b p ∧ d.place a p = d.place b p)
    (f : Fin 4 ↪ F) (a : join (f 0) (f 2)) (b : join (f 1) (f 3)) : False := by
  have i := f.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have j := f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  exact h f ⟨⟨i,ok _ _ i a⟩,⟨j,ok _ _ j b⟩⟩

variable {C D S : Type} {face : Face C D S → V3 → Prop}
variable [Fintype C] [Fintype D]
variable {P : Parts face} (M : Shield P) (s₀ : S)
variable (d : Development face) (conn : d.connected)

include M s₀ conn in
theorem ordinary_isolated {a b : C} (h : d.layout.step a b) (m : a ∈ P.ordinary) : a = b := by
  obtain ⟨lr,fresh,inj,_⟩ := P.saturation d conn M.bounds s₀
  have same := d.layout.rep_eq h
  by_cases n : b ∈ P.ordinary
  · exact inj m n same
  have bad (e : d.layout.rep b = d.layout.rep P.left) : False :=
    fresh (Finset.mem_image.mpr ⟨a,m,same.trans e⟩)
  by_cases l : b = P.left
  · exact (bad (congrArg d.layout.rep l)).elim
  by_cases r : b = P.right
  · exact (bad ((congrArg d.layout.rep r).trans lr.symm)).elim
  exact (bad (P.locate d conn M.bounds s₀ (P.single_of_width d M.bounds M.widths)
    b ⟨n,l,r⟩)).elim

variable {U E K : Type} [Fintype U] [Fintype E]
variable {A : All U E D S → V3 → Prop} {G : Links D E} {s : E} {root : U}
variable {J : Links U K} {v : K → V3} {p : V3}
variable (r : Rims A G s root) (z : Shield (parts r)) (contacts : Contacts A J v)
variable (jointId : Function.Injective v) (dev : Development A) (h : dev.connected)

def Active (s : E) (x : Core U E) : Prop :=
  x = firstWall ∨ x = filler s ∨ ∃ u, x = .inl u

include z s₀ h in
theorem active {a b : Core U E} (e : PairAt dev p (.inl a) (.inl b)) :
    Active s a ∧ Active s b := by
  have link : dev.layout.step a b := ⟨p,e.2⟩
  have one (x : Core U E) (u : x ∉ ordinary U s) : Active s x := by
    by_cases i : x = firstWall
    · exact .inl i
    by_cases j : x = filler s
    · exact .inr (.inl j)
    exact .inr (.inr (locate u i j))
  refine ⟨one a fun m => e.1 (congrArg Sum.inl ?_),one b fun m => e.1 (congrArg Sum.inl ?_)⟩
  · exact ordinary_isolated z s₀ dev h link m
  · exact (ordinary_isolated z s₀ dev h (dev.layout.reverse link) m).symm

omit [Fintype D] [Fintype U] [Fintype E] in
include contacts jointId in
theorem two_plates {a b c : U} (ab : a ≠ b) (ac : a ≠ c)
    (u : A (plate a) p) (w : A (plate b) p) (t : A (plate c) p) : b = c := by
  obtain ⟨i,x,i₁⟩ := contacts.only a b ab p u w
  obtain ⟨j,y,j₁⟩ := contacts.only a c ac p u t
  obtain rfl := jointId (x.trans y.symm)
  grind

include z s₀ h contacts jointId in
theorem core_pairs {a b c e : Core U E}
    (first : PairAt dev p (.inl a) (.inl b))
    (second : PairAt dev p (.inl c) (.inl e)) :
    a = c ∨ a = e ∨ b = c ∨ b = e := by
  obtain ⟨a₁,b₁⟩ := active s₀ r z dev h first
  obtain ⟨c₁,e₁⟩ := active s₀ r z dev h second
  have ab : a ≠ b := fun f => first.1 (congrArg Sum.inl f)
  have ce : c ≠ e := fun f => second.1 (congrArg Sum.inl f)
  by_cases special : ∃ f, (f = firstWall ∨ f = filler s) ∧ A (.inl f) p
  · obtain ⟨f,k,g⟩ := special
    have span (x : Core U E) (u : Active s x) (w : A (.inl x) p) :
        x = firstWall ∨ x = filler s ∨ x = .inl root := by
      rcases u with i|i|⟨y,rfl⟩
      · exact .inl i
      · exact .inr (.inl i)
      · exact .inr (.inr (congrArg Sum.inl (r.anchor f k y p g w)))
    have x := span a a₁ first.2.1
    have y := span b b₁ first.2.2.1
    have u := span c c₁ second.2.1
    have w := span e e₁ second.2.2.1
    grind
  · have plateAt (x : Core U E) (u : Active s x) (w : A (.inl x) p) :
        ∃ y, x = .inl y := by
      rcases u with i|i|i
      · exact (special ⟨_,.inl i,w⟩).elim
      · exact (special ⟨_,.inr i,w⟩).elim
      · exact i
    obtain ⟨x,rfl⟩ := plateAt a a₁ first.2.1
    obtain ⟨y,rfl⟩ := plateAt b b₁ first.2.2.1
    obtain ⟨u,rfl⟩ := plateAt c c₁ second.2.1
    by_cases eq : x = u
    · exact .inl (congrArg Sum.inl eq)
    have xy : x ≠ y := fun f => ab (congrArg Sum.inl f)
    have yu := two_plates contacts jointId xy eq first.2.1 first.2.2.1 second.2.1
    exact .inr (.inr (.inl (congrArg Sum.inl yu)))

include z s₀ h contacts jointId in
theorem core_clear (only : ∀ i x, ¬A (.inr (i,x)) p) : NoFour dev p := by
  intro f q
  have lift (i : Fin 4) (u : A (f i) p) : ∃ x, f i = .inl x := by
    generalize f i = a at u ⊢
    rcases a with a|⟨b,c⟩
    · exact ⟨_,rfl⟩
    · exact (only _ _ u).elim
  obtain ⟨a,ea⟩ := lift 0 q.1.2.1
  obtain ⟨b,eb⟩ := lift 2 q.1.2.2.1
  obtain ⟨c,ec⟩ := lift 1 q.2.2.1
  obtain ⟨e,ee⟩ := lift 3 q.2.2.2.1
  have aux {i j : Fin 4} {u v : Core U E}
      (l : f i = .inl u) (k : f j = .inl v) (eq : u = v) (m : i ≠ j) : False :=
    m (f.injective (l.trans ((congrArg Sum.inl eq).trans k.symm)))
  rw [FourAt,ea,eb,ec,ee] at q
  rcases core_pairs s₀ r z contacts jointId dev h q.1 q.2 with e|e|e|e
  · exact aux ea ec e (by decide)
  · exact aux ea ee e (by decide)
  · exact aux eb ec e (by decide)
  · exact aux eb ee e (by decide)

include z s₀ h in
theorem avoid_disks {a b : Core U E} (e : PairAt dev p (.inl a) (.inl b)) :
    ∀ i x, ¬A (.inr (i,x)) p := by
  intro i x u
  have both {y : Core U E} (w : Active s y) (m : A (.inl y) p) :
      (y = firstWall ∧ i = G.left s) ∨ (y = filler s ∧ i = G.right s) := by
    rcases w with rfl|rfl|⟨j,rfl⟩
    · exact .inl ⟨rfl,r.left i ⟨_,_,m,u⟩⟩
    · exact .inr ⟨rfl,r.right i ⟨_,_,m,u⟩⟩
    · exact (r.clear j i ⟨_,_,m,u⟩).elim
  have ne : G.left s ≠ G.right s := by
    intro eq
    apply r.tree.2 s
    rw [eq]
  have ab : a ≠ b := fun f => e.1 (congrArg Sum.inl f)
  obtain ⟨a₁,b₁⟩ := active s₀ r z dev h e
  have x₁ := both a₁ e.2.1
  have x₂ := both b₁ e.2.2.1
  grind

def Meets (A : All U E D S → V3 → Prop) (p : V3) (i : D) (a b : All U E D S) : Prop :=
  ∃ x, A (.inr (i,x)) p ∧ (a = .inr (i,x) ∨ b = .inr (i,x))

include z s₀ h contacts jointId in
theorem disk_pairs {f : Fin 4 ↪ All U E D S} (q : FourAt dev p f) :
    ∃ i, Meets A p i (f 0) (f 2) ∧ Meets A p i (f 1) (f 3) := by
  have anyPair {a b} (e : PairAt dev p a b) : ∃ i, Meets A p i a b := by
    rcases a with a|⟨i,x⟩
    · rcases b with b|⟨j,y⟩
      · exact (core_clear s₀ r z contacts jointId dev h (avoid_disks s₀ r z dev h e) f q).elim
      · exact ⟨j,y,e.2.2.1,.inr rfl⟩
    · exact ⟨i,x,e.2.1,.inl rfl⟩
  obtain ⟨i,x,u,g⟩ := anyPair q.1
  obtain ⟨j,y,v,k⟩ := anyPair q.2
  obtain rfl := z.distinct i j _ _ _ u v
  exact ⟨i,⟨x,u,g⟩,⟨y,v,k⟩⟩

end VertexDecision.LinkGuard
