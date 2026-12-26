import SingleCut.Forest
import SingleCut.Mass

namespace SingleCut

structure Patch (S V ι : Type) where
  cut : S → V → V → Prop
  left : V
  right : V
  vertices : List V
  weight : V → Nat
  cap : Nat
  width : Nat
  marker : ι × Bool → V

namespace Patch
variable {S V ι : Type} (g : Patch S V ι)

def owns (s : S) (v : V) : Prop := Reach (g.cut s) v g.left
noncomputable def load (s : S) := mass g.vertices g.weight (g.owns s)
def picked (s : S) (i : ι) (b : Bool) : Prop := g.owns s (g.marker (i,b))

def Code (s : S) (x : ι → Bool) : Prop := ∀ i b, g.picked s i b ↔ x i = b

structure Window (step : S → S → Prop) : Prop where
  undirected : ∀ s {u v}, g.cut s u v → g.cut s v u
  separated : ∀ s, ¬ Reach (g.cut s) g.left g.right
  attached : ∀ s v, g.owns s v ∨ Reach (g.cut s) v g.right
  deletion : ∀ {s t}, step s t → Forest.AtMostOneLoss (g.cut s) (g.cut t)
  upper : ∀ s, g.load s ≤ g.cap
  lower : ∀ s, g.cap ≤ g.load s + g.width
  positive : 0 < g.width
  distinct : ∀ {u v}, g.marker u = g.marker v → u = v
  listed : ∀ l, g.marker l ∈ g.vertices
  heavy : ∀ l, g.weight (g.marker l) = g.width

variable {g} {step : S → S → Prop} {s t : S}

theorem Window.loss (h : g.Window step) (e : step s t) {i : ι} {b : Bool}
    (old : g.picked s i b) (gone : ¬g.picked t i b) :
    g.load s = g.cap ∧ ∀ j c, g.picked s j c → ¬g.picked t j c → (i,b) = (j,c) := by
  have incl : ∀ v, g.owns t v → g.owns s v := by
    rcases Forest.comparable (h.undirected s) (h.undirected t)
        (h.separated s) (h.separated t) (h.attached s) (h.deletion e) with u | u
    · exact (gone (u _ old)).elim
    · exact u
  have base := h.lower t
  have limit := h.upper s
  have gain : g.load t + g.weight (g.marker (i,b)) ≤ g.load s :=
    mass.gain incl (h.listed _) gone old
  rw [h.heavy] at gain
  refine ⟨by omega, ?_⟩
  intro j c old' gone'
  apply Classical.byContradiction
  intro ne
  have both : g.load t + g.weight (g.marker (i,b)) + g.weight (g.marker (j,c)) ≤ g.load s :=
    mass.gain_two incl (h.listed _) (h.listed _) (fun eq => ne (h.distinct eq))
      gone gone' old old'
  rw [h.heavy, h.heavy] at both
  have pos := h.positive
  omega

theorem Window.freeze (h : g.Window step) {v : V} (mem : v ∈ g.vertices)
    (big : g.width < g.weight v) (p : Reach step s t) : g.owns s v ↔ g.owns t v := by
  have stay : ∀ {a b}, (∀ u, g.owns a u → g.owns b u) → (g.owns a v ↔ g.owns b v) := by
    intro a b incl
    refine ⟨incl v, fun now => ?_⟩
    apply Classical.byContradiction
    intro old
    have cost : g.load a + g.weight v ≤ g.load b := mass.gain incl mem old now
    have hi := h.upper b
    have lo := h.lower a
    omega
  induction p with
  | refl => exact Iff.rfl
  | @step a b _ e _ ih =>
    apply Iff.trans _ ih
    rcases Forest.comparable (h.undirected a) (h.undirected b)
        (h.separated a) (h.separated b) (h.attached a) (h.deletion e) with u | u
    · exact stay u
    · exact (stay u).symm

def Decodes (g : Patch S V ι) (step : S → S → Prop) (origin : S)
    (legal : (ι → Bool) → Prop) : Prop :=
  ∀ s, Reach step origin s → g.load s = g.cap → ∃ x, legal x ∧ g.Code s x

def Retains (g : Patch S V ι) (s : S) (x : ι → Bool) : Prop :=
  ∀ i j, i ≠ j → g.picked s i (x i) ∨ g.picked s j (x j)

variable {legal : (ι → Bool) → Prop} {x y : ι → Bool}

theorem Code.retains (h : g.Code s x) : g.Retains s x :=
  fun i _ _ => .inl ((h i _).mpr rfl)

theorem Retains.read (h : g.Retains s x) (c : g.Code s y) (hx : legal x) (hy : legal y) :
    Reach (Flip legal) x y := by
  by_cases d : ∃ i, x i ≠ y i
  · obtain ⟨i, hi⟩ := d
    refine .single ⟨hx, hy, i, hi, ?_⟩
    intro j hj
    rcases h i j (Ne.symm hj) with p | p
    · exact (hi ((c i _).mp p).symm).elim
    · exact ((c j _).mp p).symm
  · have eq : x = y := funext fun i => Classical.byContradiction fun hi => d ⟨i, hi⟩
    rw [eq]
    exact .refl _

theorem Window.advance (h : g.Window step) {origin : S} (dec : g.Decodes step origin legal)
    (prepath : Reach step origin s) (e : step s t)
    (hx : legal x) (held : g.Retains s x) :
    ∃ y, legal y ∧ Reach (Flip legal) x y ∧ g.Retains t y := by
  by_cases top : g.load s = g.cap
  · obtain ⟨y, hy, cy⟩ := dec s prepath top
    refine ⟨y, hy, held.read cy hx hy, ?_⟩
    intro i j ne
    by_cases p : g.picked t i (y i)
    · exact .inl p
    right
    apply Classical.byContradiction
    intro q
    have eq := (h.loss e ((cy i _).mpr rfl) p).2 j _ ((cy j _).mpr rfl) q
    exact ne (congrArg Prod.fst eq)
  · refine ⟨x, hx, .refl _, ?_⟩
    have keep : ∀ i, g.picked s i (x i) → g.picked t i (x i) := by
      intro i old
      exact Classical.byContradiction fun gone => top (h.loss e old gone).1
    exact fun i j ne => (held i j ne).imp (keep i) (keep j)

theorem project (h : g.Window step) {origin : S} (dec : g.Decodes step origin legal)
    (prepath : Reach step origin s) (hx : legal x) (hy : legal y)
    (start : g.Code s x) (finish : g.Code t y) (p : Reach step s t) :
    Reach (Flip legal) x y := by
  have init := start.retains
  clear start
  induction p generalizing x with
  | refl => exact init.read finish hx hy
  | step e _ ih =>
    obtain ⟨u, hu, pre, stay⟩ := h.advance dec prepath e hx init
    exact pre.trans (ih (prepath.trans (.single e)) hu finish stay)

end Patch
end SingleCut
