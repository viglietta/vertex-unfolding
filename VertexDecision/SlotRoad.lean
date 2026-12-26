import VertexDecision.NotchStar

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Slice WallLine
open scoped Classical

abbrev Stop := Bool ⊕ Bool × Bool

def rankStop : Stop → Fin 6
  | .inl false => 0
  | .inl true => 5
  | .inr (false,false) => 1
  | .inr (false,true) => 2
  | .inr (true,false) => 3
  | .inr (true,true) => 4

theorem stop_inj : Function.Injective rankStop := by
  intro i j
  exact (by decide : ∀ i j, rankStop i = rankStop j → i = j) i j

variable {V T P : Type} (L : Outline V T P) (special : P) (w : Option P)

def enabled : Stop → Prop
  | .inl _ => True
  | .inr (b,_) => host special b (w.getD special) = w

def stop : Stop → Corner V T P
  | .inl false => .inl (L.startAt w)
  | .inl true => .inl (L.endAt w)
  | .inr (b,i) => .inr (slot b (w.getD special) (if i then 2 else 0))

def wallPeak : Corner V T P := .inr (hub (L.wall w))

def parent (i j : Stop) : Set (Corner V T P) :=
  {L.stop special w i,L.stop special w j,L.wallPeak w}

structure Road (i j : Stop) : Prop where
  fromOn : enabled special w i
  toOn : enabled special w j
  strict : rankStop i < rankStop j
  tight : ∀ k, enabled special w k → rankStop i < rankStop k → rankStop j ≤ rankStop k

variable {L special w} {i j k t : Stop}

theorem Road.comparable (a : Road special w i j) (b : Road special w k t) :
    rankStop j ≤ rankStop k ∨ rankStop t ≤ rankStop i ∨ i = k ∧ j = t := by
  rcases lt_trichotomy (rankStop i) (rankStop k) with p|p|p
  · exact .inl (a.tight k b.fromOn p)
  · have e := stop_inj p
    subst k
    exact .inr (.inr ⟨rfl,stop_inj (le_antisymm (a.tight t b.toOn b.strict)
      (b.tight j a.toOn a.strict))⟩)
  exact .inr (.inl (b.tight i a.fromOn p))

theorem host_val (special : P) (b : Bool) (p : P) :
    (host special b p).getD special = p := by
  unfold host
  split <;> simp_all

theorem Road.slot (special : P) (b : Bool) (p : P) :
    Road special (host special b p) (.inr (b,false)) (.inr (b,true)) := by
  refine ⟨by simp [enabled,host_val],by simp [enabled,host_val],?_,?_⟩
  · cases b <;> decide
  · exact fun k _ => (by decide : ∀ b k, rankStop (.inr (b,false)) < rankStop k →
      rankStop (.inr (b,true)) ≤ rankStop k) b k

theorem Road.middle (special p : P) (e : p ≠ special) :
    Road special (some p) (.inr (false,true)) (.inr (true,false)) := by
  exact ⟨by simp [enabled,host],by simp [enabled,host,e],by decide,
    fun k _ => (by decide : ∀ k, rankStop (.inr (false,true)) < rankStop k →
      rankStop (.inr (true,false)) ≤ rankStop k) k⟩

theorem Road.entry (special : P) (b : Bool) (p : P) (e : ¬ (b = true ∧ p ≠ special)) :
    Road special (host special b p) (.inl false) (.inr (b,false)) := by
  refine ⟨trivial,by simp [enabled,host_val],?_,?_⟩
  · cases b <;> decide
  intro k t
  cases b
  · exact (by decide : ∀ j, rankStop (.inl false) < rankStop j →
      rankStop (.inr (false,false)) ≤ rankStop j) k
  have eq : p = special := by by_contra n; exact e ⟨rfl,n⟩
  subst p
  rcases k with a|⟨b,i⟩
  · cases a <;> decide
  · cases b
    · simp [enabled,host] at t
    · cases i <;> decide

theorem Road.exit (special : P) (w : Option P) :
    Road special w (.inr ((last special w).1,true)) (.inl true) := by
  have g : w.getD special = (last special w).2 := by cases w <;> rfl
  refine ⟨by simp only [enabled,g,host_last],trivial,?_,?_⟩
  · generalize (last special w).1 = b
    cases b <;> decide
  intro k p
  by_cases e : (last special w).1 = true
  · rw [e]
    exact (by decide : ∀ j, rankStop (.inr (true,true)) < rankStop j →
      rankStop (.inl true) ≤ rankStop j) k
  cases w with
  | none => simp [last] at e
  | some y =>
    have same : y = special := by simpa [last] using e
    subst y
    rw [show (last special (some special)).1 = false by simp [last]]
    rcases k with a|⟨b,i⟩
    · cases a <;> decide
    · cases b
      · cases i <;> decide
      · simp [enabled,host] at p

variable {low : V → V2} {u : Side T → V2} {C : Option P → Frame} {α : Option P → ℝ}
variable {a : Option P → V2} {z : Option P → ℝ} {r h : ℝ} {N : Bool × P → V2}

structure Streets (L : Outline V T P) (special : P) (low : V → V2)
    (u : Side T → V2) (mouth : Bool → P → Bool → V2) (N : Bool × P → V2) : Prop where
  ranked : ∀ w i j, enabled special w i → enabled special w j → rankStop i < rankStop j →
    let Y := placeAt low u mouth N
    0 < Cell.turn (Y (L.wallPeak w)) (Y (L.stop special w i)) (Y (L.stop special w j))
  notch : ∀ b p, Cell.Fan (N (b,p)) (mouth b p false) (mouth b p true) (L.wallHub special u b p)

theorem Rising.streets (g : L.Rising low C α a z) (special : P)
    (s : ∀ w, Small (α w) h r) (t : L.Hubs low u)
    (f : ∀ b p, Cell.Fan (N (b,p)) (mouthAt special C α h r b p false)
      (mouthAt special C α h r b p true) (L.wallHub special u b p)) :
    L.Streets special low u (mouthAt special C α h r) N := by
  refine ⟨?_,f⟩
  intro w i j ei ej lt
  dsimp only
  have v := g.positive w
  have p := g.hub t w
  have m := s w
  have key (b k : Bool) (ok : enabled special w (.inr (b,k))) :
      placeAt low u (mouthAt special C α h r) N (L.stop special w (.inr (b,k))) =
        (C w).plan (slotPoint b k (α w) h r) := by
    change host special b _ = w at ok
    simp only [placeAt,stop,Sum.elim_inr,highAt_slot]
    cases k <;> simp [slotPlan,mouthAt,ok]
  have zero : placeAt low u (mouthAt special C α h r) N (L.stop special w (.inl false)) =
      (C w).p := (g.start w).symm
  have one : placeAt low u (mouthAt special C α h r) N (L.stop special w (.inl true)) =
      (C w).q := (g.finish w).symm
  change 0 < Cell.turn (u (L.wall w)) _ _
  have fst : i ≠ .inl true := fun e => by
    subst i
    exact (by decide : ∀ j, ¬rankStop (.inl true) < rankStop j) _ lt
  have snd : j ≠ .inl false := fun e => by
    subst j
    exact (by decide : ∀ i, ¬rankStop i < rankStop (.inl false)) _ lt
  rcases i with (i|⟨b,k⟩) <;> rcases j with (j|⟨d,l⟩)
  · cases i <;> cases j <;> try contradiction
    rw [zero,one]; exact p.1
  · cases i <;> try contradiction
    rw [zero,key _ _ ej,Cell.rotate]
    exact v.enter p m d _
  · cases j <;> try contradiction
    rw [one,key _ _ ei,Cell.rotate]
    exact v.leave p m b _
  · rw [key _ _ ei,key _ _ ej,Cell.rotate]
    apply v.middle p m
    cases b <;> cases k <;> cases d <;> cases l <;> try contradiction
    all_goals first | exact m.ordered _ | exact m.middle |
      exact (m.ordered false).trans m.middle | exact m.middle.trans (m.ordered true) |
      exact ((m.ordered false).trans m.middle).trans (m.ordered true)

end VertexDecision.Cap.Outline
