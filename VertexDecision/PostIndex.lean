import VertexDecision.Couple

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

variable {k : RodKind} {l : Bool}

theorem head_zone (a : Pole) (h : oriented a k l) (i : Head k l) :
    let p := (Head.location a i).pt
    |p.1| ≤ 29 ∧ |p.2| ≤ 29 ∧
    (k = .compare → |p.1| < 2 ∧ |p.2| < 2) ∧
    (k ≠ .compare → |p.2| < k.start ∧ (a=.top ∨ a=.bottom)) := by
  revert i
  cases k
  · cases a <;> cases l <;> decide
  · unfold oriented at h; rw [h]; cases l <;> decide
  · unfold oriented at h; rw [h]; cases l <;> decide

theorem head_unique (a : Pole) (h : oriented a k l) (i j : Head k l)
    (fi : (Head.row i).into.isSide = true) (fj : (Head.row j).into.isSide = true)
    (eq : (Head.location a i).pt = (Head.location a j).pt) : i = j := by
  revert i j
  cases k
  · cases a <;> cases l <;> decide
  · unfold oriented at h; rw [h]; cases l <;> decide
  · unfold oriented at h; rw [h]; cases l <;> decide

theorem head_back (a : Pole) (h : oriented a k l) (i : Head k l) (j : Head k (!l)) :
    (Head.location a i).pt ≠ (Head.location (flip a) j).pt := by
  revert i j
  cases k
  · cases a <;> cases l <;> decide
  · unfold oriented at h; rw [h]; cases l <;> decide
  · unfold oriented at h; rw [h]; cases l <;> decide

theorem twig_zone (p : Tap Q) (i : Branch p.kind p.left) :
    near 46 (setting p i).pt p.port.base := by
  rcases i with j|j
  · have a := p.kind.bounds.1.trans (Wire.bounds j).1
    have b := (Wire.bounds j).2
    exact p.port.short (by rw [abs_of_pos (by omega)]; omega)
  · obtain ⟨x,y,_⟩ := head_zone _ p.oriented j
    simp only [setting,Post.offset,near,Prod.fst_add,Prod.snd_add,add_sub_cancel_right]
    omega

theorem head_wire (p : Tap Q) (i : Head p.kind p.left) (l : ℤ)
    (low : p.kind.start ≤ |l|) : (setting p (.inr i)).pt ≠ p.port.point l := by
  intro e
  rw [pole_eq] at e
  have eq : (Head.location (poleAt p.port) i).pt = (poleAt p.port).ray l :=
    add_right_cancel e
  have x := head_zone _ p.oriented i
  simp only [eq] at x
  by_cases c : p.kind = .compare
  · have k := x.2.2.1 c
    rw [c] at low
    cases y : poleAt p.port <;> simp [RodKind.start,Pole.ray,y] at k low <;> omega
  · obtain ⟨v,t|t⟩ := x.2.2.2 c <;> rw [t] at v <;> simp [Pole.ray] at v <;> omega

theorem same_tap (p : Tap Q) (i j : Branch p.kind p.left) (x : fixed i) (y : fixed j)
    (e : (setting p i).pt = (setting p j).pt) : i=j := by
  rcases i with i|i <;> rcases j with j|j
  · have a := p.port.distance (Wire.pos i) (Wire.pos j)
    change p.port.point _ = p.port.point _ at e
    rw [e] at a
    simp [Wire.pos,abs_eq_max_neg] at a
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exact (head_wire p j (Wire.pos i) ((Wire.bounds i).1.trans (le_abs_self _)) e.symm).elim
  · exact (head_wire p i (Wire.pos j) ((Wire.bounds j).1.trans (le_abs_self _)) e).elim
  · exact congrArg Sum.inr (head_unique _ p.oriented i j x y (add_right_cancel e))

theorem across_tap (p : Tap Q) (i : Branch p.kind p.left)
    (j : Branch p.peer.kind p.peer.left) :
    (setting p i).pt ≠ (setting p.peer j).pt := by
  rcases i with i|i <;> rcases j with j|j
  · intro e
    have lo := p.kind.bounds.1.trans (Wire.bounds i).1
    have hi := p.peer.kind.bounds.1.trans (Wire.bounds j).1
    change p.port.point _ = p.port.peer.point _ at e
    rw [Port.peer_point] at e
    have a := p.port.distance (Wire.pos i) (-(Wire.pos j))
    rw [e] at a
    simp [abs_eq_max_neg] at a
    omega
  · intro e
    have q := head_wire p.peer j (-(Wire.pos i)) (by rw [abs_neg]; exact (Wire.bounds i).1.trans (le_abs_self _))
    change (setting _ _).pt ≠ p.port.peer.point _ at q
    rw [Port.peer_point,neg_neg] at q
    exact q e.symm
  · intro e
    change _ = p.port.peer.point _ at e
    rw [Port.peer_point] at e
    exact head_wire p i _ (by rw [abs_neg]; exact (Wire.bounds j).1.trans (le_abs_self _)) e
  · intro e
    have h : (Head.location (poleAt p.port) i).pt = (Head.location (poleAt p.port.peer) j).pt :=
      add_right_cancel e
    rw [pole_peer] at h
    exact head_back _ p.oriented i j h

theorem grid_diff (Q : Fin m → Equation (Fin n)) (g : GridPieces (n+3*m)) (t : Twigs Q) :
    pointOf Q (.inl g) ≠ pointOf Q (.inr t) := by
  intro eq
  have k := twig_zone t.1 t.2
  change padAt g = (setting t.1 t.2).pt at eq
  rw [←eq] at k
  exact free g.2.property t.1.port.slot t.1.port.num k

theorem point_unique (x : solid Q u) (y : solid Q v) (e : pointOf Q u = pointOf Q v) : u=v := by
  rcases u with g|⟨p,i⟩ <;> rcases v with a|⟨q,j⟩
  · have h : node g.1 = node a.1 := by
      by_contra d
      exact carrier_apart d g.2.property a.2.property (by
        change near _ (pointOf Q (.inl g)) (pointOf Q (.inl a)); rw [e]; norm_num [near])
    obtain ⟨g,b⟩ := g
    obtain ⟨a,t⟩ := a
    obtain rfl : g = a := node_unique h
    obtain rfl : b=t := Subtype.ext e
    rfl
  · exact (grid_diff Q _ _ e).elim
  · exact (grid_diff Q _ _ e.symm).elim
  · have r := twig_zone p i
    change (setting p i).pt = (setting q j).pt at e
    rw [e] at r
    obtain ⟨a,b⟩ := Port.bands ((r.flip.plus (twig_zone q j)).mono (by decide))
    rcases Port.same a b with u|u
    · obtain rfl : q=p := Tap.unique u
      rw [same_tap _ i j x y e]
    · obtain rfl : q=p.peer := Tap.unique u
      exact (across_tap p i j e).elim

theorem located (u : Main Q) : Located (home Q u) (pointOf Q u) := by
  rcases u with g|⟨p,i⟩
  · exact on_pad g.2.property
  · have a := twig_zone p i
    have b := p.port.short (by decide : |(46:ℤ)| < 47)
    have c := Trace.location (Port.end_mem p.use)
    change Located p.port.owns (setting p i).pt
    simp only [Located,near,abs_lt,abs_le] at a b c ⊢
    omega

end VertexDecision.Trace.Build
