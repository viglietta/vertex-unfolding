import VertexDecision.UniversalRampSlope

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links WallLine
open scoped Classical
section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Strip} {C : WallLine.Frame} {d α h r ε B t : ℝ} {a y x : V2}

private theorem top_far (g : F.Stable α h r ε) (w : F.width ≤ B/2) (k : h ≤ 1/2)
    (e : ε ≤ 1/16) (l : Rail a α) (b : 1 ≤ B) (z : 4*(B+1) ≤ a.2)
    (p : Lip α h r x) (i : Bool) (o : V2) :
    let v := diagonal i o (F.map x-F.map a)
    v.2 < o.2 ∧ B ≤ polarity i*(v.1-o.1) := by
  obtain ⟨u,v,j,i'⟩ := p.box g.small k
  obtain ⟨t,y,r⟩ := l
  have m := mul_le_mul_of_nonneg_left u F.pos.le
  have n := mul_le_mul_of_nonneg_left v F.pos.le
  have f := mul_le_mul_of_nonneg_left y F.pos.le
  have q := mul_le_mul_of_nonneg_left r F.pos.le
  have a' := mul_lt_mul_of_pos_right g.slope t
  have s := mul_le_mul_of_nonneg_right e t.le
  have h' : |F.shift*(x.2-a.2)| ≤ 1/16*(1+a.2) := by
    rw [abs_mul]
    exact mul_le_mul (g.slip.le.trans e) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_nonneg _) (by norm_num)
  obtain ⟨h₀,h₁⟩ := abs_le.mp h'
  have c := mul_le_mul_of_nonneg_right F.high (sub_nonneg.mpr (i'.trans t.le))
  let v' := F.map x-F.map a
  have bound : |v'.1|+2*B ≤ -v'.2 := by
    rw [← le_sub_iff_add_le,abs_le]
    simp only [v',Prod.fst_sub,Prod.snd_sub,Strip.map]
    constructor <;> linarith only [m,n,f,q,a',s,h₀,h₁,c,z,w,b,i']
  have abs : |polarity i*v'.1|+2*B ≤ -v'.2 := by rw [abs_mul,unit,one_mul]; exact bound
  have sp : 0 < Real.sqrt 2 := by positivity
  have sf : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  constructor
  · exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (by
      linarith only [le_abs_self (polarity i*v'.1),abs,b] : polarity i*v'.1+v'.2 < 0) sp)
  change B ≤ side i o.swap (spread i o.swap v')
  rw [spread_side]
  apply (le_div_iff₀ sp).mpr
  change B * Real.sqrt 2 ≤ polarity i*v'.1 + -1*v'.2
  linarith only [neg_le_abs (polarity i*v'.1),abs,
    mul_le_mul_of_nonneg_left sf (show 0 ≤ B by linarith only [b])]

structure Gate (S : V3 → Prop) (P Q : V3) (i : Bool) (o v : V2) (B : ℝ)
    (m : FaceTriple) (f : V3 → V2) : Prop where
  rigid : ∀ x y, S x → S y → sq2 (f x-f y) = sq3 (x-y)
  direct : m.positive f
  pin : S P
  endPt : S Q
  atPin : f P = o
  lower : ∀ x, S x → f x = o ∨ (f x).2 < o.2
  split : ∀ x, S x → (if i then v.1 ≤ (f x).1 else (f x).1 < v.1)
  outside : B ≤ polarity i*((f Q).1-o.1)
  support : ∀ x, S x → polarity i*((f x).1-o.1) ≤ polarity i*((f Q).1-o.1)

structure Template (S : V3 → Prop) (P Q : V3) (i : Bool) (B : ℝ) (m : FaceTriple)
    (C : WallLine.Frame) (d α h r ε : ℝ) (a y : V2) : Prop where
  safe : WallLine.Safe C d α h r ε
  small : h ≤ 1/2
  near : sq2 (C.p-C.plan a) < ε^2
  far : sq2 (C.q-C.plan y) < ε^2
  rail : Rail a α
  tall : 4*(B+1) ≤ a.2
  depth : if i then y = a else 4*ε < a.2-y.2
  first : S P
  second : S Q
  left : C.position d a = P
  right : atEnd C d α h r i = Q
  profile : ∀ x, S x → ∃ z, Profile α h r z ∧ C.position d z = x
  list : ∀ x, S x → x = P ∨ x = C.position d y ∨ ∃ z, Lip α h r z ∧ C.position d z = x
  marker : m = ⟨P,C.position d (0,0),C.position d (1,0)⟩

variable {S : V3 → Prop} {P Q : V3} {m : FaceTriple} {i : Bool} {o v : V2}

theorem Template.open_gate (src : Template S P Q i B m C d α h r ε a y)
    (place : if i then o = v else v.1 = o.1 + t)
    (small : 8*(t+1) ≤ B) (tp : 0 < t) (size : sq3 (C.position d y-P) ≤ 2*t^2) :
    ∃ f, Gate S P Q i o v B m f := by
  obtain ⟨F,G,c,u⟩ := src.safe.copy
  let f (x : V3) := diagonal i o (G x-F.map a)
  have range (v : V3) (h : S v) : v ∈ Set.range (C.position d) := by
    obtain ⟨x,_,e⟩ := src.profile _ h
    exact ⟨x,e⟩
  have pin : f P = o := by rw [← src.left]; simp [f,c.take,diagonal_zero]
  have e : 0 ≤ a.2-y.2 := by
    have d := src.depth
    split at d
    · rw [d,sub_self]
    exact (by linarith only [src.safe.pos] : 0 ≤ 4*ε).trans d.le
  have size' : sq2 (F.map y-F.map a) ≤ 2*t^2 := by rw [c.distance,src.left]; exact size
  obtain ⟨width,short⟩ := side_estimate c src.safe u src.near src.far e small tp size'
  have b : 1 ≤ B := by linarith
  have top (x) (q : Lip α h r x) :
      (f (C.position d x)).2 < o.2 ∧ B ≤ polarity i*((f (C.position d x)).1-o.1) := by
    simp only [f,c.take]
    exact top_far u width src.small src.safe.near src.rail b src.tall q i o
  have area (x) (e : S x) :
      (f x = o ∨ (f x).2 < o.2) ∧ (if i then v.1 ≤ (f x).1 else (f x).1 < v.1) := by
    have initial : if i then v.1 ≤ (f P).1 else (f P).1 < v.1 := by
      rw [pin]
      split at place <;> split
      · exact le_of_eq (congrArg Prod.fst place.symm)
      · contradiction
      · contradiction
      · linarith
    rcases src.list x e with rfl|rfl|⟨z,tz,rfl⟩
    · exact ⟨.inl pin,initial⟩
    · have p := src.depth
      split at p
      · rw [p,src.left]
        exact ⟨.inl pin,initial⟩
      obtain ⟨a,b⟩ := short p o
      simp only [f,c.take]
      rename_i k
      rw [Bool.not_eq_true] at k
      subst i
      simp only [Bool.false_eq_true,ite_false] at place ⊢
      exact ⟨.inr b,by rwa [place]⟩
    obtain ⟨p,q⟩ := top z tz
    refine ⟨.inr p,?_⟩
    split at place
    · rw [← place]; rename_i k; rw [ite_eq_left k]
      simp only [polarity,k,ite_true,one_mul] at q
      linarith only [q,b]
    · rename_i k; rw [ite_eq_right k]
      simp only [polarity,ite_eq_right k] at q
      linarith only [place,tp,b,q]
  refine ⟨f,?_,?_,src.first,src.second,pin,fun _ hx => (area _ hx).1,
    fun _ hx => (area _ hx).2,?_,?_⟩
  · intro x y hx hy
    unfold f
    rw [diagonal_rigid,sub_sub_sub_cancel_right]
    exact c.metric range x y hx hy
  · rw [src.marker,← src.left]
    apply FaceTriple.determinant.mpr
    change 0 < Cell.turn (f (C.position d a)) (f (C.position d (0,0))) (f (C.position d (1,0)))
    simp only [f,c.take,diagonal_order]
    simp only [Cell.turn,sub_sub_sub_cancel_right]
    rw [← Cell.turn,F.map_turn]
    apply mul_pos (mul_pos F.pos (zero_lt_one.trans_le F.high))
    simp [Cell.turn,Plane.det]
    linarith only [src.rail.1]
  · rw [← src.right]
    exact (top _ (.inr (.inr ⟨_,u.small.shifts i i,rfl⟩))).2
  intro x hx
  obtain ⟨z,qz,rfl⟩ := src.profile x hx
  rw [← src.right]
  change side i o.swap (spread i o.swap (G (C.position d z)-F.map a)) ≤
    side i o.swap (spread i o.swap (G (atEnd C d α h r i)-F.map a))
  simp only [atEnd,c.take,spread_side]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have j := u.support i (by linarith only [src.safe.near] : 8*ε ≤ 1) le_rfl qz
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at j ⊢
  linarith

end
end VertexDecision.Cap.Pins.StripCore
