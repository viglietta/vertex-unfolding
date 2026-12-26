import VertexDecision.PolicyTerms

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

variable {F V : Type} [DecidableEq F] [DecidableEq V]
    (fs : List F) (vs : F → List V) (d : Frame F V)

def star (v : V) : List F := fs.filter fun a => decide (v ∈ vs a)

def everyPair (f : V → F → F → Clause F V) : Clause F V :=
  allOf fs fun a => allOf (vs a) fun v => allOf (star fs vs v) (f v a)

def locate : Clause F V :=
  everyPair fs vs fun v a b => ifTogether v a b (samePoint (pt a v) (pt b v))

def paths (root : F) : Clause F V :=
  allOf fs fun a => .or (.const (decide (a = root)))
    (someOf (vs a) fun v => someOf (star fs vs v) fun b =>
      .and (.lt (depth b) (depth a)) (together v b a))

def surface : Clause F V :=
  everyPair fs vs fun v a c =>
    allOf (star fs vs v) fun b => allOf (star fs vs v) fun k =>
      testIf (d.around v a < d.around v b ∧ d.around v b < d.around v c ∧
        d.around v c < d.around v k) fun _ =>
        ifTogether v a c (ifTogether v b k (together v a b))

def fans : Clause F V :=
  everyPair fs vs fun v a b => allOf (star fs vs v) fun c =>
    testIf (d.around v a < d.around v b ∧ d.around v b < d.around v c) fun _ =>
      ifTogether v a b (ifTogether v a c (ccw
        (direction d v a) (direction d v b) (direction d v c)))

def branch (v t : V) (a c b k : F) : Clause F V :=
  testIf (a ≠ b ∧ a ≠ c ∧ a ≠ k ∧ b ≠ c ∧ b ≠ k ∧ c ≠ k) fun _ =>
    ifTogether v a c (ifTogether t b k (ifSame (pt a v) (pt b t)
      (ifTurns (direction d v a) (direction d t b) (direction d v c)
        (ifTurns (direction d v a) (direction d v c) (direction d t k)
          (.and (.const (decide (v = t))) (together v a b))))))

def plane : Clause F V :=
  everyPair fs vs fun v a c =>
    everyPair fs vs fun t b k => branch d v t a c b k

def localTests (root : F) (p : Policy) : Clause F V :=
  .and (locate fs vs) (.and (paths fs vs root)
    (.and (testIf (p.faceUp = true) fun _ => allOf fs (oriented d))
      (.and (testIf (p.surface = true) fun _ => surface fs vs d)
        (.and (testIf (p.fan = true) fun _ => fans fs vs d)
          (testIf (p.planar = true) fun _ => plane fs vs d)))))

def build (pos : V → Point) (root : F) (p : Policy) : Clause F V :=
  .and ((ContactOptions.Printer.build fs vs pos root p.points p.tree).mapVars Sum.inl)
    (localTests fs vs d root p.canonical)

noncomputable section
variable (w : Vars F V → ℝ) (full : ∀ i, i ∈ fs)
include full

omit [DecidableEq F] in
theorem mem_star (v : V) (i : F) : i ∈ star fs vs v ↔ uses vs i v := by
  simp only [star,List.mem_filter,full,true_and,decide_eq_true_eq,uses]

omit [DecidableEq F] in
theorem eval_everyPair (f : V → F → F → Clause F V) :
    (everyPair fs vs f).eval w ↔ ∀ v a b, uses vs a v → uses vs b v → (f v a b).eval w := by
  simp only [everyPair,eval_all,full,true_implies,mem_star fs vs full]
  exact ⟨fun h v a b x y => h a v x b y,fun h a v x b y => h v a b x y⟩

omit [DecidableEq F] in
theorem eval_locate :
    (locate fs vs).eval w ↔ Positioned (uses vs) (xy w) (key w) := by
  simp only [locate,eval_everyPair fs vs w full,eval_ifTogether,eval_samePoint,vec_pt,
    Positioned,ByCode,and_imp]

theorem eval_paths (root : F) :
    (paths fs vs root).eval w ↔ Parents (Linked (uses vs) (key w)) root (rank w) := by
  simp only [paths,eval_all,full,true_implies,Formula.eval,eval_some,mem_star fs vs full,
    decide_eq_true_eq,eval_together,Parents,depth,Term.eval,rank,Linked,ByCode]
  constructor
  · intro h a
    rcases h a with e|⟨v,x,b,y,r,k⟩
    · exact .inl e
    exact .inr ⟨b,r,v,y,x,k⟩
  intro h a
  rcases h a with e|⟨b,r,v,y,x,k⟩
  · exact .inl e
  exact .inr ⟨v,x,b,y,r,k⟩

omit [DecidableEq F] [DecidableEq V] in
theorem eval_up : (allOf fs (oriented d)).eval w ↔ Up d (xy w) := by
  simp only [eval_all,full,true_implies,eval_oriented,Up]

omit [DecidableEq F] in
theorem eval_surface :
    (surface fs vs d).eval w ↔ OnSurface d (ByCode (uses vs) (key w)) := by
  simp only [surface,eval_everyPair fs vs w full,eval_all,mem_star fs vs full,eval_testIf,
    eval_ifTogether,eval_together]
  constructor
  · rintro h v a b c k ab bc ck ⟨ha,hc,ac⟩ ⟨hb,hk,bk⟩
    exact ⟨ha,hb,h v a c ha hc b hb k hk ⟨ab,bc,ck⟩ ac bk⟩
  rintro h v a c ha hc b hb k hk ⟨ab,bc,ck⟩ ac bk
  exact (h v a b c k ab bc ck ⟨ha,hc,ac⟩ ⟨hb,hk,bk⟩).2.2

omit [DecidableEq F] in
theorem eval_fans :
    (fans fs vs d).eval w ↔ Fan d (xy w) (ByCode (uses vs) (key w)) := by
  simp only [fans,eval_everyPair fs vs w full,eval_all,mem_star fs vs full,eval_testIf,
    eval_ifTogether,eval_ccw,eval_direction]
  constructor
  · rintro h v a b c ab bc ⟨ha,hb,e⟩ ⟨_,hc,f⟩
    exact h v a b ha hb c hc ⟨ab,bc⟩ e f
  rintro h v a b ha hb c hc ⟨ab,bc⟩ e f
  exact h v a b c ab bc ⟨ha,hb,e⟩ ⟨ha,hc,f⟩

theorem eval_plane :
    (plane fs vs d).eval w ↔ InPlane d (xy w) (ByCode (uses vs) (key w)) := by
  simp only [plane,eval_everyPair fs vs w full,branch,eval_testIf,eval_ifTogether,
    eval_ifSame,vec_pt,eval_ifTurns,eval_direction,Formula.eval,decide_eq_true_eq,eval_together]
  constructor
  · rintro h v t a b c k ab ac ak bc bk ck ⟨ha,hc,e⟩ ⟨hb,hk,f⟩ same x y
    obtain ⟨rfl,j⟩ := h v a c ha hc t b k hb hk ⟨ab,ac,ak,bc,bk,ck⟩ e f same x y
    exact ⟨rfl,ha,hb,j⟩
  rintro h v a c ha hc t b k hb hk ⟨ab,ac,ak,bc,bk,ck⟩ e f same x y
  obtain ⟨u,j⟩ := h v t a b c k ab ac ak bc bk ck ⟨ha,hc,e⟩ ⟨hb,hk,f⟩ same x y
  exact ⟨u,j.2.2⟩

theorem eval_local (root : F) (p : Policy) :
    (localTests fs vs d root p).eval w ↔
    Witness p d (uses vs) (xy w) root (key w) (rank w) := by
  simp only [localTests,Formula.eval,eval_testIf,eval_locate fs vs w full,eval_paths fs vs w full,
    eval_up fs d w full,eval_surface fs vs d w full,eval_fans fs vs d w full,eval_plane fs vs d w full,
    Witness]

end
end VertexDecision.PolicyPrint
