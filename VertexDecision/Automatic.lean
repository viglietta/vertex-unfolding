import VertexDecision.Reframe

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open Slide (Axes)

variable {U K : Type} {S : Skeleton U K} {s : ℝ}
   {F : U ⊕ Tags S.kind → V2 → V2} {a b : U} {u v : Pole}

def Coherent (s : ℝ) (A B : Descriptor) (f g : V2 → V2) (u v : Pole) :=
  ∃ x y, Axes x y ∧
    (∀ z ∈ Side A s u, f (quarter u z) = physical (f (quarter u 0)) x y z) ∧
    (∀ z ∈ Side B s v, g (quarter v z) = physical (f (quarter u 0)) (-x) (-y) z)

theorem Coherent.rev {A B : Descriptor} {f g : V2 → V2}
    (h : Coherent s A B f g u v) (pin : f (quarter u 0) = g (quarter v 0)) :
    Coherent s B A g f v u := by
  obtain ⟨x,y,t,l,r⟩ := h
  rw [pin] at l r
  exact ⟨-x,-y,axes_neg t,r,by simpa using l⟩

def rescaled (f : V2 → V2) (u : Pole) := zoom (5/2) ∘ f ∘ quarter u

def pieceAt (S : Skeleton U K) (s : ℝ) (F : U ⊕ Tags S.kind → V2 → V2)
    (z : U ⊕ Tags S.kind) :=
  zoom (5/2) '' (F z '' Lock.Plate.corners (sheet S.kind s z))

theorem piece_eq (a : U) (u : Pole) (s : ℝ) :
    pieceAt S s F (.inl a) = rescaled (F (.inl a)) u '' Side (S.kind a) s u := by
  rw [rescaled,Set.image_comp,Set.image_comp,quarter_side]
  rfl

def tag (d : U → Descriptor) (a : U) (u : Pole) (l : Bool)
    (h : if l then (d a).owns u = true else (d a).bonded u = true) : Tags d :=
  ⟨⟨a,u,l⟩,h⟩

variable (ok : Installed S.kind s S.graph S.socket F)
include ok

theorem scaled_apart {i j} (e : i ≠ j) : Apart (pieceAt S s F i) (pieceAt S s F j) :=
  zoom_apart (by norm_num) (ok.2.1 i j e)

theorem scale_rigid (t : (S.kind a).bonded u = true) :
    Rigid (Side (S.kind a) s u) (rescaled (F (.inl a)) u) := by
  intro x hx y hy
  have e := ok.1 (.inl a) (quarter u x) hx (quarter u y) hy
  change sq2 _ = (S.kind a).factor s * _ at e
  rw [scale_bond t,quarter_dist] at e
  simp only [rescaled,Function.comp_apply,zoom_dist,e]
  ring

theorem scaled_copy (z : Tags S.kind) :
    TagCopy s ((delta s)^2) (zoom (5/2) (F (.inl z.val.1) ((S.kind z.val.1).atFlag s (markAt z))))
      (pieceAt S s F (.inr z)) := by
  refine ⟨zoom (5/2) ∘ F (.inr z),by rw [ok.2.2.2]; rfl,?_,?_⟩
  · change _ ⊆ zoom _ '' (F _ '' Lock.Plate.corners (tagList _))
    rw [tag_set,Set.image_comp]
    exact Set.Subset.rfl
  · intro x hx y hy
    have r (z : Tags S.kind) : Lock.Plate.corners (sheet S.kind s (.inr z)) = tagShape s := tag_set s
    have e := ok.1 (.inr z) x ((r z).symm ▸ hx) y ((r z).symm ▸ hy)
    change sq2 _ = (2/5:ℝ)^2/(1+s^2) * _ at e
    simp only [Function.comp_apply,zoom_dist,e]
    have pos : 0 < 1+s^2 := by positivity
    field_simp

set_option maxHeartbeats 500000 in
theorem force (pos : 0 < s) (sm : s ≤ 1/10000) (ne : a ≠ b)
    (l : (S.kind a).bonded u = true) (r : (S.kind b).bonded v = true)
    (own : (S.kind a).owns u = true) (other : (S.kind b).owns v = false)
    (eq : F (.inl a) (quarter u 0) = F (.inl b) (quarter v 0)) :
    Coherent s (S.kind a) (S.kind b) (F (.inl a)) (F (.inl b)) u v := by
  have ax : ∃ e, reference s e true ⊆ Side (S.kind a) s u := by
    obtain ⟨p,_,t⟩ := reframe (S.valid a) l s
    rw [←t,←own]
    exact ⟨_,contains _ _⟩
  have bx : ∃ e, reference s e false ⊆ Side (S.kind b) s v := by
    obtain ⟨p,_,t⟩ := reframe (S.valid b) r s
    rw [←t,←other]
    exact ⟨_,contains _ _⟩
  obtain ⟨i,aa⟩ := ax
  obtain ⟨j,bb⟩ := bx
  let k : Tags S.kind := tag S.kind a u false l
  let n : Tags S.kind := tag S.kind b v false r
  let m : Tags S.kind := tag S.kind a u true own
  have pivot : rescaled (F (.inl b)) v 0 = rescaled (F (.inl a)) u 0 := by simp [rescaled,eq]
  obtain ⟨x,y,h,f,g⟩ := forced_bond pos sm aa bb
    (scale_rigid (S := S) ok l) (scale_rigid (S := S) ok r) pivot
    (scaled_copy (S := S) ok k) (scaled_copy (S := S) ok n) (scaled_copy (S := S) ok m)
    (by rw [← piece_eq,← piece_eq]; exact scaled_apart (S := S) ok (by simp [ne.symm]))
    (by rw [← piece_eq]; exact scaled_apart (S := S) ok (by simp))
    (by rw [← piece_eq]; exact scaled_apart (S := S) ok (by simp))
    (by rw [← piece_eq]; exact scaled_apart (S := S) ok (by simp))
    (by rw [← piece_eq]; exact scaled_apart (S := S) ok (by simp))
    (by rw [← piece_eq]; exact scaled_apart (S := S) ok (by simp))
    (by rw [← piece_eq]; exact scaled_apart (S := S) ok (by simp))
    (scaled_apart (S := S) ok (by simp [k,n,tag,ne]))
  refine ⟨x,y,h,?_,?_⟩
  · intro z hz
    have e := f z hz
    apply Prod.ext
    · have t := congrArg Prod.fst e
      simp [physical,rescaled,zoom,place] at t ⊢
      linarith
    · have t := congrArg Prod.snd e
      simp [physical,rescaled,zoom,place] at t ⊢
      linarith
  · intro z hz
    have e := g z hz
    apply Prod.ext
    · have t := congrArg Prod.fst e
      simp [physical,rescaled,zoom,place] at t ⊢
      linarith
    · have t := congrArg Prod.snd e
      simp [physical,rescaled,zoom,place] at t ⊢
      linarith

structure Compressed (S : Skeleton U K) (s : ℝ) (f : U → V2 → V2) : Prop where
  exactLength : ∀ a, scaled ((S.kind a).cornerSet s) (f a) ((S.kind a).factor s)
  apart : ∀ a b, a ≠ b →
    Apart (f a '' (S.kind a).cornerSet s) (f b '' (S.kind b).cornerSet s)
  joint : ∀ i, f (S.graph.left i) ((S.kind (S.graph.left i)).atFlag s (S.socket (.inl i)).flag) =
    f (S.graph.right i) ((S.kind (S.graph.right i)).atFlag s (S.socket (.inr i)).flag)
  aligned : ∀ i u v, S.socket (.inl i) = .face u → S.socket (.inr i) = .face v →
    Coherent s (S.kind (S.graph.left i)) (S.kind (S.graph.right i)) (f (S.graph.left i))
      (f (S.graph.right i)) u v

theorem compress (pos : 0 < s) (sm : s ≤ 1/10000) :
    Compressed S s (fun a => F (.inl a)) := by
  refine ⟨fun a => ok.1 (.inl a),fun a b h => ok.2.1 _ _ (fun e => h (Sum.inl.inj e)),
    ok.2.2.1,?_⟩
  intro i u v l r
  have h := S.paired i
  have eq := ok.2.2.1 i
  rw [l,r] at h eq
  have ne : S.graph.left i ≠ S.graph.right i := by
    intro e
    apply S.tree.2 i
    rw [e]
  obtain ⟨a,b,d⟩ := h
  cases c : (S.kind (S.graph.left i)).owns u <;>
    cases t : (S.kind (S.graph.right i)).owns v <;> rw [c,t] at d
  · contradiction
  · exact (force (S := S) ok pos sm ne.symm b a t c eq.symm).rev eq.symm
  · exact force (S := S) ok pos sm ne a b c t eq
  · contradiction

end VertexDecision.Trace.Build
