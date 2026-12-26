import VertexDecision.VariantReduction
import VertexDecision.KeptScale

noncomputable section
namespace VertexDecision.Variants
open Flare StrictTree ContactOptions

variable {F V : Type} {p : V → V3} {u : F → V → Prop} {z : F → V → V2}
    {data : Frame F V} {a : ℝ} {T : StrictTree.Tree F}

def contacts (u : F → V → Prop) (z : F → V → V2) (v : V) (i j : F) :=
  Link u z i j v

theorem contact_groups [Fintype F] (m : StrictTree.Metric p u z) (h : Exact u z T) :
    Groups u z (contacts u z) := by
  refine ⟨fun _ _ e => ⟨e,e,rfl⟩,?_,?_,fun _ _ _ e => e,conditions_paths (conditions_of_exact m h)⟩
  · exact fun _ _ _ e => ⟨e.2.1,e.1,e.2.2.symm⟩
  exact fun _ _ _ _ e f => ⟨e.1,f.2.1,e.2.2.trans f.2.2⟩

def Witness (p : V → V3) (u : F → V → Prop) (data : Frame F V) : Prop :=
  ∃ z T, StrictTree.Metric p u z ∧ Exact u z T ∧ Up data z ∧ OnSurface data (contacts u z)

def grow (a : ℝ) (z : F → V → V2) (f : F) (v : V) : V2 := a • z f v

theorem scaled_hull (i : F) :
    convexHull ℝ (StrictTree.corners u (grow a z) i) =
      (fun x : V2 => a • x) '' convexHull ℝ (StrictTree.corners u z i) := by
  have e : IsLinearMap ℝ (fun x : V2 => a • x) :=
    ⟨fun x y => smul_add _ _ _,fun c x => smul_comm a c x⟩
  rw [e.image_convexHull,StrictTree.corners,StrictTree.corners,Set.image_image]
  rfl

theorem scaled_contacts (ha : 0 < a) : contacts u (grow a z) = contacts u z := by
  funext v f g
  simp only [contacts,Link,grow,(smul_right_injective V2 ha.ne').eq_iff]

theorem scaled_exact (ha : 0 < a) (h : Exact u z T) : Exact u (grow a z) T := by
  intro i j ne
  have inj : Function.Injective (fun x : V2 => a • x) := smul_right_injective V2 ha.ne'
  obtain ⟨adj,apart⟩ := h i j ne
  constructor
  · intro e
    obtain ⟨v,l,q⟩ := adj e
    refine ⟨v,?_,?_⟩
    · change contacts u (grow a z) v i j
      rw [scaled_contacts ha]
      exact l
    rw [scaled_hull,scaled_hull,← Set.image_inter inj,q,Set.image_singleton]
    rfl
  intro e
  rw [scaled_hull,scaled_hull,Set.disjoint_iff_inter_eq_empty,← Set.image_inter inj,
    Set.disjoint_iff_inter_eq_empty.mp (apart e),Set.image_empty]

theorem Witness.dilate (h : Witness p u data) (ha : 0 < a) :
    Witness (Dilation.mul a p) u data := by
  obtain ⟨z,T,m,r,up,s⟩ := h
  refine ⟨grow a z,T,?_,scaled_exact ha r,?_,by rwa [scaled_contacts ha]⟩
  · intro i j k u v
    have e := m i j k u v
    simp only [grow,Dilation.mul,sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e ⊢
    linear_combination a^2 * e
  intro i
  have ht := up i
  dsimp only at ht ⊢
  have l := mul_pos (pow_pos ha 2) ht
  simp only [grow,Plane.det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at l ⊢
  linarith only [l]

theorem scaled_variants [Fintype F] {x : V → ETR.Point} {yes : Prop}
    (ha : 0 < a) (eq : ETR.spatial ∘ x = Dilation.mul a p)
    (inj : Function.Injective (ETR.spatial ∘ x))
    (positive : yes → Witness p u data)
    (negative : ∀ d : Development (FaceOn p u), d.connected → yes)
    (model : Policy) : Unfolds model data (ETR.spatial ∘ x) u ↔ yes := by
  apply all_from_extremes inj
  · intro e
    have s := (positive e).dilate ha
    rw [← eq] at s
    obtain ⟨z,T,m,r,f,k⟩ := s
    exact ⟨z,T,_,m,r,contact_groups m r,f,k⟩
  · intro d conn
    have e : Dilation.mul a⁻¹ (ETR.spatial ∘ x) = p := by
      rw [eq]; exact funext fun _ => inv_smul_smul₀ ha.ne' _
    have back : ∀ v : Development (FaceOn (Dilation.mul a⁻¹ (ETR.spatial ∘ x)) u),
        v.connected → yes := by rwa [e]
    exact back (Dilation.carry (inv_pos.mpr ha) d) conn

end VertexDecision.Variants
