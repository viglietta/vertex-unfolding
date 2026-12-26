import VertexDecision.OpenTable

noncomputable section
namespace VertexDecision.Rim
open Flare Relation

variable {V F W G : Type}

def byRows (u : F → V → Prop) (x y : V) :=
  x ≠ y ∧ ∃ f g, f ≠ g ∧ u f x ∧ u f y ∧ u g x ∧ u g y

variable {p : V → V3} {q : W → V3} {u : F → V → Prop} {v : G → W → Prop}
    {a : V → V → Prop} {b : W → W → Prop}
    (e : F ≃ G) (n : V ≃ W) (inc : ∀ i j, u i j ↔ v (e i) (n j))

theorem byRows_eq [Fintype V] [Fintype F] {face : F → V3 → Prop}
    (h : PolyhedralSphere face p u a) : byRows u = a := by
  exact funext fun i => funext fun j => propext (edge_from_rows h i j).symm

include inc in
theorem byRows_resp (x y : V) : byRows u x y ↔ byRows v (n x) (n y) := by
  constructor
  · rintro ⟨h,f,g,r,s,t,z,k⟩
    exact ⟨n.injective.ne h,e f,e g,e.injective.ne r,(inc _ _).mp s,(inc _ _).mp t,
      (inc _ _).mp z,(inc _ _).mp k⟩
  rintro ⟨h,f,g,r,s,t,z,k⟩
  obtain ⟨f,rfl⟩ := e.surjective f
  obtain ⟨g,rfl⟩ := e.surjective g
  exact ⟨fun j => h (congrArg n j),f,g,fun j => r (congrArg e j),
    (inc _ _).mpr s,(inc _ _).mpr t,(inc _ _).mpr z,(inc _ _).mpr k⟩

variable (adj : ∀ i j, a i j ↔ b (n i) (n j))
include inc adj

theorem links_resp (z : V) (x y : F ⊕ V) :
    linkEdges u a z x y ↔
      linkEdges v b (n z) ((Equiv.sumCongr e n) x) ((Equiv.sumCongr e n) y) := by
  cases x <;> cases y <;> simp [linkEdges,inc,adj]

theorem path_resp (z : V) (i j f g : F)
    (path : Bypass (linkEdges u a z) (.inl i) (.inl j) (.inl f) (.inl g)) :
    Bypass (linkEdges v b (n z)) (.inl (e i)) (.inl (e j)) (.inl (e f)) (.inl (e g)) := by
  let r := Equiv.sumCongr e n
  change ReflTransGen (avoid (linkEdges v b (n z)) (r (.inl f)) (r (.inl g)))
    (r (.inl i)) (r (.inl j))
  refine ReflTransGen.lift r ?_ _ _ path
  rintro x y ⟨m,xp,xq,yp,yq⟩
  exact ⟨(links_resp e n inc adj z _ _).mp m,r.injective.ne xp,r.injective.ne xq,
    r.injective.ne yp,r.injective.ne yq⟩

theorem hinges_pull {c : W → G → G → Prop} (h : Hinges v b c) :
    Hinges u a (fun j i k => c (n j) (e i) (e k)) := by
  obtain ⟨l,sub,local_ok,conn⟩ := h
  let j := fun z f g => l (n z) (e f) (e g)
  refine ⟨j,fun _ _ _ => sub _ _ _,?_,?_⟩
  · intro z i k f g m s a₁ a₂ b₁ b₂
    have x := local_ok (n z) (e i) (e k) (e f) (e g) m s
      (e.injective.ne a₁) (e.injective.ne a₂) (e.injective.ne b₁) (e.injective.ne b₂)
    have ri : ∀ i z, v i z ↔ u (e.symm i) (n.symm z) := fun i z => by
      rw [inc,e.apply_symm_apply,n.apply_symm_apply]
    have ra : ∀ i z, b i z ↔ a (n.symm i) (n.symm z) := fun i z => by
      rw [adj,n.apply_symm_apply,n.apply_symm_apply]
    simpa only [Equiv.symm_apply_apply] using
      path_resp e.symm n.symm ri ra _ _ _ _ _ x
  intro i k
  have z := conn (e i) (e k)
  have r := ReflTransGen.lift (p := fun f g => ∃ t, j t f g ∨ j t g f)
    e.symm (fun f g m => by
      obtain ⟨w,s⟩ := m
      exact ⟨n.symm w,by simpa only [j,Equiv.apply_symm_apply] using s⟩) _ _ z
  simpa only [Function.onFun,Equiv.symm_apply_apply] using r

variable (pos : ∀ j, p j = q (n j))

omit adj in
include pos in
theorem face_resp (i : F) : FaceOn q v (e i) = FaceOn p u i := by
  ext x
  constructor
  · rintro ⟨w,m,h⟩
    obtain ⟨j,rfl⟩ := n.surjective w
    exact ⟨j,(inc i j).mpr m,(pos j).trans h⟩
  rintro ⟨j,m,h⟩
  exact ⟨n j,(inc i j).mp m,(pos j).symm.trans h⟩

include pos

theorem pull (h : Opens q v b) : Opens p u a := by
  obtain ⟨d,hd,law⟩ := h
  have eq := face_resp e n inc pos
  have c : ∀ i k, d.retained (e i) (e k) →
      ∃ r, FaceOn p u i r ∧ FaceOn p u k r ∧ d.place (e i) r = d.place (e k) r := by
    intro i k r
    rw [← eq i,← eq k]
    exact d.contact _ _ r
  refine ⟨⟨d.place ∘ e,?_,?_,fun i k => d.retained (e i) (e k),c⟩,?_,?_⟩
  · intro i x y
    rw [← eq i]
    exact d.rigid _ _ _
  · intro i k ne
    rw [← eq i,← eq k]
    exact d.apart _ _ (e.injective.ne ne)
  · intro i k
    change ReflTransGen (fun i k => d.retained (e i) (e k)) i k
    have r := ReflTransGen.lift (p := fun i k => d.retained (e i) (e k))
      e.symm (fun x y t => by simpa only [Function.onFun,Equiv.apply_symm_apply] using t)
      _ _ (hd (e i) (e k))
    simpa only [Function.onFun,Equiv.symm_apply_apply] using r
  obtain ⟨j,sub,l,r⟩ := hinges_pull e n inc adj law
  refine ⟨j,?_,l,r⟩
  intro z i k m
  obtain ⟨a',b',s⟩ := sub z i k m
  exact ⟨(inc i z).mpr a',(inc k z).mpr b',by
    change d.place (e i) (p z) = d.place (e k) (p z)
    rw [pos]
    exact s⟩

theorem rename : Opens p u a ↔ Opens q v b := by
  refine ⟨pull e.symm n.symm ?_ ?_ ?_,pull e n inc adj pos⟩
  · intro i j
    rw [inc,e.apply_symm_apply,n.apply_symm_apply]
  · intro i j
    rw [adj,n.apply_symm_apply,n.apply_symm_apply]
  · intro i
    rw [pos,n.apply_symm_apply]

end VertexDecision.Rim
