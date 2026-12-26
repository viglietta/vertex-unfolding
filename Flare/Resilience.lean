import Flare.Stack

noncomputable section
namespace Flare.Stack

variable {n : ℕ}

private theorem pair_even {α : Type} (s : Finset α) (R : α → α → Prop)
    (sym : ∀ {a b}, R a b → R b a)
    (dist : ∀ {a b}, R a b → a ≠ b)
    (mate : ∀ a ∈ s, ∃! b, b ∈ s ∧ R a b) : s.card % 2 = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha⟩ := hs
      obtain ⟨b,⟨hb,ab⟩,u⟩ := mate a ha
      have hba := dist (sym ab)
      have hbe := Finset.mem_erase.mpr ⟨hba,hb⟩
      have cut : (s.erase a).erase b ⊂ s :=
        lt_trans (Finset.erase_ssubset hbe) (Finset.erase_ssubset ha)
      have smaller := ih _ cut (by
        intro c hc0
        obtain ⟨cb,ca,hc⟩ := (show c ≠ b ∧ c ≠ a ∧ c ∈ s by
          simpa only [Finset.mem_erase] using hc0)
        obtain ⟨d,⟨hd,cd⟩,e⟩ := mate c hc
        have da : d ≠ a := by
          rintro rfl
          exact cb (u c ⟨hc, sym cd⟩)
        have db : d ≠ b := by
          rintro rfl
          obtain ⟨t,_,q⟩ := mate d hd
          exact ca ((q _ ⟨hc, sym cd⟩).trans (q _ ⟨ha,sym ab⟩).symm)
        refine ⟨d, ⟨by simp [hd, db, da], cd⟩, ?_⟩
        rintro z ⟨hz,cz⟩
        exact e z ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),cz⟩)
      have he := Finset.card_erase_add_one ha
      have hf := Finset.card_erase_add_one hbe
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      rfl

private theorem third (i j : Fin 3) (ne : i ≠ j) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ l, l ≠ k → l = i ∨ l = j := by
  have aux : ∀ a b : Fin 3, a ≠ b →
      ∃ c, a ≠ c ∧ b ≠ c ∧ ∀ d, d ≠ c → d = a ∨ d = b := by decide
  exact aux i j ne

private theorem others (i : Fin 3) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∀ l, l ≠ i → l = j ∨ l = k := by
  have aux : ∀ a : Fin 3, ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
      ∀ d, d ≠ a → d = b ∨ d = c := by decide
  exact aux i

theorem neighbor_rev {v w : Vertex n} (h : ∃ i, neighbor v i = w) :
    ∃ i, neighbor w i = v := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j,k,hj,hk,ne,_⟩ := others i
  obtain ⟨a,pa⟩ := (inc_iff _ _).mp ((inc_neighbor v j i).mpr hj)
  obtain ⟨b,pb⟩ := (inc_iff _ _).mp ((inc_neighbor v k i).mpr hk)
  have ab : a ≠ b := fun e => ne (facet_injective _ (pa.symm.trans
    ((congrArg (facet (neighbor v i)) e).trans pb)))
  obtain ⟨c,_,_,u⟩ := third a b ab
  have edge := edge_unique (v := neighbor v i) (w := v) (i := c) (by
    intro l nl
    rcases u _ nl with rfl | rfl
    · rw [pa]
      exact facet_mem _ _
    · rw [pb]
      exact facet_mem _ _)
  exact ⟨c, (edge.resolve_left (neighbor_ne _ _).symm).symm⟩

private abbrev Arc (n : ℕ) := Vertex n × Vertex n

private def side (P : Vertex n → Prop) (f : Facet n) (p : Arc n) :=
  P p.1 ∧ Inc f p.1 ∧ Inc f p.2 ∧ ∃ i, neighbor p.1 i = p.2

private theorem side_mate {P : Vertex n → Prop} {f : Facet n} (p : Arc n)
    (hp : side P f p) :
    ∃! q, side P f q ∧ p.1 = q.1 ∧ p ≠ q := by
  obtain ⟨x,y⟩ := p
  change P x ∧ Inc f x ∧ Inc f y ∧ ∃ i, neighbor x i = y at hp
  obtain ⟨hx,hf,hy,i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := (inc_iff _ _).mp hf
  obtain ⟨k,ik,jk,u⟩ := third i j ((inc_neighbor _ _ _).mp hy).symm
  refine ⟨(x, neighbor x k), ⟨⟨hx,hf,(inc_neighbor x j k).mpr jk,k,rfl⟩, rfl,
    fun e => ik (neighbor_injective _ (congrArg Prod.snd e))⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hg, eq, diff⟩
  change x = a at eq
  subst a
  obtain ⟨_,_,hb,l,e⟩ := hg
  change neighbor x l = b at e
  subst b
  by_cases el : l = k
  · rw [el]
  rcases u l el with rfl | rfl
  · exact (diff rfl).elim
  · exact ((inc_neighbor _ _ _).mp hb rfl).elim

private theorem other_cut {P : Vertex n → Prop} {f : Facet n}
    {p : Arc n} (hp : side P f p) (unreached : ¬P p.2) :
    ∃ q : Arc n, side P f q ∧ ¬P q.2 ∧ q ≠ p := by
  classical
  by_contra no
  let s := Finset.univ.filter (side P f)
  have mem (q : Arc n) : q ∈ s ↔ side P f q := by simp [s]
  have even := pair_even s (fun u v => u.1 = v.1 ∧ u ≠ v)
    (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => h.2) (by
      intro a ha
      simp only [mem]
      exact side_mate a ((mem a).mp ha))
  have smaller := pair_even (s.erase p) (fun u v => u ≠ v ∧ v = u.swap)
    (by
      intro a b h
      exact ⟨h.1.symm, by rw [h.2]; rfl⟩)
    (fun h => h.1) (by
      intro a ha
      obtain ⟨ne,ma⟩ := Finset.mem_erase.mp ha
      have ha := (mem _).mp ma
      have live : P a.2 := by
        by_contra h
        exact no ⟨a,ha,h,ne⟩
      have nz : a.swap ≠ p := by
        intro e
        exact unreached (by rw [← e]; exact ha.1)
      have rev : side P f a.swap :=
        ⟨live,ha.2.2.1,ha.2.1,neighbor_rev ha.2.2.2⟩
      have diff : a ≠ a.swap := by
        intro eq
        obtain ⟨i,h⟩ := ha.2.2.2
        exact neighbor_ne a.1 i (h.trans (congrArg Prod.snd eq))
      exact ⟨a.swap, ⟨Finset.mem_erase.mpr ⟨nz, (mem _).mpr rev⟩, diff, rfl⟩,
        fun _ h => h.2.2⟩)
  have hc := Finset.card_erase_add_one ((mem p).mpr hp)
  omega

private def Crosses (P : Vertex n → Prop) (p : Arc n) :=
  P p.1 ∧ ¬P p.2 ∧ ∃ i, neighbor p.1 i = p.2

private theorem three_cut {P : Vertex n → Prop} {p : Arc n} (h : Crosses P p) :
    ∃ q r : Arc n, Crosses P q ∧ Crosses P r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨x,y⟩ := p
  change P x ∧ ¬P y ∧ ∃ i, neighbor x i = y at h
  obtain ⟨hx,hy,i,rfl⟩ := h
  obtain ⟨j,k,hj,hk,_,u⟩ := others i
  have start (a : Fin 3) (ha : a ≠ i) :
      side P (facet x a) (x,neighbor x i) :=
    ⟨hx,facet_mem _ _,(inc_neighbor _ _ _).mpr ha,i,rfl⟩
  obtain ⟨q, hq,nq,dq⟩ := other_cut (start j hj) hy
  obtain ⟨r, hr,nr,dr⟩ := other_cut (start k hk) hy
  refine ⟨q,r,⟨hq.1,nq,hq.2.2.2⟩,⟨hr.1,nr,hr.2.2.2⟩,dq.symm,dr.symm,?_⟩
  rintro rfl
  have both (w : Vertex n) (a : Inc (facet x j) w) (b : Inc (facet x k) w) :
      w = x ∨ w = neighbor x i := by
    apply edge_unique
    intro l hl
    rcases u l hl with rfl | rfl
    · exact a
    · exact b
  have h1 := both q.1 hq.2.1 hr.2.1
  have h2 := both q.2 hq.2.2.1 hr.2.2.1
  exact dq (Prod.ext (h1.resolve_right (fun e => hy (e ▸ hq.1)))
    (h2.resolve_left (fun e => nq (e.symm ▸ hx))))

theorem resilient (deleted : Finset (Vertex n × Vertex n)) (small : deleted.card ≤ 2)
    (v w : Vertex n) :
    Relation.ReflTransGen
      (fun a b => (∃ i, neighbor a i = b) ∧ (a,b) ∉ deleted ∧ (b,a) ∉ deleted) v w := by
  classical
  let P := Relation.ReflTransGen
    (fun a b => (∃ i, neighbor a i = b) ∧ (a,b) ∉ deleted ∧ (b,a) ∉ deleted) v
  let orient := fun d : Arc n => if P d.1 then d else d.swap
  have hit (p : Arc n) (h : Crosses P p) : p ∈ deleted.image orient := by
    by_cases forward : p ∈ deleted
    · exact Finset.mem_image.mpr ⟨p,forward,ite_eq_left h.1⟩
    have back : p.swap ∈ deleted := by
      by_contra notback
      exact h.2.1 (h.1.tail ⟨h.2.2,forward,notback⟩)
    exact Finset.mem_image.mpr ⟨p.swap,back,ite_eq_right h.2.1⟩
  change P w
  induction connected v w with
  | refl => exact .refl
  | @tail a b _ h live =>
    by_contra dead
    have cut : Crosses P (a,b) := ⟨live,dead,h⟩
    obtain ⟨q,r,hq,hr,pq,pr,qr⟩ := three_cut cut
    have sub : {(a,b),q,r} ⊆ deleted.image orient := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hit _ cut
      · exact hit _ hq
      · exact hit _ hr
    have too := (Finset.card_le_card sub).trans (Finset.card_image_le.trans small)
    simp [pq,pr,qr] at too

end Flare.Stack
