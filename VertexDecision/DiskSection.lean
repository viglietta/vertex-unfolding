import VertexDecision.SectionData

noncomputable section
namespace VertexDecision.DiskSection
open Flare

def On (v h : ℝ) (i : Index) (z : V2) :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = 1 ∧
    z = r • vertex v h i+s • vertex v h (next i)

variable {v h : ℝ} {i j : Index} {z : V2}

theorem start (v h : ℝ) (i : Index) : On v h i (vertex v h i) :=
  ⟨1,0,by norm_num,le_rfl,by norm_num,by apply Prod.ext <;> simp⟩

theorem finish (v h : ℝ) (i : Index) : On v h i (vertex v h (next i)) :=
  ⟨0,1,le_rfl,by norm_num,by norm_num,by apply Prod.ext <;> simp⟩

theorem Axis.linear (n : Axis) (h r s : ℝ) (a b : V2) :
    n.form h (r • a+s • b) = r*n.form h a+s*n.form h b := by
  simp [form]
  ring

theorem Score.ne {a b : Score} (p : 0 ≤ v) (q : 0 ≤ h)
    (test : a.below b = true ∨ b.below a = true) : a.val v h ≠ b.val v h :=
  test.elim (fun t => (lt p q t).ne) (fun t => (lt p q t).ne')

theorem distinct (p : 0 ≤ v) (q : 0 ≤ h) (i : Index) :
    (vertex v h i).1 ≠ (vertex v h (next i)).1 := by
  have test := corners i
  simp only [corner,Bool.and_eq_true,Bool.or_eq_true] at test
  have neq := Score.ne p q test.2
  rw [← eval,← eval] at neq
  simpa [Axis.form,vertex] using neq

theorem bend (p : 0 ≤ v) (q : 0 ≤ h) (i : Index) :
    let n := (node i).axis
    n.form h (vertex v h i) = n.form h (vertex v h (next i)) ∧
    n.form h (vertex v h (next (next i))) ≠ n.form h (vertex v h i) := by
  have test := corners i
  simp only [corner,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  simp only [vertex,eval]
  exact ⟨congrArg (fun x : Score => x.val v h) test.1.1,(Score.ne p q test.1.2).symm⟩

theorem nonflat (p : 0 ≤ v) (q : 0 ≤ h) (i : Index) :
    Plane.det (vertex v h (next i)-vertex v h i)
      (vertex v h (next (next i))-vertex v h i) ≠ 0 := by
  obtain ⟨same,ne⟩ := bend p q i
  let n := (node i).axis
  let a := vertex v h i
  let b := vertex v h (next i)
  let c := vertex v h (next (next i))
  have id : (b.1-a.1)*(n.form h c-n.form h a) =
      (c.1-a.1)*(n.form h b-n.form h a)+n.y*Plane.det (b-a) (c-a) := by
    simp only [Axis.form,Plane.det,Prod.fst_sub,Prod.snd_sub]
    ring
  intro zero
  change Plane.det (b-a) (c-a) = 0 at zero
  have eq : n.form h b-n.form h a = 0 := sub_eq_zero.mpr same.symm
  rw [zero,eq,mul_zero,mul_zero,add_zero] at id
  exact ne (sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left
    (sub_ne_zero.mpr (distinct p q i).symm)))

theorem consecutive (p : 0 ≤ v) (q : 0 ≤ h) (u : On v h i z)
    (w : On v h (next i) z) : z = vertex v h (next i) := by
  let n := (node i).axis
  obtain ⟨same,ne⟩ := bend p q i
  have hit : n.form h z = n.form h (vertex v h i) := by
    obtain ⟨r,s,_,_,tot,rfl⟩ := u
    rw [Axis.linear,← show n.form h _ = n.form h _ from same,← add_mul,tot,one_mul]
  obtain ⟨r,s,_,_,tot,rfl⟩ := w
  have eq : n.form h (vertex v h (next i)) = n.form h (vertex v h i) := same.symm
  rw [Axis.linear,eq] at hit
  have zero : s*(n.form h (vertex v h (next (next i)))-n.form h (vertex v h i)) = 0 := by
    linarith only [hit,congrArg (fun x => x*n.form h (vertex v h i)) tot]
  have s0 := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne)
  apply Prod.ext <;> simp [s0,show r = 1 by linarith only [tot,s0]]

private theorem between {a b c r s : ℝ} (u : a < c) (w : b < c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (tot : r+s = 1) : r*a+s*b < c := by
  rcases hr.eq_or_lt with z|pr
  · rw [← z,show s = 1 by linarith only [tot,z]]
    simpa using w
  linarith only [mul_lt_mul_of_pos_left u pr,mul_le_mul_of_nonneg_left w.le hs,
    congrArg (fun x => x*c) tot]

private theorem cut {n : Axis} (p : 0 ≤ v) (q : 0 ≤ h)
    (test : earlier n i j = true) (u : On v h i z) (w : On v h j z) : False := by
  simp only [earlier,Bool.and_eq_true] at test
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := test
  have k (i j : Index) (e : (score n (node i)).below (score n (node j)) = true) :
      n.form h (vertex v h i) < n.form h (vertex v h j) := by
    rw [vertex,vertex,eval,eval]
    exact Score.lt p q e
  have one : n.form h z < n.form h (vertex v h j) ∧
      n.form h z < n.form h (vertex v h (next j)) := by
    obtain ⟨r,s,hr,hs,tot,rfl⟩ := u
    rw [Axis.linear]
    exact ⟨between (k _ _ a) (k _ _ c) hr hs tot,between (k _ _ b) (k _ _ d) hr hs tot⟩
  obtain ⟨r,s,hr,hs,tot,eq⟩ := w
  have bad := between (neg_lt_neg one.1) (neg_lt_neg one.2) hr hs tot
  rw [eq,Axis.linear] at bad
  linarith only [bad]

private theorem ordered (p : 0 ≤ v) (q : 0 ≤ h) (ij : i < j)
    (u : On v h i z) (w : On v h j z) :
    (next i = j ∧ z = vertex v h j) ∨ (next j = i ∧ z = vertex v h i) := by
  have test := pairs i j
  simp only [pair,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with ((small|⟨rfl,rfl⟩)|a)|b
  · have eq : next i = j := by
      apply Fin.ext
      change (i.val+1)%28 = j.val
      change i.val < j.val at ij
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    subst j
    exact .inl ⟨rfl,consecutive p q u w⟩
  · have e : next 27 = 0 := by decide
    have u' : On v h (next 27) z := by rw [e]; exact u
    have r := consecutive p q w u'
    rw [e] at r
    exact Or.inr ⟨e,r⟩
  · exact False.elim (cut p q a u w)
  · exact False.elim (cut p q b w u)

theorem simple (p : 0 ≤ v) (q : 0 ≤ h) (ij : i ≠ j)
    (u : On v h i z) (w : On v h j z) :
    (next i = j ∧ z = vertex v h j) ∨ (next j = i ∧ z = vertex v h i) := by
  rcases lt_or_gt_of_ne ij with less|more
  · exact ordered p q less u w
  exact (ordered p q more w u).symm

theorem injective (p : 0 ≤ v) (q : 0 ≤ h) : Function.Injective (vertex v h) := by
  intro i j eq
  by_contra ne
  have joint := simple p q ne (start v h i) (eq.symm ▸ start v h j)
  rcases joint with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact distinct p q i (congrArg Prod.fst eq)
  · exact distinct p q j (congrArg Prod.fst eq.symm)

end VertexDecision.DiskSection
