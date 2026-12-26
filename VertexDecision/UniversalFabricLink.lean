import VertexDecision.UniversalFabricBase

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {p q : Pt} {e : step p q} {flip : Bool} {L r t : ℝ} {o : V2} {u : ℤ}

def marks (e : step p q) (flip : Bool) (o : V2) (L r t : ℝ) : Fin 10 → V2 :=
  image e flip false o L ∘ plate L r t

theorem ends (big : 40000 ≤ L) (i : Fin 10) :
    image e flip true o L (plate L r t i) = marks e flip o L r t (Fin.rev i) := by
  rw [mirror e flip o big,reverse]
  rfl

theorem origin (far : Bool) :
    image e flip far o L (plate L r t 2) = center p q o far := by
  simp [image,embed,Lock.place,plate]

theorem front (hu : 0 < u) :
    atCorner o (unit u)⁻¹ (Trunk.post u p q) = marks e flip o L r t 2 := by
  change o + Lattice.read u _ = image e flip false o L (plate L r t 2)
  rw [origin,((Trunk.ends u p q).1.read_eq hu)]
  simp [center,tip,hand,shaft,sub_eq_add_neg]

theorem rear (hu : 0 < u) (big : 40000 ≤ L) :
    atCorner o (unit u)⁻¹ (Trunk.post u q p) = marks e flip o L r t 7 := by
  change o + Lattice.read u _ = marks e flip o L r t (Fin.rev 2)
  rw [← ends big,origin,((Trunk.ends u p q).2.read_eq hu)]
  simp [center,tip,hand,shaft]

theorem translate (e : step p q) (flip : Bool) (o : V2) (big : 40000 ≤ L) (a b : ℝ) :
    image e flip false o L ((if flip then -b else b)*(10*L),(-1/8-a)*(10*L)) =
      o + (realPt (p+q) + a • shaft p q + b • across p q) := by
  have lp : 0 < L := by linarith
  cases flip <;> ext <;> simp [image,view,center,tip,hand,embed,factor,Lock.place]
    <;> field_simp <;> ring

theorem contains {S : Set V2} (h : Fit L r t) (cv : Convex ℝ S)
    (v : ∀ i, marks e flip o L r t i ∈ S) {a b : ℝ} (ha : |a| ≤ 3/40) (hb : |b| ≤ 1/20) :
    o + (realPt (p+q) + a • shaft p q + b • across p q) ∈ S := by
  rw [← translate e flip o h.big a b]
  have lp : 0 < L := by linarith only [h.big]
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have aa := mul_le_mul_of_nonneg_right ha'.1 lp.le
  have ab := mul_le_mul_of_nonneg_right ha'.2 lp.le
  have ba := mul_le_mul_of_nonneg_right hb'.1 lp.le
  have bb := mul_le_mul_of_nonneg_right hb'.2 lp.le
  apply rectangle h (pull cv (view e flip false) (center p q o false) (factor L)) v
  · split <;> constructor <;> linarith only [lp,ba,bb]
  constructor <;> linarith only [aa,ab]

theorem link {S : Set V2} (hu : 0 < u) (h : Fit L r t) (cv : Convex ℝ S)
    (v : ∀ i, marks e flip o L r t i ∈ S) :
    ∀ z ∈ Trunk.link u p q, atCorner o (unit u)⁻¹ z ∈ S := by
  have c := Lattice.grid_ok u (p+q)
  have a : Lattice.LR u (Lattice.fortieths u 3) (3/40) := by
    convert Lattice.fortieths_ok u 3 using 1
  have b : Lattice.LR u (Lattice.fortieths u 2) (1/20) := by
    convert Lattice.fortieths_ok u 2 using 1
    norm_num
  have ap := a.along (q-p)
  have bp := b.along (Trunk.transverse (q-p))
  intro z hz
  simp only [Trunk.link,Trunk.frame,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [front (e := e) (L := L) (r := r) (t := t) (flip := flip) hu]
    exact v _
  · rw [rear (e := e) (r := r) (t := t) (flip := flip) hu h.big]
    exact v _
  all_goals change o + Lattice.read u _ ∈ S
  · rw [((c.sub ap).sub bp).read_eq hu,sub_eq_add_neg,sub_eq_add_neg,← neg_smul,← neg_smul]
    exact contains h cv v (by norm_num) (by norm_num)
  · rw [((c.add ap).sub bp).read_eq hu,sub_eq_add_neg,← neg_smul]
    exact contains h cv v (by norm_num) (by norm_num)
  · rw [((c.add ap).add bp).read_eq hu]
    exact contains h cv v (by norm_num) (by norm_num)
  rw [((c.sub ap).add bp).read_eq hu,sub_eq_add_neg,← neg_smul]
  exact contains h cv v (by norm_num) (by norm_num)

end VertexDecision.Universal.Fabric

