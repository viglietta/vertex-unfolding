import VertexDecision.Offsets
import Flare.Layout

noncomputable section
namespace VertexDecision.Tilt
open Flare

section Formulas
variable {K : Type} [Field K]

def scale (d : K) := 2*d/(1+d^2)
def cosine (d : K) := (1-d^2)/(1+d^2)
def denom (d : K) (n : K × K) := 1+d^2*(n.1^2+n.2^2)
def ratio (d : K) (n p : K × K) := (n.1*p.1+n.2*p.2)/denom d n

def plan (d : K) (n p : K × K) : K × K × K :=
  let w := ratio d n p
  let y := p.2-2*d^2*n.2*w
  (p.1-2*d^2*n.1*w, y+(1-d^2)*w, -cosine d*y+scale d*(2*d*w))

def compress (d : K) (p : K × K × K) := (p.1,scale d*p.2.1,p.2.2)

def project (p : K × K × K) := (p.1,p.2.1)

def shear (n p : K × K) : K × K :=
  (p.1,p.2+(n.1*p.1+n.2*p.2))

theorem start (n p : K × K) :
    plan 0 n p = ((shear n p).1,(shear n p).2,-p.2) := by
  simp [plan,shear,ratio,denom,cosine,scale]

theorem difference (d : K) (n p q : K × K) :
    plan d n p - plan d n q = plan d n (p-q) := by
  have h : ratio d n (p-q) = ratio d n p - ratio d n q := by
    simp only [ratio,Prod.fst_sub,Prod.snd_sub]
    ring
  simp only [plan,h,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk]
  ext <;> simp <;> ring

theorem sub (d : K) (p q : K × K × K) :
    compress d p - compress d q = compress d (p-q) := by
  ext <;> simp [compress,mul_sub]

end Formulas

theorem pos {d : ℝ} (h : 0 < d) : 0 < scale d := by
  unfold scale
  positivity

theorem den_pos (d : ℝ) (n : V2) : 0 < denom d n := by
  unfold denom
  positivity

theorem turn (d y z : ℝ) :
    (scale d*y+cosine d*z)^2 + (-cosine d*y+scale d*z)^2 = y^2+z^2 := by
  have e : (scale d)^2+(cosine d)^2=1 := by
    unfold scale cosine
    field_simp
    ring
  linear_combination (y^2+z^2)*e

theorem rigid (d : ℝ) (n p : V2) : sq3 (compress d (plan d n p)) = sq2 p := by
  let w := ratio d n p
  let y := p.2-2*d^2*n.2*w
  have wdef : w * denom d n = n.1*p.1+n.2*p.2 :=
    div_mul_cancel₀ _ (den_pos d n).ne'
  have h : scale d * (y+(1-d^2)*w) = scale d*y+cosine d*(2*d*w) := by
    unfold scale cosine
    ring
  change (p.1-2*d^2*n.1*w)*(p.1-2*d^2*n.1*w) +
    (scale d * (y+(1-d^2)*w))*(scale d * (y+(1-d^2)*w)) +
    (-cosine d*y+scale d*(2*d*w))*(-cosine d*y+scale d*(2*d*w)) = _
  rw [h,add_assoc,← sq,← sq,← sq,turn]
  unfold y sq2 dot2
  unfold denom at wdef
  linear_combination 4*d^2*w*wdef

variable {V E : Type} [Fintype E] (G : Cap.Links V E) (l r : E → V2) (n : V → V2)

def layout (d : ℝ) (v : V) (p : V2) :=
  G.place l r (fun u => plan d (n u)) v p

def spatial (d : ℝ) (v : V) (p : V2) := compress d (layout G l r n d v p)

theorem pins (tree : G.Tree) (d : ℝ) (e : E) :
    spatial G l r n d (G.left e) (l e) = spatial G l r n d (G.right e) (r e) := by
  unfold spatial layout
  rw [G.joints _ _ _ tree]

theorem distances (d : ℝ) (v : V) (p q : V2) :
    sq3 (spatial G l r n d v p - spatial G l r n d v q) = sq2 (p-q) := by
  unfold spatial layout
  rw [sub,G.differences,difference,rigid]

end VertexDecision.Tilt
