import VertexDecision.StationTurn
import VertexDecision.StationEdge

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s : ℝ} {p q r : V2} {own : Bool} {f : Front}

private theorem tether_rise (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool)
    (a : RightTip p) (b : LeftTip r)
    (d : Points (-ray) (q-p)) (e : Points (-ray) (r-q))
    (t : s < det (q-p) (r-q)) (f : 1/100 ≤ det (r-q) (L s-r)) :
    SoundFront s own (middle s (R s) p false ++ tip s p q r true ++ middle s r (L s) false) := by
  obtain ⟨u,v⟩ := lateral pos sm a
  have w := returning pos sm b
  obtain ⟨x,h,_,path⟩ := rising_lateral pos sm own u v ((u.up (.inl rfl)).divided pos sm false)
  obtain ⟨tiny,k,_,_,_,_,_⟩ := grade_range pos sm
  obtain ⟨_,l,_,_,_,hl,left⟩ := (d.up (.inr rfl)).fine (t := 1-delta s) pos sm (by linarith) (by linarith)
  obtain ⟨m,n,_,hn,hm,_,mid⟩ := (e.up (.inr rfl)).fine (t := delta s) pos sm tiny (by linarith)
  obtain ⟨z,_,hz,_,right⟩ := (w.up (.inr rfl)).divided pos sm false
  have join := good_angle d.1 e.1 hl hm (by linarith) (by linarith)
  have down := (left.join mid join).join right (joins e.1 w.1 hn hz f)
  simpa [tip,before,after,delta,List.append_assoc] using close_front own path down

theorem tether_strict (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) :
    SoundFront s own (front s .tether) := by
  obtain ⟨l,r⟩ := chain_dir pos sm
  have lo := sq_nonneg s
  have hi : s^2 ≤ s := by nlinarith
  simp only [front]
  apply tether_rise pos sm
  all_goals
    simp only [RightTip,LeftTip,Points,Broad,abs_le,ray,L,leftEnd,det,dot2,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
    repeat' apply And.intro
    all_goals linarith

theorem station_strict (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) (ok : f.admissible) :
    Trail (StrictSide (corners (station s own f))) (station s own f) (leftEnd s .station) := by
  have proof : SoundFront s own (front s f) := by
    cases f with
    | test h m => exact test_strict pos sm own ok
    | jaw u v => exact jaw_strict pos sm own u v
    | tether => exact tether_strict pos sm own
  simpa only [station,SoundFront,stationRear,L,R,List.append_assoc,List.cons_append,
    List.nil_append] using proof

def orient (swap : Bool) : Pattern own → Prop
  | .tile _ _ _ _ => True
  | .special g => g.orientation swap

def initial (s : ℝ) : Pattern own → V2
  | .tile _ _ _ _ => lead s own
  | .special _ => L s

theorem geometry (pos : 0 < s) (sm : s ≤ 1/10000) (a : Pattern own) (swap : Bool)
    (ok : a.admissible) (dir : orient swap a) :
    (vertices s a).length ≤ 18 ∧ ExceedsWidth (face s a) 3 ∧
      (vertices s a).head? = some (initial s a) ∧
      Trail (StrictSide (face s a)) (vertices s a) (initial s a) ∧
      Trail (Projected swap) (vertices s a) (initial s a) := by
  refine ⟨bound s a,width pos sm ok,?_⟩
  cases a with
  | tile b c d valid =>
    have e := ordinary_strict pos sm (attached own) b c d
    have k := (ordinary_short pos sm (attached own) b c d).weaken
      (fun _ _ h => h.projected swap)
    rw [show (attached own).owns = own by cases own <;> rfl] at e k
    exact ⟨by cases own <;> rfl,e,k⟩
  | special g => exact ⟨rfl,station_strict (f := g) pos sm own ok,
      station_projected (f := g) pos sm own ok dir⟩

end VertexDecision.Lock.Plate
