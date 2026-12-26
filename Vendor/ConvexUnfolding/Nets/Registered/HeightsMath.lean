module

public import ConvexUnfolding.Nets.Registered.Tools
public import ConvexUnfolding.Polyhedron.Source.SourceConstructor

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Closed form of the source samples `SourceConstructor.sourceHeights`

Module `ConvexUnfolding.Nets.Registered.HeightsMath`.

Pure mathematics (no registered programs), the basis of the registered `sourceHeights`
(`ConvexUnfolding.Nets.Registered.Heights`). Notation: `N = |ws|`, `K = 10^6·T·2^L·N` (`Kc`), `Y_i = literalSourceY N T L i`.

* `Y_eq`: `Y_i = centerY·(K − i)/K` (`N, T > 0`).
* `targets_closed`: the backward pass `targets nu T (weightedSources T L ws)` has
  `wanted_i = nu·S_i/(T·(K − i))` with the integer suffix sums
  `S_i = Σ_{j ≥ i} (K − j)·w_j` (`Sfrom`). This uses `Y_{i+1}/Y_i = (K−i−1)/(K−i)`.
* `rounded_closed`: `roundedInputs` gives `(Y_i, ρ_i)` with
  `ρ_i = floorSqrt (factor (prevY i) Y_i · wanted_i) bits` (`rhoAt`), where `prevY 0 = rootY`
  and `prevY (i+1) = Y_i`.
* **`sourceHeights_closed`**: for `N, T > 0` and every `bits`,
  `sourceHeights T L ws bits = (range N).map (fun i => (Y_i, (K − i)·G (i+1)))`, where
  `G m = Σ_{j < m} ρ_j/(K − j)`. This is proved by induction along the literal `heightStep`
  recurrence.

No hypothesis beyond `0 < N`, `0 < T`; nothing about ordering or positivity of the reliefs is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3.HM

open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.SourcePlacement (centerY rootY literalSourceY epsilon fixed_center_bounds)
open ConvexUnfolding.SectionC.SourcePlacementInputs (nu indexedSources weightedSources)
open ConvexUnfolding.SectionC.SourceTargets (Target Weighted requested targets roundedInput
  roundedInputs mass)
open ConvexUnfolding.SectionC.SourceHeightCompiler (heightStep heightSamples factor Input)
open ConvexUnfolding.SectionC.SourceReferenceGradients (Sample)
open ConvexUnfolding.SectionC.SourceRounding (floorSqrt)

/-- `K = 10^6·T·2^L·N`. -/
def Kc (N T L : Nat) : Nat := 1000000*T*2^L*N

theorem natCast_sub' (K i : Nat) (h : i≤K) : (((K-i : Nat)) : Rat)=(K:Rat)-(i:Rat) := by
  obtain ⟨m,rfl⟩ : ∃m, K=i+m := ⟨K-i,by omega⟩
  rw [show i+m-i=m by omega]
  push_cast
  grind

theorem N_le_K (N T L : Nat) (hT : 0<T) : N≤Kc N T L := by
  unfold Kc
  have h1 : 1≤1000000*T*2^L := by
    have := Nat.two_pow_pos L
    have : 1≤1000000*T := by omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L))
  calc N=1*N := (Nat.one_mul N).symm
    _≤1000000*T*2^L*N := Nat.mul_le_mul_right N h1

theorem centerY_ne : centerY≠0 := by
  have := fixed_center_bounds.1
  intro h; rw [h] at this; exact absurd this (by decide)

theorem Y_eq (N T L i : Nat) (hN : 0<N) (hT : 0<T) :
    literalSourceY N T L i=centerY*(((Kc N T L : Rat)-(i:Rat))/(Kc N T L : Rat)) := by
  unfold literalSourceY epsilon Kc
  have hT' : (T:Rat)≠0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hT)
  have hN' : (N:Rat)≠0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have h2 : ((2:Rat)^L)≠0 := by
    have : ((2^L : Nat) : Rat)≠0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos L))
    push_cast at this; exact this
  push_cast
  grind

theorem K_sub_ne (N T L i : Nat) (hT : 0<T) (hi : i<N) : (Kc N T L : Rat)-(i:Rat)≠0 := by
  have h := N_le_K N T L hT
  have : ((i:Nat):Rat)<((Kc N T L:Nat):Rat) := by exact_mod_cast (show i<Kc N T L by omega)
  intro he
  have : (Kc N T L : Rat)=(i:Rat) := by grind
  grind

theorem K_ne (N T L : Nat) (hN : 0<N) (hT : 0<T) : (Kc N T L : Rat)≠0 := by
  have h := N_le_K N T L hT
  exact_mod_cast (show Kc N T L≠0 by omega)

/-! ## The backward pass -/

/-- `S_i = Σ_{j ≥ i} (K − j)·w_j` along the list. -/
def Sfrom (K : Nat) : Nat → List Nat → Nat
  | _,[] => 0
  | i,w::ws => (K-i)*w+Sfrom K (i+1) ws

/-- Closed-form wanted value at position `i` with remaining weights `ws`. -/
def wantedAt (N T L : Nat) (i : Nat) (ws : List Nat) : Rat :=
  nu*(Sfrom (Kc N T L) i ws : Rat)/((T:Rat)*((Kc N T L : Rat)-(i:Rat)))

def closedT (N T L : Nat) : Nat → List Nat → List Target
  | _,[] => []
  | i,w::ws => ⟨⟨literalSourceY N T L i,w⟩,wantedAt N T L i (w::ws)⟩::closedT N T L (i+1) ws

theorem requested_step (nu w S c Kq a b T : Rat) (hc : c≠0) (hK : Kq≠0) (ha : a≠0) (hb : b≠0) (hT : T≠0) :
    nu*(w/T)+((c*(b/Kq))/(c*(a/Kq)))*(nu*S/(T*b))=nu*(a*w+S)/(T*a) := by
  grind

theorem targets_closed (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    ∀(ws : List Nat) (i : Nat), i+ws.length≤N →
      targets nu T (indexedSources N T L i ws)=closedT N T L i ws := by
  intro ws
  induction ws with
  | nil => intro i _; rfl
  | cons w ws ih =>
    intro i hi
    have hiN : i<N := by simp at hi; omega
    have hKi := N_le_K N T L hT
    have ih' := ih (i+1) (by simp at hi; omega)
    show (⟨⟨literalSourceY N T L i,w⟩,requested nu T ⟨literalSourceY N T L i,w⟩
      (targets nu T (indexedSources N T L (i+1) ws))⟩ :: targets nu T (indexedSources N T L (i+1) ws))=_
    rw [ih']
    show _=(⟨⟨literalSourceY N T L i,w⟩,wantedAt N T L i (w::ws)⟩::closedT N T L (i+1) ws)
    congr 2
    have ha := K_sub_ne N T L i hT hiN
    have hT' : (T:Rat)≠0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hT)
    cases ws with
    | nil =>
      simp only [requested,mass,wantedAt,Sfrom,closedT]
      rw [show (((Kc N T L-i)*w+0 : Nat) : Rat)=((Kc N T L : Rat)-(i:Rat))*(w:Rat) by
        rw [Nat.add_zero]; push_cast; rw [natCast_sub' _ _ (by omega)]]
      grind
    | cons w' ws' =>
      have hb := K_sub_ne N T L (i+1) hT (by simp at hi; omega)
      simp only [requested,mass,closedT,wantedAt]
      rw [Y_eq N T L i hN hT,Y_eq N T L (i+1) hN hT]
      have hs : (Sfrom (Kc N T L) i (w::w'::ws') : Rat)=
          ((Kc N T L : Rat)-(i:Rat))*(w:Rat)+(Sfrom (Kc N T L) (i+1) (w'::ws') : Rat) := by
        show (((Kc N T L-i)*w+Sfrom (Kc N T L) (i+1) (w'::ws') : Nat) : Rat)=_
        push_cast; rw [natCast_sub' _ _ (by omega)]
      rw [hs]
      exact requested_step nu w _ centerY _ _ _ T centerY_ne (K_ne N T L hN hT) ha hb hT'

/-! ## Rounded inputs -/

def prevY (N T L : Nat) : Nat → Rat
  | 0 => rootY
  | i+1 => literalSourceY N T L i

/-- `ρ_i = floorSqrt (factor (prevY i) Y_i · wanted_i) bits`. -/
def rhoAt (N T L bits : Nat) (wsAll : List Nat) (i : Nat) : Rat :=
  floorSqrt (factor (prevY N T L i) (literalSourceY N T L i)*wantedAt N T L i (wsAll.drop i)) bits

theorem drop_succ_of_eq {α : Type} (l : List α) (i : Nat) (a : α) (r : List α) (h : l.drop i=a::r) :
    l.drop (i+1)=r := by
  rw [← List.drop_drop,h]; rfl

theorem rounded_closed (N T L bits : Nat) (wsAll : List Nat) :
    ∀(ws : List Nat) (i : Nat), ws=wsAll.drop i →
      roundedInputs (prevY N T L i) bits (closedT N T L i ws)=
        (List.range ws.length).map (fun j => (literalSourceY N T L (i+j),rhoAt N T L bits wsAll (i+j))) := by
  intro ws
  induction ws with
  | nil => intro i _; rfl
  | cons w ws ih =>
    intro i hws
    have hd := drop_succ_of_eq wsAll i w ws hws.symm
    have ih' := ih (i+1) hd.symm
    show roundedInput (prevY N T L i) bits ⟨⟨literalSourceY N T L i,w⟩,wantedAt N T L i (w::ws)⟩::
      roundedInputs (prevY N T L (i+1)) bits (closedT N T L (i+1) ws)=_
    rw [ih',List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    · simp only [roundedInput,rhoAt,Nat.add_zero]
      rw [← hws]
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp,show i+(j+1)=i+1+j by omega]

/-! ## Heights -/

/-- `G m = Σ_{j < m} ρ_j/(K − j)`. -/
def Gs (N T L bits : Nat) (wsAll : List Nat) (m : Nat) : Rat :=
  ((List.range m).map (fun j => rhoAt N T L bits wsAll j/((Kc N T L : Rat)-(j:Rat)))).sum

theorem Gs_succ (N T L bits : Nat) (wsAll : List Nat) (m : Nat) :
    Gs N T L bits wsAll (m+1)=Gs N T L bits wsAll m+rhoAt N T L bits wsAll m/((Kc N T L : Rat)-(m:Rat)) := by
  simp [Gs,List.range_succ,List.sum_append,Rat.add_zero]

theorem Gs_zero (N T L bits : Nat) (wsAll : List Nat) : Gs N T L bits wsAll 0=0 := rfl

theorem height_step0 (Y0 rho Kq : Rat) (hK : Kq≠0) : (Y0/rootY)*((Kq-0+1)*0)+rho=(Kq-0)*(0+rho/(Kq-0)) := by
  grind

theorem height_step (a G rho c Kq : Rat) (ha : a≠0) (hb : a+1≠0) (hc : c≠0) (hK : Kq≠0) :
    ((c*(a/Kq))/(c*((a+1)/Kq)))*((a+1)*G)+rho=a*(G+rho/a) := by
  grind

/-- The closed-form height `(K − m)·G (m+1)`. -/
def hval (N T L bits : Nat) (wsAll : List Nat) (m : Nat) : Rat :=
  ((Kc N T L : Rat)-(m:Rat))*Gs N T L bits wsAll (m+1)

theorem heights_closed (N T L bits : Nat) (wsAll : List Nat) (hN : 0<N) (hT : 0<T) :
    ∀(ws : List Nat) (i : Nat), i+ws.length≤N → ∀pH : Rat, pH=((Kc N T L : Rat)-(i:Rat)+1)*Gs N T L bits wsAll i →
      heightSamples (prevY N T L i,pH)
        ((List.range ws.length).map (fun j => (literalSourceY N T L (i+j),rhoAt N T L bits wsAll (i+j))))=
      (List.range ws.length).map (fun j => (literalSourceY N T L (i+j),hval N T L bits wsAll (i+j))) := by
  intro ws
  induction ws with
  | nil => intro i _ pH _; rfl
  | cons w ws ih =>
    intro i hi pH hpH
    have hiN : i<N := by simp at hi; omega
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_cons,List.map_map,List.map_map]
    have hstep : heightStep (prevY N T L i,pH) (literalSourceY N T L (i+0),rhoAt N T L bits wsAll (i+0))=
        (literalSourceY N T L (i+0),hval N T L bits wsAll (i+0)) := by
      simp only [heightStep,Nat.add_zero,hval]
      congr 1
      rw [Gs_succ,hpH]
      have ha := K_sub_ne N T L i hT hiN
      cases i with
      | zero =>
        simp only [prevY,Gs_zero]
        have := height_step0 (literalSourceY N T L 0) (rhoAt N T L bits wsAll 0) _ (K_ne N T L hN hT)
        push_cast at this ⊢
        exact this
      | succ i' =>
        simp only [prevY]
        rw [Y_eq N T L (i'+1) hN hT,Y_eq N T L i' hN hT]
        have e : (Kc N T L : Rat)-((i'+1 : Nat) : Rat)+1=(Kc N T L : Rat)-(i':Rat) := by push_cast; grind
        rw [e]
        have e2 : (Kc N T L : Rat)-(i':Rat)=((Kc N T L : Rat)-((i'+1 : Nat):Rat))+1 := by push_cast; grind
        rw [e2]
        exact height_step _ _ _ centerY _ ha (by rw [← e2]; exact K_sub_ne N T L i' hT (by omega))
          centerY_ne (K_ne N T L hN hT)
    show heightStep (prevY N T L i,pH) (literalSourceY N T L (i+0),rhoAt N T L bits wsAll (i+0))::
      heightSamples (heightStep (prevY N T L i,pH) (literalSourceY N T L (i+0),rhoAt N T L bits wsAll (i+0)))
        (List.map ((fun j => (literalSourceY N T L (i+j),rhoAt N T L bits wsAll (i+j)))∘Nat.succ)
          (List.range ws.length))=_
    rw [hstep]
    have eL : List.map ((fun j => (literalSourceY N T L (i+j),rhoAt N T L bits wsAll (i+j)))∘Nat.succ)
        (List.range ws.length)=
        List.map (fun j => (literalSourceY N T L (i+1+j),rhoAt N T L bits wsAll (i+1+j))) (List.range ws.length) := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp,show i+(j+1)=i+1+j by omega]
    have hv : hval N T L bits wsAll (i+0)=((Kc N T L : Rat)-((i+1:Nat):Rat)+1)*Gs N T L bits wsAll (i+1) := by
      simp only [hval,Nat.add_zero]; push_cast; grind
    have e3 : literalSourceY N T L (i+0)=prevY N T L (i+1) := rfl
    rw [eL,e3,hv,ih (i+1) (by simp at hi; omega) _ rfl]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp,show i+(j+1)=i+1+j by omega]

/-- **Closed form of the source samples.** -/
theorem sourceHeights_closed (T L bits : Nat) (ws : List Nat) (hN : 0<ws.length) (hT : 0<T) :
    SourceConstructor.sourceHeights T L ws bits=(List.range ws.length).map (fun i =>
      (literalSourceY ws.length T L i,hval ws.length T L bits ws i)) := by
  have h1 : SourceConstructor.sourceHeights T L ws bits=heightSamples (rootY,0)
      (roundedInputs rootY bits (targets nu T (indexedSources ws.length T L 0 ws))) := rfl
  rw [h1,targets_closed ws.length T L hN hT ws 0 (by omega)]
  have h2 := rounded_closed ws.length T L bits ws ws 0 rfl
  simp only [prevY,Nat.zero_add] at h2
  rw [h2]
  have h3 := heights_closed ws.length T L bits ws hN hT ws 0 (by omega) 0 (by simp [Gs_zero])
  simp only [prevY,Nat.zero_add] at h3
  rw [h3]

end ConvexUnfolding.SectionI.Reg3.HM
