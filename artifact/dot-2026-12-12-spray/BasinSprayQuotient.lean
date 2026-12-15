import BasinSprayCredits
import BasinGrowth

/-!
# A six-column discovery estimate without finite support

For any physical translation the fresh gain K now satisfies
6M ≤ K + 4 min(9,M) C. Here M is the maximum drift component in
absolute value, and C counts first-black phases, not black reads.
-/
namespace LangtonsAnt.Basin.Spray
open Ripple.Fibre

variable {s : State} {P T K r : Nat} {X Z c : Int} {v : Point}

theorem erased_label (h : HighwayFrom s 0 P v) (hp : 0<P)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X)
    (hh : First s (X+9) r) (ht : ¬Taint s X r) (hz : X≤Z)
    (y : Int) (hy : Hit (Erased s X) r Z y) :
    phaseLabel v (Z,y)∈labels s P v := by
  obtain ⟨i,hi,hp'⟩ := hy
  apply first_at h hp (N:=r) (fun j hj => Int.lt_of_lt_of_le (hg j hj) hz)
  exact ⟨i,hi,(unchanged hh ht i (by omega)).trans hp'⟩

theorem dichotomy (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hc : 0≤c) (hc' : c<v.1) :
    (2≤bill (labels s P v) c ∧ 1≤bill (coupons (stains s P v) v) c) ∨
    ∃ X r, X%v.1=c ∧ s.pos.1<X ∧ X+9≤(run (Erased s X) r).pos.1 ∧
      ∀ Z, X≤Z → ∀ y, Hit (Erased s X) r Z y → phaseLabel v (Z,y)∈labels s P v := by
  obtain ⟨X,hx,hm⟩ := select (s.pos.1+1+(2*P*P:Nat)) hv hc hc'
  let n := (X+9-s.pos.1).toNat
  have hs : s.pos.1<X := by omega
  have he : X+9≤(run s (P*n)).pos.1 := by
    have := step_bound h hv n
    unfold n at *
    omega
  have hg (i : Nat) (hi : i<2*P*P) : (run s i).pos.1<X := by
    have := prefix_bound s i
    omega
  obtain ⟨r,_,hh⟩ := crossing (by omega : s.pos.1<X+9) he
  by_cases ht : Taint s X r
  · left
    rw [←hm]
    exact ⟨encode hv (fun _ hy => first_at h hp hg hy) (two_cells hs he),
      spoiled h hp hv hg ht⟩
  · right
    exact ⟨X,r,hm,hs,untouched_end hh ht,fun _ => erased_label h hp hg hh ht⟩

theorem unrestricted_east (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1) :
    6*v.1.natAbs≤(rankZeroReps P (readColor s)).length+
      4*width v*(dark P (readColor s)).length := by
  rw [←charged_size]
  apply accumulate 0
  intro c hc hc'
  rw [charged_bill]
  rcases dichotomy h hp hv hc (by omega) with ha|⟨X,r,hm,hs,he,hl⟩
  · omega
  · have hw : (Erased s X).pos.1<X := hs
    have hq := encode hv (hl X (Int.le_refl _)) (six hw (clean s X) he)
    rw [hm] at hq
    omega

theorem orient (h : HighwayFrom s T P v) (hp : 0<P) (a z : Nat)
    (bound : ∀ {u : State} {w : Point}, HighwayFrom u 0 P w → 0<P → 0<w.1 →
      a*w.1.natAbs≤(rankZeroReps P (readColor u)).length+
        z*width w*(dark P (readColor u)).length) :
    a*peak v≤(rankZeroReps P (readColor (run s T))).length+
      z*min 9 (peak v)*(dark P (readColor (run s T))).length := by
  obtain ⟨r,hr⟩ := align v
  by_cases hzero : peak v=0
  · simp [hzero]
  have hh := bound ((onset h).rotate r) hp (by omega)
  rw [width,hr,show readColor (rotateState r (run s T))=readColor (run s T) from
    funext (rotate_readColor r (run s T))] at hh
  simpa using hh

theorem unrestricted (h : HighwayFrom s T P v) (hp : 0<P) :
    6*peak v≤(rankZeroReps P (readColor (run s T))).length+
      4*min 9 (peak v)*(dark P (readColor (run s T))).length :=
  orient h hp 6 4 unrestricted_east

theorem floor (h : HighwayFrom s T P v) (hp : 0<P) (hg : Grows (volume s) P K) :
    6*peak v≤K+4*min 9 (peak v)*(dark P (readColor (run s T))).length := by
  rw [←(occupied h hp).mp hg]
  exact unrestricted h hp

end LangtonsAnt.Basin.Spray
