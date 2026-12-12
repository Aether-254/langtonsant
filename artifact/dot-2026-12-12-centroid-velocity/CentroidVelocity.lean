import MomentEscape
import AsymptoticVelocity
import BoardTraceInduced

namespace LangtonsAnt.BlackMoment

open FinitePassage DiagonalStrip

def CentroidVelocity (s : FiniteState) (f : Point → Int) (v : Point) (p : Nat) : Prop :=
  ∀ D : Nat, ∃ U : Nat, ∀ n≥U,
    D*(2*(p:Int)*moment s f n - count s n*((n:Int)*f v)).natAbs ≤
      n*(s.run n).black.length

private theorem blend (p M L z q : Int) :
    2*p*M-L*q = p*(2*M-L*z)+L*(p*z-q) := by
  simp only [Int.mul_sub,Int.mul_left_comm,Int.mul_comm]
  omega

theorem periodic_centroid_velocity {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) (hp : 0<P)
    {f : Point → Int} (hf : ∀ p q : Point, f (addPoint p q)=f p+f q)
    (hfb : ∀ p, (f p).natAbs≤driftL1 p)
    (hres : ∀ n, f (residual s.toState v P n) = (P:Int)*f (run s.toState n).pos-(n:Int)*f v) :
    CentroidVelocity s f v P := by
  intro D
  obtain ⟨C,hC⟩ := centroid_half_head hd h hp hf
  obtain ⟨U,hU⟩ := (periodic_asymptoticVelocity hp h).2 (2*D)
  refine ⟨U+(T+P)+2*D*P*C,fun n hn => ?_⟩
  let e := centerError s f n
  let r := f (residual s.toState v P n)
  let L := (s.run n).black.length
  have hexpr : 2*(P:Int)*moment s f n - count s n*((n:Int)*f v) = (P:Int)*e+(L:Int)*r := by
    rw [show r = (P:Int)*f (run s.toState n).pos-(n:Int)*f v from hres n]
    change _ = (P:Int)*(2*moment s f n-(L:Int)*f (run s.toState n).pos)+_
    exact blend _ _ _ _ _
  have hE : e.natAbs≤C*L := hC n (by omega)
  have hR : (2*D)*r.natAbs≤n := Nat.le_trans
    (Nat.mul_le_mul_left (2*D) (hfb _)) (hU n (by omega))
  have a : 2*(D*P*e.natAbs) ≤ n*L := by
    calc
      _ = (2*D*P)*e.natAbs := by simp only [Nat.mul_assoc]
      _ ≤ (2*D*P)*(C*L) := Nat.mul_le_mul_left _ hE
      _ = (2*D*P*C)*L := by simp only [Nat.mul_assoc]
      _ ≤ n*L := Nat.mul_le_mul_right _ (by omega)
  have b : 2*(D*L*r.natAbs) ≤ n*L := by
    calc
      _ = ((2*D)*r.natAbs)*L := by ac_rfl
      _ ≤ n*L := Nat.mul_le_mul_right _ hR
  have habs : ((P:Int)*e+(L:Int)*r).natAbs≤P*e.natAbs+L*r.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_add_le ((P:Int)*e) ((L:Int)*r)
  have hs := Nat.mul_le_mul_left D habs
  have hs' : D*((P:Int)*e+(L:Int)*r).natAbs ≤ D*P*e.natAbs+D*L*r.natAbs := by
    simpa only [Nat.mul_add,Nat.mul_assoc] using hs
  rw [hexpr]
  change D*((P:Int)*e+(L:Int)*r).natAbs ≤ n*L
  omega

theorem nonperiodic_centroid_velocity (s : FiniteState)
    {f : Point → Int} (hf : ∀ p, (f p).natAbs≤driftL1 p) (h0 : f (0,0)=0)
    (h : ¬PeriodicTail s.toState) : CentroidVelocity s f (0,0) 1 := by
  intro D
  obtain ⟨U,hU⟩ := mean_sublinear_of_nonperiodic s f hf h (2*D)
  refine ⟨U,fun n hn => ?_⟩
  have hi := hU n hn
  simp only [h0,Int.mul_zero,Int.sub_zero,Int.natAbs_mul]
  exact (by simpa [Nat.mul_assoc,Nat.mul_left_comm] using hi)

def coord (vertical : Bool) (p : Point) : Int := if vertical then p.2 else p.1

/-- Both the head and the black-cell centroid have compatible
rational limiting directions: the centroid velocity is half the head
velocity. With zero head velocity, the centroid velocity is also zero.
The integer inequality is division-free even when a board is empty. -/
theorem centroid_velocity_exists (s : FiniteState) (hd : s.black.Nodup) :
    ∃ v : Point, ∃ p : Nat, asymptoticVelocity s.toState v p ∧
      ∀ b : Bool, CentroidVelocity s (coord b) v p := by
  have hfb (b : Bool) (p : Point) : (coord b p).natAbs≤driftL1 p := by
    cases b <;> simp [coord,driftL1]
  by_cases h : PeriodicTail s.toState
  · obtain ⟨T,P,v,hp,h⟩ := h
    exact ⟨v,P,periodic_asymptoticVelocity hp h,fun b => periodic_centroid_velocity hd h hp
      (fun p q => by cases b <;> rfl) (hfb b) (fun n => by cases b <;> rfl)⟩
  · exact ⟨(0,0),1,(zero_velocity_iff_nonperiodic s.finiteSupport).2 h,fun b =>
      nonperiodic_centroid_velocity s (hfb b) (by cases b <;> rfl) h⟩

#print axioms periodic_centroid_velocity
#print axioms nonperiodic_centroid_velocity
#print axioms centroid_velocity_exists

private theorem is_empty_board (s : FiniteState) (n : Nat) (h : (s.run n).black.length=0) :
    (run s.toState n).board = fun _ => false := by
  have he : (s.run n).black=[] := List.length_eq_zero_iff.1 h
  rw [← FiniteState.toState_run]
  funext p
  simp [FiniteState.toState,he]

private theorem positive_population (s : FiniteState) :
    ∃ U, ∀ n≥U, 0<(s.run n).black.length := by
  by_cases h : ∃ n, (s.run n).black.length=0
  · obtain ⟨t,ht⟩ := h
    refine ⟨t+1,fun n hn => ?_⟩
    by_cases he : (s.run n).black.length=0
    · have hc := BoardTrace.board_injective s.toState ((is_empty_board s n he).trans (is_empty_board s t ht).symm)
      omega
    · omega
  · exact ⟨0,fun n _ => by have he : (s.run n).black.length ≠ 0 := fun he => h ⟨n,he⟩; omega⟩

private theorem compare_centroid (p q K : Nat) (a b m : Int) (hK : 0<K)
    (ha : (p+q+1)*(2*(p:Int)*m-(K:Int)*a).natAbs≤K)
    (hb : (p+q+1)*(2*(q:Int)*m-(K:Int)*b).natAbs≤K) :
    (q:Int)*a=(p:Int)*b := by
  let c := (q:Int)*a-(p:Int)*b
  let u := 2*(p:Int)*m-(K:Int)*a
  let v := 2*(q:Int)*m-(K:Int)*b
  have he : (K:Int)*c = (p:Int)*v-(q:Int)*u := by
    dsimp [c,u,v]
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_left_comm,Int.mul_comm]
    simp only [Int.mul_assoc]
    omega
  have hdist : K*c.natAbs≤p*v.natAbs+q*u.natAbs := by
    have h := Int.natAbs_sub_le ((p:Int)*v) ((q:Int)*u)
    rw [← he] at h
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h
  let D := p+q+1
  have hsum : D*(p*v.natAbs+q*u.natAbs)≤(p+q)*K := by
    calc
      _ = p*(D*v.natAbs)+q*(D*u.natAbs) := by
        rw [Nat.mul_add,Nat.mul_left_comm D p,Nat.mul_left_comm D q]
      _ ≤ p*K+q*K := Nat.add_le_add (Nat.mul_le_mul_left p hb) (Nat.mul_le_mul_left q ha)
      _ = _ := (Nat.add_mul p q K).symm
  have hres := Nat.le_trans (Nat.mul_le_mul_left D hdist) hsum
  rw [Nat.mul_left_comm D K,Nat.mul_comm (p+q) K] at hres
  have hcan := Nat.le_of_mul_le_mul_left hres hK
  have hz : c.natAbs=0 := by
    by_cases he : c.natAbs=0
    · exact he
    · have h' := Nat.mul_le_mul_left D (show 1≤c.natAbs by omega)
      dsimp [D] at *
      omega
  exact Int.sub_eq_zero.mp (by simpa [Int.natAbs_eq_zero] using hz)

theorem centroid_coordinate_unique {s : FiniteState} {f : Point → Int} {v w : Point} {p q : Nat}
    (h : CentroidVelocity s f v p) (g : CentroidVelocity s f w q) :
    (q:Int)*f v=(p:Int)*f w := by
  obtain ⟨U,hU⟩ := h (p+q+1)
  obtain ⟨V,hV⟩ := g (p+q+1)
  obtain ⟨W,hW⟩ := positive_population s
  let n := U+V+W+1
  let L := (s.run n).black.length
  have hL : 0<L := hW n (by dsimp [n]; omega)
  have hn : 0<n := by dsimp [n]; omega
  have hh := hU n (by dsimp [n]; omega)
  have hg := hV n (by dsimp [n]; omega)
  apply compare_centroid p q (n*L) (f v) (f w) (moment s f n) (Nat.mul_pos hn hL)
  · simpa only [L,count,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using hh
  · simpa only [L,count,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using hg

theorem centroid_velocity_unique {s : FiniteState} {v w : Point} {p q : Nat}
    (h : ∀ b : Bool, CentroidVelocity s (coord b) v p)
    (g : ∀ b : Bool, CentroidVelocity s (coord b) w q) :
    scalePoint v (q:Int)=scalePoint w (p:Int) := by
  apply Prod.ext
  · exact centroid_coordinate_unique (h false) (g false)
  · exact centroid_coordinate_unique (h true) (g true)

#print axioms centroid_coordinate_unique
#print axioms centroid_velocity_unique

end LangtonsAnt.BlackMoment
