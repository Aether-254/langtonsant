import PulseOverlap
import PeriodicGrowthResidue

/-!
# A spare bit from positive growth

The unrestricted overlap threshold is sharp, but a first word
from a finite-support highway has fewer than half its reads black.
This extra fact rules out a discrepancy one bit earlier.

Suppose the (even,odd) black counts in two respective blocks of
lengths 2p,2q are (e,o) and (f,g). Agreement for 2p+2q−4 bits
makes q e−p f and q o−p g lie in [−1,1]. Their sum must be
even. A nonzero discrepancy would supply a Bézout identity. If the
signs oppose, p divides e+o; if they agree, p divides e−o. Both
are impossible by the strict upper bound on e+o and heading parity.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse.Lock

variable {p q e o f g j : Nat}

def UnitGap (p q e f : Nat) : Prop := q*e=p*f+1 ∨ p*f=q*e+1

theorem cancel (h : UnitGap p q e f) (hd : p∣q*j) : p∣j := by
  have ha : p∣q*e*j := by
    rw [Nat.mul_right_comm]
    exact Nat.dvd_mul_right_of_dvd hd _
  have hb : p∣p*f*j := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
  rcases h with h|h
  · rw [h,Nat.add_mul,Nat.one_mul] at ha
    exact (Nat.dvd_add_iff_right hb).mpr ha
  · rw [h,Nat.add_mul,Nat.one_mul] at hb
    exact (Nat.dvd_add_iff_right ha).mpr hb

theorem vanish (h : UnitGap p q e f) (hd : p∣q*j) (hj : j<p) : j=0 := by
  by_cases h' : 0<j
  · have := Nat.le_of_dvd h' (cancel h hd)
    omega
  · omega

private theorem vanish_diff (h : UnitGap p q e f)
    (hδ : q*e+p*g=p*f+q*o) (hp : e+o<p) : e=o := by
  have h₁ : p∣q*(e-o) := by
    rw [Nat.mul_sub,show q*e-q*o=p*f-p*g by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have h₂ : p∣q*(o-e) := by
    rw [Nat.mul_sub,show q*o-q*e=p*g-p*f by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have := vanish h h₁ (by omega)
  have := vanish h h₂ (by omega)
  omega

theorem clear (hl : 2≤p) (hp : e+o<p)
    (hx : (e+o)%2=p%2) (hy : (f+g)%2=q%2)
    (he : q*e≤p*f+1 ∧ p*f≤q*e+1) (ho : q*o≤p*g+1 ∧ p*g≤q*o+1) :
    q*e=p*f := by
  have hpar : (q*e+q*o)%2=(p*f+p*g)%2 := by
    rw [←Nat.mul_add,←Nat.mul_add,Nat.mul_mod q _ 2,Nat.mul_mod p _ 2,
      hx,hy,Nat.mul_comm (q%2)]
  apply Classical.byContradiction
  intro hn
  have hu : UnitGap p q e f := by unfold UnitGap;omega
  have hδ : q*e+q*o=p*f+p*g ∨ q*e+p*g=p*f+q*o := by omega
  rcases hδ with h|h
  · have hd : p∣q*(e+o) := by
      rw [Nat.mul_add,h,←Nat.mul_add]
      exact Nat.dvd_mul_right _ _
    have := vanish hu hd hp
    rw [show e=0 by omega,Nat.mul_zero] at hn he
    have hlt := Nat.le_of_dvd (by omega : 0<p*f) (Nat.dvd_mul_right p f)
    omega
  · have ha := vanish_diff hu h hp
    have hb : f=g := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<p)
      rw [ha] at h
      omega
    have h₁ : q*e%2=0 := by
      rw [Nat.mul_mod,show q%2=0 by omega,Nat.zero_mul] <;> rfl
    have h₂ : p*f%2=0 := by
      rw [Nat.mul_mod,show p%2=0 by omega,Nat.zero_mul] <;> rfl
    omega

#print axioms cancel
#print axioms vanish
#print axioms clear
end LangtonsAnt.Oblique.Clock.Pulse.Lock

/-!
# Measuring even and odd columns separately

Mask the other column to zero. Observing all but one even
window start yields a signed equation for the corresponding
black count. The boundary term is a single bit difference.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse.Lock

def mask (d : Nat) (x : Tape) : Tape := fun i => if i%2=d then x i else 0

variable {x y : Tape} {i d n p q : Nat}

theorem columns (x : Tape) (n : Nat) :
    win (mask 0 x) 0 n+win (mask 1 x) 0 n=win x 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [one,one,one,Nat.zero_add]
    have h : n%2=0 ∨ n%2=1 := by omega
    have hw : mask 0 x n+mask 1 x n=x n := by
      rcases h with h|h <;> simp [mask,h]
    omega

theorem masked (hp : Repeats x (2*p)) (d : Nat) : Repeats (mask d x) (2*p) := by
  intro i
  unfold mask
  rw [hp,show (i+2*p)%2=i%2 by omega]

theorem paired (x : Tape) (i d : Nat) (hi : i%2=0) (hd : d≤1) :
    mask d x i+mask d x (i+1)=x (i+d) := by
  have h : d=0 ∨ d=1 := by omega
  rcases h with rfl|rfl <;> simp [mask,hi,show (i+1)%2=1 by omega]

theorem weight (hp : Repeats x (2*p)) (hq : Repeats y (2*q))
    (he : Matches x y n) (hn : 2*p+2*q≤n+4) (hl : 2≤p) (d : Nat) (hd : d≤1) :
    q*win (mask d x) 0 (2*p)+x (2*p-4+d) =
      p*win (mask d y) 0 (2*q)+x (2*p-4+2*q+d) := by
  have hm : Matches (mask d x) (mask d y) n := by
    intro i hi
    unfold mask
    rw [he _ hi]
  have hw := stair (mask d x) 0 q (p-1)
  rw [Nat.sub_add_cancel (by omega : 1≤p),weave (masked hp d)] at hw
  have hs : stripe (mask d x) 0 q (p-1)=(p-1)*win (mask d y) 0 (2*q) :=
    constant (fun i hi => share (masked hq d) hm (by omega : 0+2*i+2*q≤n))
  rw [hs,show 0+2*(p-1)=2*p-4+1+1 by omega] at hw
  have ht := slide (mask d x) (2*p-4) (2*q)
  have hu := slide (mask d x) (2*p-4+1) (2*q)
  rw [share (masked hq d) hm (by omega : 2*p-4+2*q≤n)] at ht
  rw [show 2*p-4+1+2*q=2*p-4+2*q+1 by omega] at hu
  have hw₁ := paired x (2*p-4) d (by omega) hd
  have hw₂ := paired x (2*p-4+2*q) d (by omega) hd
  have hz : p*win (mask d y) 0 (2*q)=(p-1)*win (mask d y) 0 (2*q)+
      win (mask d y) 0 (2*q) := by
    rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  omega

theorem close (hp : Repeats x (2*p)) (hq : Repeats y (2*q))
    (he : Matches x y n) (hn : 2*p+2*q≤n+4) (hl : 2≤p)
    (hb : ∀ i, x i≤1) (d : Nat) (hd : d≤1) :
    q*win (mask d x) 0 (2*p)≤p*win (mask d y) 0 (2*q)+1 ∧
    p*win (mask d y) 0 (2*q)≤q*win (mask d x) 0 (2*p)+1 := by
  have hw := weight hp hq he hn hl d hd
  have h₁ := hb (2*p-4+d)
  have h₂ := hb (2*p-4+2*q+d)
  omega

theorem extend (hp : Repeats x (2*p)) (hq : Repeats y (2*q))
    (he : Matches x y n) (hn : 2*p+2*q≤n+4) (hl : 2≤p) (hk : 0<q)
    (hb : ∀ i, x i≤1) (hg : win x 0 (2*p)%2=p%2) (hh : win y 0 (2*q)%2=q%2)
    (hf : win x 0 (2*p)<p) :
    Matches x y (2*p+2*q-3) := by
  have hx := columns x (2*p)
  have hy := columns y (2*q)
  have hc := clear (q:=q) (f:=win (mask 0 y) 0 (2*q)) (g:=win (mask 1 y) 0 (2*q)) hl (by omega : win (mask 0 x) 0 (2*p)+win (mask 1 x) 0 (2*p)<p)
    (by rw [hx];exact hg) (by rw [hy];exact hh) (close hp hq he hn hl hb 0 (by decide))
    (close hp hq he hn hl hb 1 (by decide))
  have hw := weight hp hq he hn hl 0 (by decide)
  rw [hc,Nat.add_zero,Nat.add_zero] at hw
  intro i hi
  by_cases h : i<n
  · exact he i h
  · rw [show i=2*p-4+2*q by omega,hq,←he (2*p-4) (by omega)]
    omega

theorem spare (hp : Repeats x (2*p)) (hq : Repeats y (2*q))
    (he : Matches x y n) (hn : 2*p+2*q≤n+4) (hl : 2≤p) (hk : 0<q)
    (hb : ∀ i, x i≤1) (hg : win x 0 (2*p)%2=p%2) (hh : win y 0 (2*q)%2=q%2)
    (hf : win x 0 (2*p)<p) :
    ∀ i, x i=y i :=
  parity_overlap hp hq (extend hp hq he hn hl hk hb hg hh hf)
    (by omega) hl hk hb hg hh

#print axioms weight
#print axioms extend
#print axioms spare
end LangtonsAnt.Oblique.Clock.Pulse.Lock

/-!
# Physical overlap with one finite-support board

The finite-support premise is needed only for the first board.
Periods need not be least or coprime even after removing the
factor 2. The bound below is sufficient, not claimed sharp.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse.Lock

variable {s t : State} {T P Q K n : Nat} {v w : Point}

theorem left (s : State) (T n : Nat) :
    win (digit s T) 0 n=leftCount n (fun i => readColor s (T+i)) := by
  unfold leftCount
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [one,Nat.zero_add,List.range_succ,List.filter_append,List.length_append,ih]
    unfold digit bit
    cases h : readColor s (T+n) <;> simp [h]

theorem sparse (hs : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v) :
    win (digit s T) 0 P<P/2 := by
  have hc := periodic_tail_consistent_at_start hs hp h
  have hw := hc.period_eq_two_mul_left_add_growth
  have hl := hc.four_le_growth
  rw [left]
  omega

theorem overlap (hs : FiniteSupport s.board) (hp : 0<P) (hq : 0<Q)
    (hh : HighwayFrom s T P v) (hg : HighwayFrom t T Q w)
    (hn : T+P+Q≤n+4) (he : Same s t n) :
    ∀ i, readColor s i=readColor t i := by
  have hp' := (price hh).1
  have hq' := (price hg).1
  have hb := sparse hs hp hh
  have hl : 2≤P/2 := by have := (price hh).2;omega
  exact from_tail he (by omega : T≤n)
    (spare (half hh).1 (half hg).1 (compare he T)
      (by omega) hl (by omega) (binary s T) (half hh).2 (half hg).2
      (by rw [hp'];exact hb))

def guard (T K : Nat) :=
  if K≤3 then 0 else T+max (width K-1) (2*width K-6)

theorem bounded (hs : FiniteSupport s.board)
    (hh : Within T K s) (hg : Within T K t)
    (hn : guard T K≤n) (he : Same s t n) : ∀ i, readColor s i=readColor t i := by
  obtain ⟨P,hp,ha,v,hv⟩ := hh
  obtain ⟨Q,hq,hb,w,hw⟩ := hg
  have hp' := (price hv).1
  have hq' := (price hw).1
  have hl : 4≤P := by
    have := sparse hs hp hv
    have := (price hv).2
    omega
  unfold guard width at hn
  rw [ite_eq_right (by omega)] at hn
  by_cases heq : P=Q
  · subst Q
    exact Pulse.equal hp hv hw (by omega) he
  · exact overlap hs hp hq hv hw (by omega) he

#print axioms left
#print axioms sparse
#print axioms overlap
#print axioms bounded
end LangtonsAnt.Oblique.Clock.Pulse.Lock
