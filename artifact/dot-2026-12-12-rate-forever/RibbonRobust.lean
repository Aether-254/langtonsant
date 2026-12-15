import RibbonPieces

/-!
# A uniform Hamming gap outside standard tails

In each complete 624-tick block the phase may be chosen independently.
If no standard tail exists, at most four disjoint blocks can be exact.
Thus on n ticks with a fixed phase the defect count E satisfies
n ≤ 624 E + 3119. Neither the slope nor the offset is claimed sharp.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def fees (s : State) (a b c d : Int) : Nat → Nat → (Nat → Nat) → Nat
  | 0,_,_ => 0
  | n+1,t,r => errors s a b c d t (r 0) 624+
      fees s a b c d n (t+624) (fun i => r (i+1))

variable {s : State} {a b c d : Int} {t p k n : Nat} {r : Nat → Nat}

theorem uniform_fees (s : State) (a b c d : Int) (t p n : Nat) :
    fees s a b c d n t (fun i => p+624*i)=errors s a b c d t p (624*n) := by
  induction n generalizing p t with
  | zero => simp [fees,errors]
  | succ n ih =>
    rw [fees,show 624*(n+1)=624+624*n by omega,errors_add,
      show (fun i => p+624*(i+1))=(fun i => p+624+624*i) from funext (by intro;omega),ih,Nat.mul_zero,Nat.add_zero]

theorem affordable (h : fees s a b c d n t r+k≤n) : Pieces s a b c d k t := by
  induction n generalizing k t r with
  | zero =>
    rw [show k=0 by omega]
    trivial
  | succ n ih =>
    rw [fees] at h
    cases k with
    | zero => trivial
    | succ k =>
      by_cases he : errors s a b c d t (r 0) 624=0
      · exact ⟨t,Nat.le_refl _,r 0,zero_errors.mp he,
          ih (t:=t+624) (r:=fun i => r (i+1)) (by omega)⟩
      exact (ih (t:=t+624) (k:=k+1) (r:=fun i => r (i+1)) (by omega)).earlier
        (Nat.le_add_right t 624)

theorem pieces_of_errors (h : 624*errors s a b c d t p n+3120≤n) :
    Pieces s a b c d 5 t := by
  let bks := n/624
  have hx : 624*bks≤n := by unfold bks;omega
  have hm := errors_add s a b c d t p (624*bks) (n-624*bks)
  rw [Nat.add_sub_of_le hx] at hm
  apply affordable (n:=bks) (r:=fun i => p+624*i)
  rw [uniform_fees]
  unfold bks at *
  omega

theorem gap_blocks (proof : Eight) (hs : InkRectangle s a b c d)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v)
    (t n : Nat) (r : Nat → Nat) :
    n≤fees s a b c d n t r+4 := by
  apply Nat.le_of_not_gt
  intro he
  exact hn ((affordable (k:=5) (s:=s) (a:=a) (b:=b) (c:=c) (d:=d)
    (t:=t) (n:=n) (r:=r) (by omega)).highway proof hs)

theorem hamming_gap (proof : Eight) (hs : InkRectangle s a b c d)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v)
    (t p n : Nat) :
    n≤624*errors s a b c d t p n+3119 := by
  apply Nat.le_of_not_gt
  intro he
  exact hn ((pieces_of_errors he).highway proof hs)

theorem robust_iff (proof : Eight) (hs : InkRectangle s a b c d) :
    (∃ t p n, 624*errors s a b c d t p n+3120≤n) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact (pieces_of_errors h).highway proof hs
  rintro ⟨_,_,_,hh⟩
  obtain ⟨u,h⟩ := signal_of_standard hh a b c d
  have he : Perfect s a b c d (u+94) 0 3120 := by
    intro i _
    rw [Nat.add_assoc,h,standardPulse,beat]
    omega
  exact ⟨_,_,_,by rw [zero_errors.mpr he];decide⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.uniform_fees
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.affordable
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.pieces_of_errors
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.gap_blocks
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.hamming_gap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.robust_iff
