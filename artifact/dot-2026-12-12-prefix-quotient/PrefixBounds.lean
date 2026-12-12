import PrefixTail
import PrefixTables

/-!
# A smaller unconditional period cap for finite-support span-ten tails

Every sufficiently distant cut admits eight complete excursions back
to the west. Their board codes come from a common set of 542 checked
rows. It is unnecessary to remember their order. The residual symbols
are counted by multiset permutations separately for each row.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh.Prefix

theorem compress_strip (s : State) (B : Int) (hf : FiniteSupport s.board) (hs : confined s B)
    {T : Table} (hT : ∀ {s X B L}, Region s X B L → reachable s X B T) :
    Capped s (cost T) := by
  rcases strip_escapes_one_end s B 10 hs with h|h
  · exact compress_east s B hf hs h hT
  · have hstrip : confined (rotateState .south s) (-B-10) := by
      intro t
      rw [rotate_run]
      obtain ⟨hlo,hhi⟩ := hs t
      change -B-10 ≤ -(run s t).pos.1 + -(run s t).pos.2 ∧
        -(run s t).pos.1 + -(run s t).pos.2 ≤ -B-10+10
      unfold weight at hlo hhi
      omega
    have heast : EscapesEast (rotateState .south s) := by
      intro x
      obtain ⟨N,hN⟩ := h (-x)
      refine ⟨N,?_⟩
      intro t ht
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hN t ht
      omega
    obtain ⟨t,p,m,hp,hm,hb,hh,hr⟩ := compress_east _ _ (finiteSupport_rotate hf .south)
      hstrip heast hT
    have h' := hh.rotate .south
    rw [rotate_south_twice] at h'
    refine ⟨t,p,-m,hp,by omega,by simpa only [Int.natAbs_neg] using hb,h',?_⟩
    intro j
    simpa only [rotate_readColor] using hr j

theorem compress_suffix {s : State} {S K : Nat} (h : Capped (run s S) K) : Capped s K := by
  obtain ⟨t,p,m,hp,hm,hl,hh,hr⟩ := h
  refine ⟨S+t,p,m,hp,hm,hl,?_,?_⟩
  · intro n hn
    have h := hh (n-S) (by omega)
    rw [←run_add,←run_add,show S+(n-S+p)=n+p by omega,show S+(n-S)=n by omega] at h
    exact h
  · intro j
    have h := hr j
    unfold readColor at h ⊢
    rw [←run_add,←run_add,show S+(t+j+p)=S+t+j+p by omega,show S+(t+j)=S+t+j by omega] at h
    exact h

def driftCap : Nat := 4573291077489420

def lengthCap : Nat := 631114168693539960

/-- Existence of a bounded translating period, not a bound on multiples
of a period. The finite-support orbit need only be confined eventually. -/
theorem compressed_bounds (s : State) (B : Int) (S : Nat) (hf : FiniteSupport s.board)
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10) :
    ∃ t p : Nat, ∃ m : Int, 0 < p ∧ m ≠ 0 ∧ m.natAbs ≤ driftCap ∧
      p ≤ m.natAbs * 138 ∧ p ≤ lengthCap ∧
      HighwayFrom s t p (m,-m) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  have hstrip : confined (run s S) B := by
    intro t
    rw [← run_add]
    exact hs _ (by omega)
  have h := compress_suffix
    (compress_strip (run s S) B (finiteSupport_run s hf S) hstrip prefix_reachable)
  rw [sum_p8] at h
  obtain ⟨t,p,m,hp,hm,hb,hh,hr⟩ := h
  have hlim := span_ten_any_period hf hs hp hm hh
  exact ⟨t,p,m,hp,hm,hb,hlim,Nat.le_trans hlim (Nat.mul_le_mul_right 138 hb),hh,hr⟩

theorem hundredfold : 100 * lengthCap < periodCap 10 := by
  rw [periodCap_ten]
  decide +kernel

#print axioms compress_strip
#print axioms compressed_bounds
#print axioms hundredfold

end LangtonsAnt.DiagonalStrip.Fresh.Prefix
