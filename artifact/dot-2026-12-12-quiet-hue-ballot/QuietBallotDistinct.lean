import QuietBallotPath

/-!
# Even the scalar trace separates abstract codewords

When paths take opposite first signs their first totals already
differ by two. Otherwise remove the common sign and compare the
suffixes. This counts the abstract traces, not physical ones.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open RangePower.Root.Phase (Hue)
open HueDecode (Clock Counts channel sum)

variable {o : Clock} {A B : Counts} {a n v w : Nat}

theorem changes (A : Counts) (C : Hue) (hp : 0<A C) :
    sum (up A C)=sum (down A C)+2 := by
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> simp [sum,up,down,put] <;> omega

theorem separated (hv : v<splitAt o A B a n) (hw : ¬w<splitAt o A B a n)
    (hb : w<budget o A B a (n+1)) :
    sum (read o A B a (n+1) v (a+1))=sum (read o A B a (n+1) w (a+1))+2 := by
  rw [early hv (by omega),late hw (by omega),start,start]
  exact changes A _ (suffix hb hw).1

theorem distinct (hv : v<budget o A B a n) (hw : w<budget o A B a n)
    (h : ∀ i, a≤i → i≤a+n → sum (read o A B a n v i)=sum (read o A B a n w i)) :
    v=w := by
  induction n generalizing A a v w with
  | zero =>
    have he : A=B := target (Nat.lt_of_le_of_lt (Nat.zero_le _) hv)
    subst B
    rw [cost_zero] at hv hw
    omega
  | succ n ih =>
    have hh := h (a+1) (by omega) (by omega)
    by_cases hx : v<splitAt o A B a n
    · by_cases hy : w<splitAt o A B a n
      · apply ih hx hy
        intro i ha hz
        rw [←early hx ha,←early hy ha]
        exact h i (by omega) (by omega)
      have := separated hx hy hw
      omega
    by_cases hy : w<splitAt o A B a n
    · have := separated hy hx hv
      omega
    have he : v-splitAt o A B a n=w-splitAt o A B a n := by
      apply ih (suffix hv hx).2 (suffix hw hy).2
      intro i ha hz
      rw [←late hx ha,←late hy ha]
      exact h i (by omega) (by omega)
    omega

theorem inverse_code (hv : v<budget o A B a n) :
    encode o B (read o A B a n v) a n=v := by
  have h := materialize hv
  have hc := fits h.2.2 h.2.1
  rw [h.1] at hc
  apply distinct hc hv
  intro i ha hz
  have hh := recovers h.2.2 h.2.1 i ha hz
  rw [h.1] at hh
  rw [hh]

end LangtonsAnt.BlackCountBound.Sluice.HueBallot
