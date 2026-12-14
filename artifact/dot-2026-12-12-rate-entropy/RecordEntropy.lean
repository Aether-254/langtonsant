import RecordCatalogue

/-!
# Zero entropy of the historical enclosure signal

An integer-only subexponential bound: for every k>0, all sufficiently
long words of length n can be covered by at most 2^(n/k) candidates,
using floor division. A single dictionary even covers the union of
all pre-witness windows across seeds, rectangles and start times.
-/
namespace LangtonsAnt.FinitePassage.Span

open Code

variable {s : State} {a b c d : Int} {k q n t : Nat}

/-- Enough remainder bits to skip full zero blocks of length ≥2k. -/
def bitWidth (k : Nat) : Nat := (2*k-1).log2+1

theorem skip_size (k : Nat) : 2*k≤2^bitWidth k := by
  have := Nat.lt_log2_self (n:=2*k-1)
  unfold bitWidth
  omega

theorem bit_budget {E : Nat} (hk : 0<k) (hskip : 2*k≤2^q)
    (he : 2*k*(q+1)*E≤n) : n/(2^q)+(q+1)*E≤n/k := by
  have hs := Nat.le_trans (Nat.mul_le_mul_right (n/(2^q)) hskip) (Nat.mul_div_le n (2^q))
  rw [Nat.mul_assoc] at hs
  rw [Nat.mul_assoc,Nat.mul_assoc] at he
  rw [Nat.le_div_iff_mul_le hk,Nat.mul_comm,Nat.mul_add]
  omega

theorem uniform_word (h : InkRectangle s a b c d) (hn : ¬Witnessed s (t+n))
    (hk : 0<k) (hskip : 2*k≤2^q) (hscale : 2*k*(q+1)≤n.log2.log2) :
    factor s a b c d t n∈catalogue q n (n/k) := by
  apply factor_mem
  exact bit_budget hk hskip
    (Nat.le_trans (Nat.mul_le_mul_right _ hscale) (event_loglog h hn))

def wordThreshold (k : Nat) : Nat := 2^(2^(2*k*(bitWidth k+1)))

theorem word_scale (h : wordThreshold k≤n) : 2*k*(bitWidth k+1)≤n.log2.log2 := by
  unfold wordThreshold at h
  have hl := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h))).mpr h
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hl))).mpr hl

theorem universal_dictionary (hk : 0<k) (hN : wordThreshold k≤n) :
    ∃ ws : List (List Bool), ws.length=2^(n/k) ∧
      ∀ (s : State) (a b c d : Int) (t : Nat), InkRectangle s a b c d →
        ¬Witnessed s (t+n) → factor s a b c d t n∈ws :=
  ⟨catalogue (bitWidth k) n (n/k),catalogue_length _ _ _,
    fun _ _ _ _ _ _ h hn => uniform_word h hn hk (skip_size _) (word_scale hN)⟩

/-- The same nonasymptotic bound on the *entire* signal whenever no
translating tail exists; no cutoff depending on the seed is needed. -/
theorem sparse_dictionary (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s)
    (hk : 0<k) (hN : wordThreshold k≤n) (T : Nat) : Covers s a b c d T n (2^(n/k)) := by
  obtain ⟨ws,hl,hp⟩ := universal_dictionary hk hN
  exact ⟨ws,Nat.le_of_eq hl,fun u _ => hp s a b c d u h (fun hw => hn hw.periodic)⟩

theorem subexponential (h : InkRectangle s a b c d) (hk : 0<k) :
    ∃ L, ∀ n≥L, ∀ T, Covers s a b c d T n (2^(n/k)) := by
  by_cases hp : PeriodicTail s
  · obtain ⟨K,hK⟩ := bounded_dictionary hp a b c d 0
    refine ⟨K*k,fun n hn T => ?_⟩
    obtain ⟨ws,hl,hm⟩ := hK n
    have h0 : K≤n/k := (Nat.le_div_iff_mul_le hk).mpr hn
    exact ⟨ws,Nat.le_trans hl (Nat.le_trans h0 (Nat.le_of_lt Nat.lt_two_pow_self)),
      fun t _ => hm t (Nat.zero_le _)⟩
  exact ⟨_,fun _ hN => sparse_dictionary h hp hk hN⟩

/-- Conventional complexity formulation, still using only integers.
Any collection of distinct n-factors from any suffix obeys p^k≤2^n
for n sufficiently large. -/
theorem zero_entropy (h : InkRectangle s a b c d) (k : Nat) :
    ∃ L, ∀ n≥L, ∀ T p, HasFactors s a b c d T n p → p^k≤2^n := by
  by_cases hk : 0<k
  · obtain ⟨L,hL⟩ := subexponential h hk
    refine ⟨L,fun n hn T p hp => ?_⟩
    apply Nat.le_trans (Nat.pow_le_pow_left (hp.le_cover (hL n hn T)) k)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n k)
  refine ⟨0,fun n _ _ _ _ => ?_⟩
  rw [show k=0 by omega,Nat.pow_zero]
  exact Nat.two_pow_pos _

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.bit_budget
#print axioms LangtonsAnt.FinitePassage.Span.uniform_word
#print axioms LangtonsAnt.FinitePassage.Span.universal_dictionary
#print axioms LangtonsAnt.FinitePassage.Span.sparse_dictionary
#print axioms LangtonsAnt.FinitePassage.Span.subexponential
#print axioms LangtonsAnt.FinitePassage.Span.zero_entropy
