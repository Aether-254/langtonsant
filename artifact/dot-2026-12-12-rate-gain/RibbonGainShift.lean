import RibbonGainOrbit

/-!
# Charging true positives to later false positives

A hit at i maps to i+Q. The at most Q images beyond the last
observed tick are paid for explicitly, not assumed observed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

variable {s : State} {a b c d : Int} {t p n P Q u : Nat} {v : Point}

def hitAt (f : Nat → Bool) (t p i : Nat) := f (t+i) && pulse (p+i)
def extraAt (f : Nat → Bool) (t p i : Nat) := f (t+i) && !pulse (p+i)

theorem mass (s : State) (a b c d : Int) (t p n : Nat) :
    marks p n+count (extraAt (record s a b c d) t p) 0 n=
    errors s a b c d t p n+count (hitAt (record s a b c d) t p) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [marks_add,count_succ,errors_add,count_succ,Nat.zero_add]
    have h₁ : marks (p+n) 1=(if pulse (p+n) then 1 else 0) := by
      rw [marks,show 1=0+1 by rfl,count_succ,count_zero];simp
    have h₂ : errors s a b c d (t+n) (p+n) 1=
        (if record s a b c d (t+n)!=pulse (p+n) then 1 else 0) := by
      cases hr : record s a b c d (t+n) <;> cases ha : pulse (p+n) <;>
        simp [errors,List.range_succ,hr,ha]
    rw [h₁,h₂,extraAt,hitAt]
    cases hr : record s a b c d (t+n) <;> cases ha : pulse (p+n) <;> simp <;> omega

theorem raw (s : State) (a b c d : Int) (t p n : Nat) :
    marks p n≤errors s a b c d t p n+(events s a b c d t n).length := by
  have hx : count (hitAt (record s a b c d) t p) 0 n≤(events s a b c d t n).length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ List.nodup_range)
    intro i hi
    obtain ⟨hr,hi⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨hr,?_⟩
    rw [hitAt,Nat.zero_add,Bool.and_eq_true] at hi
    exact hi.1
  have := mass s a b c d t p n
  omega

theorem charge {f g : Nat → Bool} (h : ∀ i, f i=true → g (i+Q)=true) (n : Nat) :
    count f 0 n≤count g 0 n+Q := by
  have hx : count f 0 n≤count g Q n := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ List.nodup_range)
    intro i hi
    obtain ⟨hr,hi⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨hr,?_⟩
    rw [Nat.zero_add] at hi
    rw [Nat.add_comm]
    exact h _ hi
  have hh := count_add g 0 n Q
  rw [Nat.add_comm n Q,count_add,Nat.zero_add,Nat.zero_add] at hh
  have := count_le g n Q
  omega

theorem shifted (h : ∀ i, record s a b c d (t+i)=true → record s a b c d (t+i+Q)=true)
    (hQ : Apart Q) (p n : Nat) : marks p n≤errors s a b c d t p n+Q := by
  let f := record s a b c d
  have hh (i : Nat) (hi : hitAt f t p i=true) : extraAt f t p (i+Q)=true := by
    rw [hitAt,Bool.and_eq_true,hit] at hi
    rw [extraAt,Bool.and_eq_true,←Nat.add_assoc,←Nat.add_assoc p i Q]
    exact ⟨h _ hi.1,by rw [Bool.not_eq_true',←Bool.not_eq_true,hit];exact hQ _ hi.2⟩
  have hx := charge hh n
  unfold f at hx
  have := mass s a b c d t p n
  omega

theorem translating (h : HighwayFrom s u P v) (hp : 0<P) (hne : ¬104∣P) (ht : u+P≤t)
    (a b c d : Int) (p n : Nat) : marks p n≤errors s a b c d t p n+3*P := by
  obtain ⟨Q,hq,hdiv,ha⟩ := apart_shift hne
  exact Nat.le_trans (shifted (fun i hi =>
    record_persist_multiple h hp (by omega) hi hdiv) ha p n) (Nat.add_le_add_left hq _)

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.mass
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.raw
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.charge
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.shifted
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.translating
