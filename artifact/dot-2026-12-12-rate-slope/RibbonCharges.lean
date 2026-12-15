import RibbonRawBare

/-!
# A disjoint error ledger for variable-length skips

For a 520-index block, even indices are read two ticks ahead
(2 through 520), odd indices 34 ahead (35 through 553).
The map is injective and commutes with every even shift. Hence
mixtures of 104 and 520 do not charge any departure twice, even
where the corresponding *observation intervals* overlap.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

def tap (i : Nat) := if i%2=0 then i+2 else i+34

theorem tap_injective {i j : Nat} (h : tap i=tap j) : i=j := by
  unfold tap at h;split at h <;> split at h <;> omega

theorem tap_add (i : Nat) {m : Nat} (hm : m%2=0) : tap (m+i)=m+tap i := by
  unfold tap;split <;> split <;> omega

def misses (s : State) (a b c d : Int) (t n : Nat) : List Nat :=
  ((List.range n).filter fun i =>
    record s a b c d (t+tap i) != pulse (14+tap i)).map tap

def spent (s : State) (a b c d : Int) (t n : Nat) :=
  (misses s a b c d t n).length

variable {s : State} {a b c d : Int} {t i j n m p : Nat}

theorem misses_nodup (s : State) (a b c d : Int) (t n : Nat) :
    (misses s a b c d t n).Nodup := by
  rw [misses,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp (R:=fun i j : Nat => i≠j) (fun h he => h (tap_injective he))
  exact List.Pairwise.filter _ List.nodup_range

theorem misses_iff :
    i∈misses s a b c d t n ↔
      (∃ j<n, tap j=i) ∧ ¬ (record s a b c d (t+i)=true ↔ beat (14+i)) := by
  have eq (k : Nat) : (record s a b c d (t+k) != pulse (14+k))=true ↔
      ¬ (record s a b c d (t+k)=true ↔ beat (14+k)) := by
    rw [bne_iff_ne,Ne,Bool.eq_iff_iff,pulse,decide_eq_true_eq]
    rfl
  simp only [misses,List.mem_map,List.mem_filter,List.mem_range,eq]
  constructor
  · rintro ⟨j,⟨hj,he⟩,rfl⟩;exact ⟨⟨j,hj,rfl⟩,he⟩
  rintro ⟨⟨j,hj,rfl⟩,he⟩;exact ⟨j,⟨hj,he⟩,rfl⟩

theorem spent_le (hp : p%104=14) (s : State) (a b c d : Int) (t n : Nat) :
    spent s a b c d t n≤errors s a b c d t p (n+34) := by
  rw [errors_phase,hp]
  apply (misses_nodup _ _ _ _ _ _ _).length_le_of_subset
  intro i hi
  obtain ⟨⟨j,hj,rfl⟩,he⟩ := misses_iff.mp hi
  rw [List.mem_filter,List.mem_range,bne_iff_ne,Ne,Bool.eq_iff_iff,pulse,decide_eq_true_eq]
  exact ⟨by unfold tap;split <;> omega,he⟩

theorem spent_add (s : State) (a b c d : Int) (t n : Nat) (hm : m%104=0) :
    spent s a b c d t (m+n)=spent s a b c d t m+spent s a b c d (t+m) n := by
  simp only [spent,misses,List.length_map,List.range_add,List.filter_append,
    List.length_append,List.filter_map]
  congr 2
  apply List.filter_congr
  intro i _
  have hp : pulse (14+(m+tap i))=pulse (14+tap i) := by
    rw [pulse,pulse,show (14+(m+tap i))%104=(14+tap i)%104 by omega]
  simp only [Function.comp_apply,tap_add i (by omega : m%2=0),hp,Nat.add_assoc]

theorem spent_split (s : State) (a b c d : Int) (t : Nat) (hm : m%104=0) (hn : m≤n) :
    spent s a b c d t n=spent s a b c d t m+spent s a b c d (t+m) (n-m) := by
  have h := spent_add s a b c d t (n-m) hm
  rwa [Nat.add_sub_of_le hn] at h

theorem unique (h : spent s a b c d t n≤1)
    (hi : i∈misses s a b c d t n) (hj : j∈misses s a b c d t n) : i=j := by
  unfold spent at h
  cases he : misses s a b c d t n with
  | nil => rw [he] at hi;contradiction
  | cons v vs =>
    rw [he,List.length_cons] at h
    have hz : vs=[] := List.length_eq_zero_iff.mp (by omega)
    rw [he,hz,List.mem_singleton] at hi hj
    exact hi.trans hj.symm

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.tap_injective
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.tap_add
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.misses_nodup
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.misses_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.spent_le
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.spent_add
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.spent_split
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.unique
