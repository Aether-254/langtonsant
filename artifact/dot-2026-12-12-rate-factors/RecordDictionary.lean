import RecordSurplus

/-!
# Dictionary characterizations on any fixed suffix

Each hypothesis concerns all starts in the suffix. A low dictionary
size on a finite observed prefix alone would not imply translation.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U q T n k m : Nat}

theorem Covers.mono (h : Covers s a b c d T n k) (hk : k≤m) :
    Covers s a b c d T n m := by
  obtain ⟨ws,hl,hp⟩ := h
  exact ⟨ws,Nat.le_trans hl hk,hp⟩

theorem SignalCycle.cover_all (h : SignalCycle s a b c d U q) (hq : 0<q) (T n : Nat) :
    Covers s a b c d T n ((U-T)+q) := by
  obtain ⟨ws,hl,hc⟩ := h.cover hq n
  let prefixWords := (List.range (U-T)).map (fun i => factor s a b c d (T+i) n)
  refine ⟨prefixWords++ws,?_,?_⟩
  · simp only [prefixWords,List.length_append,List.length_map,List.length_range];omega
  intro t ht
  apply List.mem_append.mpr
  by_cases hu : U≤t
  · exact .inr (hc t hu)
  exact .inl (List.mem_map.mpr ⟨t-T,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le ht]⟩)

theorem bounded_dictionary (hp : PeriodicTail s) (a b c d : Int) (T : Nat) :
    ∃ K : Nat, ∀ n : Nat, Covers s a b c d T n K := by
  obtain ⟨t,q,v,hq,hh⟩ := hp
  obtain ⟨u,_,hc,_⟩ := event_schedule hh a b c d
  exact ⟨_,(show SignalCycle s a b c d u q from hc).cover_all hq T⟩

theorem small_iff (h : InkRectangle s a b c d) (T : Nat) :
    (∃ n, Covers s a b c d T n n) ↔ PeriodicTail s := by
  constructor
  · rintro ⟨n,hc⟩
    apply Classical.byContradiction
    intro hn
    have := (linear_plus_one h hn T n).le_cover hc
    omega
  intro hp
  obtain ⟨K,hk⟩ := bounded_dictionary hp a b c d T
  exact ⟨K,hk K⟩

theorem bounded_iff (h : InkRectangle s a b c d) (T : Nat) :
    (∃ K, ∀ n, Covers s a b c d T n K) ↔ PeriodicTail s := by
  constructor
  · rintro ⟨K,hk⟩
    exact (small_iff h T).mp ⟨K,hk K⟩
  intro hp
  exact bounded_dictionary hp a b c d T

theorem bounded_excess_iff (h : InkRectangle s a b c d) (T : Nat) :
    (∃ K, ∀ M, ∃ n≥M, Covers s a b c d T n (n+K)) ↔ PeriodicTail s := by
  constructor
  · rintro ⟨K,hk⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨M,hm⟩ := diverging_surplus h hn T (K+1)
    obtain ⟨n,hn',hc⟩ := hk M
    have := (hm n hn').le_cover hc
    omega
  intro hp
  obtain ⟨K,hk⟩ := bounded_dictionary hp a b c d T
  exact ⟨K,fun M => ⟨M,Nat.le_refl _,(hk M).mono (by omega)⟩⟩

theorem excess_iff (h : InkRectangle s a b c d) (T : Nat) :
    (∀ K, ∃ M, ∀ n≥M, HasFactors s a b c d T n (n+K)) ↔ ¬PeriodicTail s := by
  constructor
  · intro he hp
    obtain ⟨K,hk⟩ := bounded_dictionary hp a b c d T
    obtain ⟨M,hm⟩ := he (K+1)
    have := (hm M (Nat.le_refl _)).le_cover (hk M)
    omega
  exact fun hn => diverging_surplus h hn T

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.cover_all
#print axioms LangtonsAnt.FinitePassage.Span.small_iff
#print axioms LangtonsAnt.FinitePassage.Span.bounded_iff
#print axioms LangtonsAnt.FinitePassage.Span.bounded_excess_iff
#print axioms LangtonsAnt.FinitePassage.Span.excess_iff
