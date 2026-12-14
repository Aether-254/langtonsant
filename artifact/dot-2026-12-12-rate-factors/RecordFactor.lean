import RecordGaps

/-!
# Finite binary factors of the four-sided record signal

Starts need not be disjoint. A lower bound is given by an explicit
list of distinct factors; an upper bound may be any covering list.
Thus no convention about choosing a canonical dictionary is needed.
-/
namespace LangtonsAnt.FinitePassage.Span

def factor (s : State) (a b c d : Int) (t n : Nat) : List Bool :=
  (List.range n).map (fun i => record s a b c d (t+i))

def HasFactors (s : State) (a b c d : Int) (T n k : Nat) : Prop :=
  ∃ ws : List (List Bool), ws.Nodup ∧ ws.length=k ∧
    ∀ w∈ws, ∃ t≥T, factor s a b c d t n=w

def Covers (s : State) (a b c d : Int) (T n k : Nat) : Prop :=
  ∃ ws : List (List Bool), ws.length≤k ∧ ∀ t≥T, factor s a b c d t n∈ws

variable {s : State} {a b c d : Int} {t u T n k m q : Nat}

theorem factor_length (s : State) (a b c d : Int) (t n : Nat) :
    (factor s a b c d t n).length=n := by simp [factor]

theorem factor_eq :
    factor s a b c d t n=factor s a b c d u n ↔
    ∀ i<n, record s a b c d (t+i)=record s a b c d (u+i) := by
  simp only [factor,List.map_inj_left,List.mem_range]

theorem HasFactors.le_cover (h : HasFactors s a b c d T n k)
    (hc : Covers s a b c d T n m) : k≤m := by
  obtain ⟨xs,hx,hl,he⟩ := h
  obtain ⟨ys,hy,hm⟩ := hc
  have hs : xs⊆ys := by
    intro x h
    obtain ⟨t,ht,rfl⟩ := he _ h
    exact hm t ht
  rw [←hl]
  exact Nat.le_trans (hx.length_le_of_subset hs) hy

theorem SignalCycle.cover (h : SignalCycle s a b c d T q) (hq : 0<q) (n : Nat) :
    Covers s a b c d T n q := by
  refine ⟨(List.range q).map (fun i => factor s a b c d (T+i) n),by simp,?_⟩
  intro t ht
  apply List.mem_map.mpr
  refine ⟨(t-T)%q,List.mem_range.mpr (Nat.mod_lt _ hq),factor_eq.mpr ?_⟩
  intro i _
  have hd := Nat.div_add_mod (t-T) q
  have he := h.iterate (T:=T+(t-T)%q+i) (by omega) ((t-T)/q)
  rw [show T+(t-T)%q+i+q*((t-T)/q)=t+i by omega] at he
  exact he.symm

/-- The n-factor at t occurs with both right extensions in this tail. -/
def RightSpecial (s : State) (a b c d : Int) (T n t : Nat) : Prop :=
  T≤t ∧ ∃ u≥T, factor s a b c d t n=factor s a b c d u n ∧
    record s a b c d (t+n)≠record s a b c d (u+n)

theorem zero_special (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T n : Nat) :
    ∃ t, RightSpecial s a b c d T n t ∧ ∀ i<n, record s a b c d (t+i)=false := by
  obtain ⟨t,ht,hs,he⟩ := zero_then_record h hn T n
  obtain ⟨u,hu,hz,_⟩ := zero_then_record h hn T (n+1)
  refine ⟨t,⟨ht,u,hu,factor_eq.mpr ?_,?_⟩,hs⟩
  · intro i hi;rw [hs _ hi,hz _ (by omega)]
  · rw [he,hz _ (by omega)];decide

theorem ExactGap.special (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s)
    (ht : T≤t) (hg : ExactGap s a b c d t k) :
    RightSpecial s a b c d T (k+1) t := by
  obtain ⟨u,hu,j,hj,h'⟩ := long_gap h hn T (k+1)
  refine ⟨ht,u,hu,factor_eq.mpr ?_,?_⟩
  · rintro (_|i) hi
    · rw [Nat.add_zero,Nat.add_zero,hg.left,h'.left]
    rw [show t+(i+1)=t+1+i by omega,show u+(i+1)=u+1+i by omega,
      hg.silent i (by omega),h'.silent i (by omega)]
  · rw [show t+(k+1)=t+1+k by omega,show u+(k+1)=u+1+k by omega,hg.right,h'.silent _ hj]
    decide

/-- There are arbitrarily large lengths with at least two distinct
right-special factors, one starting with 0 and the other with 1. -/
theorem double_special (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T M : Nat) :
    ∃ n>M, ∃ t u, RightSpecial s a b c d T n t ∧ RightSpecial s a b c d T n u ∧
      factor s a b c d t n≠factor s a b c d u n := by
  obtain ⟨t,ht,k,hk,hg⟩ := long_gap h hn T M
  obtain ⟨u,hu,hz⟩ := zero_special h hn T (k+1)
  refine ⟨k+1,by omega,t,u,hg.special h hn ht,hu,?_⟩
  intro he
  have hm := factor_eq.mp he 0 (by omega)
  rw [hz 0 (by omega),Nat.add_zero,hg.left] at hm
  contradiction

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.HasFactors.le_cover
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.cover
#print axioms LangtonsAnt.FinitePassage.Span.zero_special
#print axioms LangtonsAnt.FinitePassage.Span.ExactGap.special
#print axioms LangtonsAnt.FinitePassage.Span.double_special
