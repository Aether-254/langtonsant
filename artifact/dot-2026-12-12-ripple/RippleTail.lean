import RippleMirror
import RipplePeriod

/-!
# The infinite bit trace determines the phase key on finite boards

In fact only equality of the two-step differences is needed. The
initial read at the left boundary is not included in the recovered
word. The two observations may start at unrelated times.
-/
namespace LangtonsAnt.Ripple
variable {a b : State} {U V : Nat}

theorem common_after (ha : FiniteSupport a.board) (hb : FiniteSupport b.board)
    (U V : Nat) : ∃ i, readColor a (U+i)=readColor b (V+i) := by
  obtain ⟨i,hi⟩ := common_read (finiteSupport_run a ha U) (finiteSupport_run b hb V)
  exact ⟨i,by simpa only [readColor,run_add] using hi⟩

theorem key_of_delta (ha : FiniteSupport a.board) (hb : FiniteSupport b.board)
    (h : ∀ i, delta (signal a) (U+i)=delta (signal b) (V+i)) :
    key a=key b := by
  obtain ⟨i,hi⟩ := common_after ha hb (U+1) (V+1)
  have he := h i
  rw [delta,delta,decode,decode,show U+i+1=U+1+i by omega,
    show V+i+1=V+1+i by omega,hi] at he
  cases hc : readColor b (V+1+i) <;> simpa [hc] using he

theorem delta_class (ha : FiniteSupport a.board) (hb : FiniteSupport b.board) :
    (∀ i, delta (signal a) (U+i)=delta (signal b) (V+i)) ↔
      key a=key b ∧ ∀ i, readColor a (U+i+1)=readColor b (V+i+1) := by
  constructor
  · intro h
    have hk := key_of_delta ha hb h
    refine ⟨hk,?_⟩
    intro i
    have hd := h i
    unfold delta at hd
    rw [read,read,hd,hk]
  · rintro ⟨hk,hh⟩ i
    rw [delta,delta,decode,decode,hk,hh]

theorem trace_key (ha : FiniteSupport a.board) (hb : FiniteSupport b.board)
    (h : ∀ i, signal a (U+i)=signal b (V+i)) :
    key a=key b ∧ ∀ i, readColor a (U+i+1)=readColor b (V+i+1) := by
  apply (delta_class ha hb).mp
  intro i
  rw [delta,delta,h,show U+i+2=U+(i+2) by omega,
    show V+i+2=V+(i+2) by omega,h]

theorem trace_iff (ha : FiniteSupport a.board) (hb : FiniteSupport b.board) :
    (∀ i, signal a (U+i)=signal b (V+i)) ↔
    signal a U=signal b V ∧ signal a (U+1)=signal b (V+1) ∧
    key a=key b ∧ ∀ i, readColor a (U+i+1)=readColor b (V+i+1) := by
  constructor
  · exact fun h => ⟨h 0,h 1,trace_key ha hb h⟩
  · rintro ⟨h₀,h₁,hc⟩ i
    have hh := (delta_class (U:=U) (V:=V) ha hb).mpr hc
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i≤1
      · rcases show i=0 ∨ i=1 by omega with rfl|rfl
        · exact h₀
        · exact h₁
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      have hz := hh j
      rw [delta,delta,ih j (by omega),Nat.add_assoc,Nat.add_assoc] at hz
      cases e : signal b (V+j) <;> simpa [e] using hz

end LangtonsAnt.Ripple
