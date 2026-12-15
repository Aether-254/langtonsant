import RibbonRange

/-!
# An infinite stream of alternating physical windows

The reduction is effective from phase 95 in block 24. Its input
is the untagged record train and a valid initial ink enclosure.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def kind (i : Nat) := decide (i%2=0)

def clock (T i : Nat) := T+104*(i/2)+(if i%2=0 then 0 else 47)

theorem kind_step (i : Nat) : kind (i+1)= !kind i := by
  rw [Bool.eq_iff_iff]
  simp [kind]
  omega

theorem clock_step (T i : Nat) : clock T (i+1)=clock T i+duration (kind i) := by
  simp only [clock,duration,kind,decide_eq_true_eq]
  split <;> split <;> omega

theorem clock_two (T i : Nat) : clock T (i+2)=clock T i+104 := by
  unfold clock
  split <;> split <;> omega

theorem clock_eight (T : Nat) : clock T 8=T+416 := by
  simp [clock]

structure Arc (s : State) (j : Nat) (z : Bool) : Prop extends Bridge s j z where
  range : InRange z (depth s j z)
  stop : InRange (!z) ((chart s j z).u (run s (j+duration z)).pos)

def Track (s : State) (T : Nat) : Prop := ∀ i, Arc s (clock T i) (kind i)

variable {s : State} {a b c d : Int} {U k T : Nat}

theorem Track.later (h : Track s T) (k : Nat) : Track s (T+104*k) := by
  intro i
  have h' := h (2*k+i)
  have ht : clock T (2*k+i)=clock (T+104*k) i := by unfold clock;split <;> split <;> omega
  rw [ht,kind,show (2*k+i)%2=i%2 by omega] at h'
  exact h'

theorem pair_bridges (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    (hk : 24≤k) :
    Bridge s (U+104*k+95) true ∧ Bridge s (U+104*k+95+47) false := by
  obtain ⟨ha,_⟩ := windows h hi hk
  obtain ⟨hb,hc⟩ := windows h hi (k:=k+1) (by omega)
  rw [show U+104*(k+1)+38=U+104*k+95+47 by omega] at hc
  rw [show U+104*(k+1)+95=U+104*k+95+47+57 by omega] at hb
  exact ⟨⟨ha,hc⟩,⟨hc,hb⟩⟩

theorem pair_arcs (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    (hk : 24≤k) :
    Arc s (U+104*k+95) true ∧ Arc s (U+104*k+95+47) false := by
  obtain ⟨ha,hb⟩ := pair_bridges h hi hk
  refine ⟨⟨ha,ha.first_depth,?_⟩,⟨hb,ha.second_depth,?_⟩⟩
  · rw [←ha.next_depth]
    exact ha.second_depth
  rw [←hb.next_depth]
  have hc := (pair_bridges h hi (k:=k+1) (by omega)).1.first_depth
  rw [show U+104*(k+1)+95=U+104*k+95+47+duration false by
    rw [show duration false=57 from rfl];omega] at hc
  exact hc

theorem track (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    (hk : 24≤k) : Track s (U+104*k+95) := by
  intro i
  obtain ⟨ha,hb⟩ := pair_arcs h hi (k:=k+i/2) (by omega)
  by_cases he : i%2=0
  · rw [show clock (U+104*k+95) i=U+104*(k+i/2)+95 by rw [clock,ite_eq_left he];omega]
    rw [kind,decide_eq_true he]
    exact ha
  rw [show clock (U+104*k+95) i=U+104*(k+i/2)+95+47 by rw [clock,ite_eq_right he];omega]
  rw [kind,decide_eq_false he]
  exact hb

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.pair_arcs
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.track
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Track.later
