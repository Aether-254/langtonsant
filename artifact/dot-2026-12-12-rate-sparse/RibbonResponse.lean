import RibbonLocal

/-!
# Consecutive record gaps on a single axis

A gap of 6, 10 or 14 on an adequately wide axis, starting at
departure t ≥ 4, can only be followed by 10 or by at least 30.
The same actual history rules out two subsequent gaps of ten.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry
variable {s : State} {t n m : Nat} {a b : Int}

theorem size (h : Pair s a b t n) (hs : Supported s a b) :
    6≤n ∧ n%4=2 := by
  have hp := (link h hs).parity
  have hn := h.positive
  by_cases he : n=2
  · subst n
    have hh := h.accepted hs
    rw [table_two] at hh
    contradiction
  omega

theorem ten_reads (h : Pair s a b t 10) (hs : Supported s a b) :
    reads (run s (t+1)) 10=uniqueTen := by
  have hh := h.accepted hs
  rw [Entry.ten,List.mem_singleton,arrival,Prod.mk.injEq] at hh
  exact hh.1

def Response (s : State) (a b : Int) (t n : Nat) : Prop :=
  (∀ m, Pair s a b (t+n) m → m=10 ∨ 30≤m) ∧
    reads (run s (t+n+1)) 20≠uniqueTen++uniqueTen

theorem east_response (h : Pair s a b t n) (hs : Supported s a b)
    (ht : 4≤t) (hn : n≤14) (he : eastEnd s b t<(run s (t+1)).pos.1) :
    Response s a b t n := by
  have hg := h.normal hs he
  have hp := size h hs
  have hx : n=6 ∨ n=10 ∨ n=14 := by omega
  obtain ⟨hu,hv⟩ := short_check hg hx (by rintro rfl;exact no_excluded h hs ht he)
  have hr : t+1+n=t+n+1 := by omega
  constructor
  · intro m hm
    have hb := size hm hs
    by_cases hy : 26<m
    · omega
    have hf := link hm hs
    have hd : (run s (t+n+1)).dir=.east := by
      rw [←hr,(link h hs).facing]
      exact (advance_east he).2
    have hz (i : Nat) :
        (run (run (center (run s (t+1))) n) i).pos.1=
          (run s (t+n+1+i)).pos.1-(run s (t+1)).pos.1 := by
      rw [←run_add,center_pos,←run_add,←Nat.add_assoc,hr]
    have hl := h.landing he
    rw [hr] at hl
    left
    apply hu m (by omega)
    · intro i hi
      have h' := hf.bound i hi
      rw [hd] at h'
      change (run s (t+n+1+i)).pos.1≤(run s (t+n+1)).pos.1 at h'
      rw [hz];omega
    have h' := hf.next
    rw [hd] at h'
    change (run s (t+n+1+m)).pos.1=(run s (t+n+1)).pos.1+1 at h'
    rw [hz];omega
  rw [center,translate_run,reads_translate,←run_add,hr] at hv
  exact hv

theorem response (h : Pair s a b t n) (hs : Supported s a b)
    (ht : 4≤t) (hn : n≤14) : Response s a b t n := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · have hh := east_response h.opposite hs.opposite ht hn (by
      rw [(turn_end s a b t).1,rotate_run]
      change _< -(run s (t+1)).pos.1
      omega)
    refine ⟨fun m hm => hh.1 m hm.opposite,?_⟩
    have hv := hh.2
    rwa [rotate_run,reads_rotate] at hv
  exact east_response h hs ht hn he

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.size
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.ten_reads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.east_response
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.response
