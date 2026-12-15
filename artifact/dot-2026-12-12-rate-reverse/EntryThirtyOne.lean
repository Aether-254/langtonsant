import EntryPreceded

/-!
# One remaining branch bit for the two short windows

Read the bit at phase 94. It selects the whole length-19 window
starting there. The 17-read window at phase 35 is fixed. Thirty-one
distinct phases in each sufficiently late block match the standard
word regardless of the branch.
-/
namespace LangtonsAnt.FinitePassage.Span
open Entry

namespace Entry

def short := letters "RLR"++(uniqueTen++suffix)

def long (c : Bool) := c::((if c then rival else usualFourteen)++suffix)

theorem Preceded.short_window {s : State} (h : Preceded s 10) (hp : Pattern (run s 5) 10) :
    reads (run s 2) 17=short := by
  rw [show 17=3+14 from rfl,reads_append,h.1 rfl,←run_add]
  exact congrArg (letters "RLR" ++ ·) hp.ten.2

theorem Preceded.long_window {s : State} (h : Preceded s 14) (hp : Pattern (run s 5) 14) :
    reads (run s 4) 19=long (readColor s 4) := by
  have hb : reads (run s 5) 14=if readColor s 4 then rival else usualFourteen := by
    rcases h.2 rfl with ⟨ha,hf⟩|⟨ha,hf⟩
    · have hh := congrArg (fun l : List Bool => l[4]?) ha
      have hc : readColor s 4=false := Option.some.inj hh
      rw [hc,hf];rfl
    rw [ha,hf];rfl
  rw [show 19=1+18 from rfl,reads_append,←run_add]
  have ht : reads (run s 5) 18=(if readColor s 4 then rival else usualFourteen)++suffix := by
    rw [show 18=14+4 from rfl,reads_append,hb,hp.2]
  exact congrArg (readColor s 4 :: ·) ht

def inBoth : List Nat := [1,2,4,6,7,8,10,12,13,14,15,16,17,18]

theorem short_hits : hits 35 (List.range 17) short=true := by decide +kernel

theorem long_hits (c : Bool) : hits 94 inBoth (long c)=true := by cases c <;> decide +kernel

def visible (i : Nat) : Bool :=
  decide ((i≤8 ∧ i≠1) ∨ (35≤i ∧ i≤51) ∨ (95≤i ∧ i≤102 ∧ i≠97 ∧ i≠99))

theorem visible_count : ((List.range 104).filter visible).length=31 := by decide +kernel

end Entry

variable {s : State} {a b c d : Int} {U : Nat}

theorem PulseFrom.one_bit (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) :
    reads (run s (U+104*k+35)) 17=short ∧
    reads (run s (U+104*k+94)) 19=long (readColor s (U+104*k+94)) := by
  obtain ⟨ht,hf⟩ := h.preceded hi hk
  obtain ⟨pt,pf⟩ := h.patterns hi hk
  rw [show U+104*k+38=U+104*k+33+5 from rfl,run_add s (U+104*k+33) 5] at pt
  rw [show U+104*k+95=U+104*k+90+5 from rfl,run_add s (U+104*k+90) 5] at pf
  have hx := ht.short_window pt
  have hy := hf.long_window pf
  rw [←run_add] at hx
  rw [←run_add,readColor,←run_add] at hy
  exact ⟨hx,hy⟩

theorem PulseFrom.long_match (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) {i : Nat} (hi' : i∈inBoth) :
    readColor s (U+104*k+94+i)=standardColor (94+i) := by
  apply hits_read (n:=19) (indices:=inBoth) _ hi' (by simp [inBoth] at hi';omega)
  rw [(h.one_bit hi hk).2]
  exact long_hits _

theorem PulseFrom.thirty_one (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 5≤k) {i : Nat} (hi' : visible i=true) :
    readColor s (U+104*k+i)=standardColor i := by
  rw [visible,decide_eq_true_eq] at hi'
  rcases hi' with ha|hb|hc
  · have hh := h.long_match hi (k:=k-1) (by omega) (i:=i+10) (by simp [inBoth];omega)
    rw [show U+104*(k-1)+94+(i+10)=U+104*k+i by omega] at hh
    rw [hh,standardColor_eq_certifiedColor,standardColor_eq_certifiedColor,Stencil.bits,Stencil.bits]
    congr 1;omega
  · have hu := (h.one_bit hi (k:=k) (by omega)).1
    have hh := hits_read (n:=17) (s:=s) (T:=U+104*k+35) (start:=35)
      (indices:=List.range 17) (i:=i-35) (by rw [hu];exact short_hits)
      (List.mem_range.mpr (by omega)) (by omega)
    rwa [Nat.add_assoc,show 35+(i-35)=i by omega] at hh
  have hh := h.long_match hi (k:=k) (by omega) (i:=i-94) (by simp [inBoth];omega)
  rwa [Nat.add_assoc,show 94+(i-94)=i by omega] at hh

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.Entry.Preceded.long_window
#print axioms LangtonsAnt.FinitePassage.Span.Entry.visible_count
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.one_bit
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.thirty_one
