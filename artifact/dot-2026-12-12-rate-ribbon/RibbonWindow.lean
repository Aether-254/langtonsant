import RibbonLink

/-!
# Two pairs and their long intervening record gaps

The span bound needed for the longest gap (94) is 47, available
after 24 aligned blocks. This fixes each outward direction without
assuming any translating tail.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

def gap (a : Bool) : Nat := if a then 14 else 10
def duration (a : Bool) : Nat := if a then 47 else 57

def prefixWord (a c : Bool) : List Bool :=
  (if a then (if c then rival else usualFourteen) else uniqueTen)++suffix

structure Window (s : State) (j : Nat) (a : Bool) : Prop where
  first : Link s j (gap a)
  follow : Link s (j+gap a) (104-gap a)
  transverse : side (run s j).dir (run s j).pos (run s (j+gap a)).pos=1
  word : ∃ c : Bool, reads (run s j) (gap a+4)=prefixWord a c

variable {s : State} {a b c d : Int} {U k j : Nat} {z : Bool}

theorem ninety (h : ∀ i, newColumn s a b (U+i)=true ↔ sequence true i)
    (hw : 47≤width s a b U) : Pair s a b (U+108) 90 := by
  refine ⟨by decide, Nat.le_trans (show (90+1)/2≤width s a b U by omega)
      (width_mono _ _ _ (Nat.le_add_right U 108)),
    (h 108).mpr (by simp [sequence]),?_,?_⟩
  · rw [Nat.add_assoc,h];simp [sequence]
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h]
  simp only [sequence,ite_true]
  omega

theorem ninety_four (h : ∀ i, newColumn s a b (U+i)=true ↔ sequence false i)
    (hw : 47≤width s a b U) : Pair s a b (U+47) 94 := by
  refine ⟨by decide, Nat.le_trans hw (width_mono _ _ _ (Nat.le_add_right U 47)),
    (h 47).mpr (by simp [sequence]),?_,?_⟩
  · rw [Nat.add_assoc,h];simp [sequence]
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h]
  simp only [sequence,Bool.false_eq_true,ite_false]
  omega

theorem links (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    (hk : 24≤k) :
    let W:=U+104*k
    Link s (W+95) 14 ∧ Link s (W+109) 90 ∧ Link s (W+38) 10 ∧ Link s (W+48) 94 := by
  obtain ⟨hx,hy⟩ := h.span_after k
  have hx' : Supported s a b := fun p hp => (hi p hp).1
  have hy' : Supported (rotateState .east s) c d :=
    fun p hp => (hi (rotatePoint (inverseRotation .east) p) hp).2
  have h' := (h.later k).sequences
  cases e : arrivalX s (U+104*k) <;> simp only [e,Bool.not_true,Bool.not_false] at h'
  · exact ⟨(link (even_pair (fun i => (h' i).2) (by omega)) hy').unrotate,
      (link (ninety (fun i => (h' i).2) (by omega)) hy').unrotate,
      link (odd_pair (fun i => (h' i).1) (by omega)) hx',
      link (ninety_four (fun i => (h' i).1) (by omega)) hx'⟩
  exact ⟨link (even_pair (fun i => (h' i).1) (by omega)) hx',
    link (ninety (fun i => (h' i).1) (by omega)) hx',
    (link (odd_pair (fun i => (h' i).2) (by omega)) hy').unrotate,
    (link (ninety_four (fun i => (h' i).2) (by omega)) hy').unrotate⟩

theorem windows (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    (hk : 24≤k) :
    Window s (U+104*k+95) true ∧ Window s (U+104*k+38) false := by
  obtain ⟨ha,hb,hc,hd⟩ := links h hi hk
  obtain ⟨ht,hf⟩ := h.patterns hi (k:=k) (by omega)
  refine ⟨⟨ha,hb,?_,?_⟩,⟨hc,hd,?_,⟨false,ht.ten.2⟩⟩⟩
  · have hh := hf.fourteen.1
    rw [←run_add] at hh
    exact hh
  · have hh := (h.one_bit hi (k:=k) (by omega)).2
    rw [show 19=18+1 from rfl,reads_cons,long,List.cons.injEq] at hh
    rw [←run_succ,show U+104*k+94+1=U+104*k+95 by omega] at hh
    refine ⟨readColor s (U+104*k+94),?_⟩
    rw [show gap true+4=18 by decide,prefixWord,ite_eq_left (rfl : true=true)]
    exact hh.2
  have hh := ht.ten.1
  rw [arrival,Prod.mk.injEq,←run_add] at hh
  exact hh.2

theorem Window.shift (h : Window s j z) :
    (run s (j+104)).dir=(run s j).dir ∧
    along (run s j).dir (run s (j+104)).pos=along (run s j).dir (run s j).pos+2 := by
  have hd := h.follow.facing
  have hx := h.follow.next
  have hz : j+gap z+(104-gap z)=j+104 := by cases z <;> rfl
  rw [hz,h.first.facing] at hd hx
  exact ⟨hd,by have := h.first.next;omega⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.links
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.windows
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Window.shift
