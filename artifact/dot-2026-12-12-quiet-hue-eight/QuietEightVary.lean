import QuietEightRows

/-!
# Physical variation of one requested flag at a time

At the same times, with the same clock and all four counts fixed
at both endpoints, each of the four flags can change while the
other three stay fixed. The two total traces differ by exactly two
through that hue's four interior snapshots and coincide elsewhere.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RangePower.Root.Phase (Hue)
open RankUnion (origin)
open HueDecode (counts first)
open XorArea (support)

def pattern (L : List Bool) : Flags
  | (false,false) => L[0]?.getD false
  | (true,false) => L[1]?.getD false
  | (true,true) => L[2]?.getD false
  | (false,true) => L[3]?.getD false

def keys (F : Flags) := [F (false,false),F (true,false),F (true,true),F (false,true)]

def Matches (s : State) :=
  origin s=clock0 ∧ counts s 6=base ∧ counts s 14=base

def Variation (C : Hue) :=
  ∃ f g : FiniteState, Matches f.toState ∧ Matches g.toState ∧
    flags f.toState 6=set (flags g.toState 6) C false ∧ flags g.toState 6 C=true ∧
    ∀ i, 6≤i → i≤14 → (support f.toState i).length=(support g.toState i).length+
      (if first clock0 6 C<i ∧ i≤first clock0 6 C+4 then 2 else 0)

theorem retrieve (F : Flags) : pattern (keys F)=F := by
  funext C
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> rfl

theorem Case.bits {f H T} (h : Case f H T) : HueEight.flags f.toState 6=pattern H := by
  rw [←h.flags]
  funext C
  unfold HueEight.flags
  rw [h.initial]
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> rfl

theorem all_asked (C : Hue) : request clock0 base base 6 14 C=true := by
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> decide

theorem varies {f g H J T U C} (h : Case f H T) (k : Case g J U)
    (he : keys (set (pattern J) C false)=H) (hp : pattern J C=true) : Variation C := by
  have ht : flags g.toState 6 C=true := by rw [k.bits,hp]
  have hf : flags f.toState 6=set (flags g.toState 6) C false := by
    rw [h.bits,k.bits,←he,retrieve]
  refine ⟨f,g,⟨h.initial,h.left,h.right⟩,⟨k.initial,k.left,k.right⟩,hf,ht,?_⟩
  intro i ha hz
  have hh := flip clock0 base base 6 14 i (flags g.toState 6) C
  have hw := asked.mp (all_asked C)
  have hs : need clock0 base base 6 14 i C=true ↔
      first clock0 6 C<i ∧ i≤first clock0 6 C+4 := by
    simp [mark,window,hw.1,hw.2.2]
  have hd : set (flags g.toState 6) C true=flags g.toState 6 :=
    (congrArg (set (flags g.toState 6) C) ht.symm).trans (unchanged _ _)
  simp only [hd,hs] at hh
  rw [←correct f.toState ha hz (by decide),←correct g.toState ha hz (by decide),
    h.initial,h.left,h.right,k.initial,k.left,k.right,hf]
  exact hh

theorem individual (C : Hue) : Variation C := by
  obtain ⟨x,y⟩ := C
  cases x <;> cases y
  · exact varies row4 row8 (by decide) (by decide)
  · exact varies row0 row1 (by decide) (by decide)
  · exact varies row2 row4 (by decide) (by decide)
  · exact varies row1 row2 (by decide) (by decide)

end LangtonsAnt.BlackCountBound.Sluice.HueEight
