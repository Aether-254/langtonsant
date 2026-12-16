import QuietEightFlip

/-!
# Reading flags back from total Hamming counts

The four heights can combine at an individual snapshot.
Nevertheless one answer immediately after each requested
channel's first query suffices to distinguish all requested
flag values: earlier requests have already been distinguished
and no later request has an active window.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RangePower.Root.Phase (Hue)
open HueDecode (Clock Counts first)

def Same (o : Clock) (A B : Counts) (a z : Nat) (F G : Flags) :=
  ∀ C, request o A B a z C=true → F C=G C

def Across (o : Clock) (A B : Counts) (a z : Nat) (F G : Flags) :=
  ∀ i, a≤i → i≤z → answer o A B a z i F=answer o A B a z i G

variable {o : Clock} {A B : Counts} {a z i : Nat} {C D : Hue} {F G : Flags}

theorem unique (h : first o a C=first o a D) : C=D := by
  have hc := (HueDecode.range o a C).2.2
  have hd := (HueDecode.range o a D).2.2
  have hh := hc.symm.trans ((congrArg (fun t => t%4) h).trans hd)
  exact (index o C).symm.trans (by rw [hh,index])

theorem unchanged (F : Flags) (C : Hue) : set F C (F C)=F := by
  funext D
  by_cases he : D=C <;> simp [set,he]

theorem detect (hc : need o A B a z i C=true)
    (h : ∀ D, D≠C → need o A B a z i D=true → F D=G D)
    (he : answer o A B a z i F=answer o A B a z i G) : F C=G C := by
  have hh : answer o A B a z i (set F C (F C))=answer o A B a z i (set F C (G C)) := by
    rw [unchanged,he]
    apply agree
    intro D hd
    by_cases hx : D=C
    · simp [set,hx]
    simp [set,hx,h D hx hd]
  have ht := flip o A B a z i F C
  rw [ite_eq_left hc] at ht
  cases hf : F C <;> cases hg : G C <;> rw [hf,hg] at hh <;> first | rfl | omega

theorem infer (h : ∀ C, request o A B a z C=true →
    answer o A B a z (first o a C+1) F=answer o A B a z (first o a C+1) G) :
    Same o A B a z F G := by
  have aux (k : Nat) : ∀ C, first o a C=k → request o A B a z C=true → F C=G C := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro C he hc
      apply detect (first_use hc) _ (h C hc)
      intro D hn hd
      have ht := needed hd
      have hh : first o a D≠first o a C := fun hw => hn (unique hw)
      exact ih (first o a D) (by omega) D rfl ht.1
  exact fun C => aux _ C rfl

theorem equivalent : Across o A B a z F G ↔ Same o A B a z F G := by
  constructor
  · intro h
    apply infer
    intro C hc
    have ht := HueDecode.range o a C
    have hs := (asked.mp hc).1
    exact h _ (by omega) (by omega)
  intro h i _ _
  exact agree (fun C hh => h C (needed hh).1)

end LangtonsAnt.BlackCountBound.Sluice.HueEight
