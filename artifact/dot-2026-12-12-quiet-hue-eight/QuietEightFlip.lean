import QuietEightDecode

/-!
# Which flags can affect a particular snapshot?

Only positive ties in a repeated channel's interior window
matter. Changing just one relevant flag from true to false
increases the total by exactly two. This is a statement about
the decoder, not that all flag assignments are realizable.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RangePower.Root.Phase (Hue)
open HueDecode (Clock Counts first middle)

def set (F : Flags) (C : Hue) (b : Bool) : Flags := fun D => if D=C then b else F D

variable {o : Clock} {A B : Counts} {a z i : Nat} {C : Hue} {F G : Flags}

theorem mark :
    need o A B a z i C=true ↔ window o a z i C=true ∧ A C=B C ∧ 0<A C := by
  simp [need]

theorem asked :
    request o A B a z C=true ↔ first o a C+4<z ∧ A C=B C ∧ 0<A C := by
  simp [request,repeated]

theorem needed (h : need o A B a z i C=true) :
    request o A B a z C=true ∧ first o a C<i ∧ i≤first o a C+4 := by
  obtain ⟨hw,hb⟩ := mark.mp h
  have ht : first o a C<i ∧ i≤first o a C+4 ∧ first o a C+4<z := of_decide_eq_true hw
  exact ⟨asked.mpr ⟨ht.2.2,hb⟩,ht.1,ht.2.1⟩

theorem first_use (h : request o A B a z C=true) :
    need o A B a z (first o a C+1) C=true := by
  obtain ⟨hw,hb⟩ := asked.mp h
  exact mark.mpr ⟨decide_eq_true (by omega),hb⟩

theorem agreement (h : need o A B a z i C=true → F C=G C) :
    read o A B a z i F C=read o A B a z i G C := by
  by_cases he : F C=G C
  · simp [read,he]
  by_cases hw : window o a z i C=true
  · by_cases ht : A C=B C
    · have hz : A C=0 := by
        by_cases hp : 0<A C
        · exact (he (h (mark.mpr ⟨hw,ht,hp⟩))).elim
        omega
      have hb : B C=0 := ht.symm.trans hz
      simp [read,middle,hz,hb]
    simp [read,middle,ht]
  simp [read,hw]

theorem agree (h : ∀ C, need o A B a z i C=true → F C=G C) :
    answer o A B a z i F=answer o A B a z i G :=
  congrArg HueDecode.sum (funext (fun C => agreement (h C)))

theorem local_flip (o : Clock) (A B : Counts) (a z i : Nat) (F : Flags) (C D : Hue) :
    read o A B a z i (set F C false) D=read o A B a z i (set F C true) D+
      (if D=C ∧ need o A B a z i C=true then 2 else 0) := by
  by_cases hc : D=C
  · subst D
    by_cases he : need o A B a z i C=true
    · obtain ⟨hw,ht,hp⟩ := mark.mp he
      have hi := (needed he).2.1
      simp [read,he,hw,show ¬i≤first o a C by omega,set]
      simpa [ht,show 0<B C by omega] using HueDecode.middle_gap (A C) (B C)
    rw [ite_eq_right (by simp [he] : ¬(C=C ∧ need o A B a z i C=true)),Nat.add_zero]
    exact agreement (fun hh => (he hh).elim)
  simp [read,set,hc]

theorem flip (o : Clock) (A B : Counts) (a z i : Nat) (F : Flags) (C : Hue) :
    answer o A B a z i (set F C false)=answer o A B a z i (set F C true)+
      (if need o A B a z i C then 2 else 0) := by
  have h₁ := local_flip o A B a z i F C (false,false)
  have h₂ := local_flip o A B a z i F C (false,true)
  have h₃ := local_flip o A B a z i F C (true,false)
  have h₄ := local_flip o A B a z i F C (true,true)
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> simp [answer,HueDecode.sum] at h₁ h₂ h₃ h₄ ⊢ <;> omega

end LangtonsAnt.BlackCountBound.Sluice.HueEight
