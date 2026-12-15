import RippleDeadline
import RippleExact

/-!
# A terminating exact worst-case key deadline, for all caps

Search the paired collision predicate in order and stop at the first
negative answer. The logarithmic coverage inequality gives a fuel
bound; this bound does not assert that the computation is fast.
-/
namespace LangtonsAnt.Ripple.Hunt

def firstMiss (A B : Nat) : Nat → Nat → Nat
  | 0,i => i
  | f+1,i => if seek A B i then firstMiss A B f (i+1) else i

def ceiling (A B : Nat) := 2^((A+B+25)/4+1)

def limit (A B : Nat) := firstMiss A B (ceiling A B) 0

def deadline (m : Nat) := limit m m+2

variable {A B m n i f N : Nat}

theorem outside (A B : Nat) : seek A B (ceiling A B)=false := by
  cases e : seek A B (ceiling A B) with
  | false => rfl
  | true =>
    obtain ⟨a,b,ha,hb,hp,hk⟩ := seek_boards.mp e
    have ht := (mixed_budget ha hb hp hk).2
    rw [ceiling,Nat.log2_two_pow] at ht
    omega

theorem first_miss (hf : seek A B (i+f)=false) (hi : i≤n) :
    seek A B n=false ↔ firstMiss A B f i ≤ n := by
  induction f generalizing i with
  | zero =>
    rw [Nat.add_zero] at hf
    rw [firstMiss,iff_true_intro hi]
    cases e : seek A B n with
    | false => simp
    | true => have := seek_shorter e hi; simp [hf] at this
  | succ f ih =>
    rw [firstMiss]
    split
    · rename_i he
      by_cases h : i=n
      · subst n
        have h₀ : i+1 ≤ firstMiss A B f (i+1) := by
          have low (g t : Nat) : t ≤ firstMiss A B g t := by
            induction g generalizing t with
            | zero => exact Nat.le_refl t
            | succ j hj =>
              rw [firstMiss]; split
              · exact Nat.le_trans (Nat.le_succ _) (hj (t+1))
              · exact Nat.le_refl t
          exact low _ _
        rw [he]
        simp; omega
      · exact ih (i:=i+1) (by rwa [show i+1+f=i+(f+1) by omega]) (by omega)
    · rename_i he
      rw [iff_true_intro hi]
      cases e : seek A B n with
      | false => simp
      | true => exact False.elim (he (seek_shorter e hi))

theorem limit_iff : seek A B n=false ↔ limit A B≤n :=
  first_miss (i:=0) (f:=ceiling A B) (by rw [Nat.zero_add];exact outside A B) (Nat.zero_le _)

theorem earliest : Enough m N ↔ deadline m ≤ N := by
  by_cases he : N<2
  · constructor
    · intro h
      obtain ⟨a,ha,_⟩ := short (fun _ => false) true m (by omega : N≤2)
      have hh := h a ha
      rw [no_short _ _ (by omega : N≤2)] at hh
      contradiction
    · unfold deadline; omega
  · have hh := enough_iff (m:=m) (n:=N-2)
    rw [show N-2+2=N by omega,limit_iff] at hh
    rw [hh,deadline]
    omega

theorem exact_length (m N : Nat) :
    (∀ s : State, Light s m → identify (sample (signal s) N) m=some (key s)) ↔
      deadline m≤N := by
  simp only [identify_sample]
  exact earliest

end LangtonsAnt.Ripple.Hunt
