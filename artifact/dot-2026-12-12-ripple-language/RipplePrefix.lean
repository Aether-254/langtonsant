import RippleMeter

/-!
# Finite dependence of the signal decoder

The meter at n uses only a horizon of n+2 bits (indices zero
through n+1). Nothing in the stopping tests requires consulting the
rest of the stream.
-/
namespace LangtonsAnt.Ripple

def Same (w u : Nat → Bool) (n : Nat) := ∀ i, i<n → w i=u i

variable {w u x y : Nat → Bool} {m n : Nat}

theorem Same.limit (h : Same w u n) (h' : m≤n) : Same w u m :=
  fun i hi => h i (by omega)

theorem Same.pos (h : Same w u n) : wordPos w n=wordPos u n :=
  congrArg Prod.fst (wordTrace_congr h)

theorem Same.roll_invoice (h : Same w u n) :
    roll w n=roll u n ∧ invoice w n=invoice u n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ht := h.limit (Nat.le_succ n)
    obtain ⟨hr,hi⟩ := ih ht
    simp only [roll,invoice,ht.pos,hr,hi,h n (by omega),and_self]

theorem Same.bill_eq (h : Same w u n) : bill w n=bill u n :=
  congrArg List.length h.roll_invoice.2

theorem Same.guess_eq (h : Same x y (n+2)) (k : Bool) :
    Same (guess x k) (guess y k) n := by
  intro i hi
  simp only [guess,delta,h i (by omega),h (i+2) (by omega)]

theorem Same.estimate_eq (h : Same x y (n+2)) : estimate x n=estimate y n := by
  rw [estimate,estimate,(h.guess_eq false).bill_eq,(h.guess_eq true).bill_eq]

theorem Same.recover (ha : x 0=y 0) (hb : x 1=y 1) {k : Bool}
    (h : Same (guess x k) (guess y k) n) : Same x y (n+2) := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | j + 2 =>
      have hj := ih j (by omega) (by omega)
      have he := h j (by omega)
      simp only [guess,delta,hj] at he
      revert he
      cases k <;> cases y j <;> cases x (j+2) <;> cases y (j+2) <;> decide

theorem right_guess (s : State) :
    guess (signal s) (key s)=readColor (canonical (step s)) := by
  funext i
  simp only [guess,delta,canonical,normalize_readColor,← Ripple.read]
  have hr : run (step s) i=run s (i+1) := by
    rw [Nat.add_comm i 1,run_add]; rfl
  simp only [readColor,hr]

theorem left_guess (s : State) :
    guess (signal s) (!key s)=readColor (canonical (step (negative s))) := by
  rw [← right_guess,negative_key,show signal (negative s)=signal s from funext (negative_signal s)]

end LangtonsAnt.Ripple
