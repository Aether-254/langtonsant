import QuietLocalBits

/-!
# Region-adapted coding of a physical bracket

One ordinal decodes the whole packet. Local distances, query
coincidences and memberships use only the ordinal and public
parameters. Full distances also require the left total.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open HueMarks (Key cost)

def Codec (n K : Nat) (P : State → Nat → Prop) :=
  ∃ readKey : Nat → Key, ∀ (s : State) (a : Nat), P s a →
    ∃ v<K, Decodes s a n (readKey v)

variable {s : State} {a n d t k b K : Nat} {P : State → Nat → Prop}

theorem codec (h : size n d t k≤K) (hf : ∀ s a, P s a → Fits s a n d t k) :
    Codec n K P := by
  refine ⟨fetch n d t k,?_⟩
  intro s a hs
  obtain ⟨v,hv,he⟩ := packed (hf s a hs)
  exact ⟨v,Nat.lt_of_lt_of_le hv h,he⟩

theorem all_caps (n d : Nat) (h : 7*k+5*b≤2*t) :
    Codec n (2^(min (2*d) (t-b)-1)) (fun s a => Fits s a n d t k) :=
  codec (combined n d h) (fun _ _ hx => hx)

theorem distinct (n d : Nat) :
    Codec n (2^(2*d-1)) (fun s a => width s a n≤d) := by
  apply codec (distinct_bits n d n n)
  intro s a ha
  exact ⟨ha,(limits s a n).2.1,Nat.le_trans (bounds s a n).2 (limits s a n).2.1⟩

theorem reduced (n : Nat) (h : 7*k+5*b≤2*t) :
    Codec n (2^(t-1-b)) (fun s a => slots s a n≤t ∧ bill s a n≤k) := by
  apply codec (reduced_bits n n h)
  intro s a ha
  exact ⟨Nat.le_trans (limits s a n).1 (limits s a n).2.1,ha⟩

theorem rebated (h : 7*k+5*b≤2*n) :
    Codec n (2^(n-1-b))
      (fun s a => cost s a+cost s (a+n)≤k+2*rebate s a n) := by
  apply codec (reduced_bits n n h)
  intro s a ha
  exact ⟨Nat.le_trans (limits s a n).1 (limits s a n).2.1,
    (limits s a n).2.1,budget.mpr ha⟩

theorem quarter (n t : Nat) :
    Codec n (2^(t-1-t/20)) (fun s a => slots s a n≤t ∧ bill s a n≤t/4) :=
  reduced n (by omega)

theorem empty_bracket : Codec 0 1 (fun _ _ => True) := by
  apply codec (Nat.le_of_eq (zero 0 0 0))
  intro s a _
  have := limits s a 0
  have := bounds s a 0
  unfold Fits
  omega

theorem ranges (hn : 0<n) (hf : Fits s a n d t k) (h : 7*k+5*b≤2*t) :
    0<d ∧ 0<t ∧ 2*d-1+1=2*d ∧ t-1-b+(b+1)=t ∧
      min (2*d) (t-b)-1+1=min (2*d) (t-b) := by
  have := positive s a hn
  have := limits s a n
  unfold Fits at hf
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
