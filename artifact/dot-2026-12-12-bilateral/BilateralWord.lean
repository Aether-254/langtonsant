import OnsetCases
import TimeReversal

/-!
# A sharp upper bound for the common part of two standard tails

The forward run starts at time 0. The backward run starts at
reverseC of the forward state at time n. The shared observations are
at times 0 through n inclusive: n+1 complemented read pairs and n
edges. No condition on either board is required for the obstruction.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset

def Cycle (s : State) (i : Nat) := ∀ k, readColor s k=certifiedColor (i+k)

def Tail (s : State) : Prop :=
  Physical s 0 ∧ ∃ U v, StandardHighwayFrom s U v

def Overlap (s : State) (n : Nat) :=
  Tail s ∧ Tail (reverseC (run s n))

variable {s : State} {n i j : Nat} {v : Point}

theorem cycle_of_tail (h : Tail s) : ∃ i, Cycle s i := by
  obtain ⟨hp,U,v,hs⟩ := h
  obtain ⟨t,u,ht,hc,_⟩ := minima hs
  have ht₀ : t=0 := by
    obtain ⟨q,w,hq,hw⟩ := hp.1
    have := ht.2 0 q hq w hw
    omega
  have hu := (gap ht hc).2
  obtain ⟨w,h⟩ := hc.1
  have hh := canonical_here hp h
  refine ⟨104-u,?_⟩
  intro k
  rw [← hh.reads_periodic (n:=k) (Nat.zero_le _),
    show k+104=u+(104-u+k) by omega,h.2,standardColor_eq_certifiedColor]

theorem tail_of_cycle (h : HighwayFrom s 0 104 v) (hc : Cycle s i) (hi : i≤104) :
    Tail s := by
  refine ⟨⟨⟨104,v,by decide,h⟩,fun _ _ _ _ _ => Nat.zero_le _⟩,
    104-i,v,⟨fun j _ => h j (Nat.zero_le _),?_⟩⟩
  intro k
  rw [hc,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show (i+(104-i+k))%104=k%104 by omega]

def code (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => 2*code f m+(if f m then 1 else 0)

theorem same_code (f g : Nat → Bool) (m : Nat) (h : ∀ a, a<m → f a=g a) :
    code f m=code g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [code,code,ih (fun a ha => h a (by omega)),h m (by omega)]

def direct (i : Nat) := code (fun k => certifiedColor (i+k)) 28
def mirror (j : Nat) := code (fun k => !certifiedColor (j+(27-k))) 28

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem unique_window : ∀ i j : Fin 104,
    direct i.val=mirror j.val → i.val=49 ∧ j.val=49 := by decide +kernel

theorem window (hf : Cycle s i) (hb : Cycle (reverseC (run s n)) j)
    (u w : Nat) (he : u+27+w=n) : (i+u)%104=49 ∧ (j+w)%104=49 := by
  apply unique_window ⟨(i+u)%104,by omega⟩ ⟨(j+w)%104,by omega⟩
  change direct ((i+u)%104)=mirror ((j+w)%104)
  unfold direct mirror
  apply same_code
  intro a ha
  have h := read_reverseC_run s (u+a) (w+(27-a))
  rw [show u+a+(w+(27-a))=n by omega,hb,hf] at h
  rw [show certifiedColor ((i+u)%104+a)=certifiedColor (i+(u+a)) by
      unfold certifiedColor;rw [show ((i+u)%104+a)%104=(i+(u+a))%104 by omega],
    show certifiedColor ((j+w)%104+(27-a))=certifiedColor (j+(w+(27-a))) by
      unfold certifiedColor;rw [show ((j+w)%104+(27-a))%104=(j+(w+(27-a)))%104 by omega],
    h,Bool.not_not]

theorem upper (h : Overlap s n) : n≤27 := by
  obtain ⟨i,hf⟩ := cycle_of_tail h.1
  obtain ⟨j,hb⟩ := cycle_of_tail h.2
  apply Nat.le_of_not_gt
  intro he
  have hx := (window hf hb 0 (n-27) (by omega)).1
  have hy := (window hf hb 1 (n-28) (by omega)).1
  omega

theorem extremal_cycles (h : Overlap s 27) :
    Cycle s 49 ∧ Cycle (reverseC (run s 27)) 49 := by
  obtain ⟨i,hf⟩ := cycle_of_tail h.1
  obtain ⟨j,hb⟩ := cycle_of_tail h.2
  obtain ⟨a,b⟩ := window hf hb 0 0 (by decide)
  constructor
  · intro k
    rw [hf]
    unfold certifiedColor
    rw [show (i+k)%104=(49+k)%104 by omega]
  · intro k
    rw [hb]
    unfold certifiedColor
    rw [show (j+k)%104=(49+k)%104 by omega]

end LangtonsAnt.Bilateral
