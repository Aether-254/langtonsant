import BilateralPairs

/-!
# Extending a simultaneous phase pair

A forward step advances the forward phase by one, but must decrease
the backward phase by one. It extends the interval precisely when
these two prescribed colors still complement one another. This is a
word-level condition once we have a simultaneous pair at time zero.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

variable {s : State} {i j n m : Nat}

theorem Cycle.residue (h : Cycle s i) (g : Cycle s j) : i%104=j%104 := by
  let q := (j+104-i%104)%104
  by_cases he : q=0
  · unfold q at he
    omega
  apply False.elim
  apply highwaySeed_minimal_read_period q (by omega) (by unfold q;omega)
  intro k
  have a := (h (104-i%104+k)).symm.trans (g (104-i%104+k))
  rw [highwaySeed_exact_reads,highwaySeed_exact_reads]
  unfold certifiedColor at a ⊢
  rw [show (i+(104-i%104+k))%104=k%104 by omega,
      show (j+(104-i%104+k))%104=(k+q)%104 by unfold q;omega] at a
  exact a.symm

theorem Cycle.short (h : Cycle s i) : Cycle s (i%104) := by
  intro k
  rw [h]
  unfold certifiedColor
  rw [show (i%104+k)%104=(i+k)%104 by omega]

theorem Cycle.tail (hi : i<104) (h : Cycle s i) : Tail s :=
  tail_of_cycle (law hi h) h (by omega)

theorem reverse_after (s : State) (n : Nat) :
    run (reverseC (run s n)) n=reverseC s := by
  simpa only [Nat.zero_add,run_zero] using run_reverseC_run s 0 n

theorem rewind_cycle (h : Cycle (reverseC (run s n)) j) :
    Cycle (reverseC s) (j+n) := by
  intro k
  have a := h (n+k)
  rw [← read_after,reverse_after,← Nat.add_assoc] at a
  exact a

def Streak (i j n : Nat) :=
  ∀ k : Fin (n+1), (!certifiedColor (i+k.val))=certifiedColor (j+104-k.val)

instance (i j n : Nat) : Decidable (Streak i j n) := by unfold Streak;infer_instance

theorem Streak.shorten (h : Streak i j n) (hm : m≤n) : Streak i j m :=
  fun k => h ⟨k.val,by omega⟩

theorem reverse_suffix (hf : Cycle s i) (hb : Cycle (reverseC s) j)
    (hn : n≤27) (he : Streak i j n) :
    Cycle (reverseC (run s n)) ((j+104-n)%104) := by
  intro k
  by_cases hk : k≤n
  · have h := read_reverseC_run s (n-k) k
    rw [show n-k+k=n by omega,hf] at h
    have a : (!certifiedColor (i+(n-k)))=certifiedColor (j+104-(n-k)) :=
      he ⟨n-k,by omega⟩
    rw [h,a]
    unfold certifiedColor
    rw [show (j+104-(n-k))%104=((j+104-n)%104+k)%104 by omega]
  · have h := read_after (reverseC (run s n)) n (k-n)
    rw [reverse_after,hb,show n+(k-n)=k by omega] at h
    rw [← h]
    unfold certifiedColor
    rw [show (j+(k-n))%104=((j+104-n)%104+k)%104 by omega]

theorem connected (hi : i<104) (hj : j<104) (h : Twin s i j) (n : Nat) :
    Overlap s n ↔ n≤27 ∧ Streak i j n := by
  constructor
  · intro hs
    obtain ⟨u,hu⟩ := cycle_of_tail hs.2
    have e := h.2.residue (rewind_cycle hu)
    have hn := upper hs
    refine ⟨hn,?_⟩
    intro k
    have hk := read_reverseC_run s k.val (n-k.val)
    rw [show k.val+(n-k.val)=n by omega,hu,h.1] at hk
    rw [← hk]
    unfold certifiedColor
    rw [show (u+(n-k.val))%104=(j+104-k.val)%104 by omega]
  · rintro ⟨hn,he⟩
    exact ⟨h.1.tail hi,(reverse_suffix h.1 h.2 hn he).tail (by omega)⟩

theorem encounter (h : Overlap s n) :
    ∃ i j, i<104 ∧ j<104 ∧ Twin s i j := by
  obtain ⟨i,hi⟩ := cycle_of_tail h.1
  obtain ⟨j,hj⟩ := cycle_of_tail h.2
  exact ⟨i%104,(j+n)%104,by omega,by omega,hi.short,(rewind_cycle hj).short⟩

theorem pullback (s : State) :
    reverseC (run (reverseC s) 1)=before s := by
  have h := step_reverseC_step (before s)
  rw [undo] at h
  change reverseC (step (reverseC s))=_
  rw [h,reverseC_involutive]

theorem restore (s : State) (n : Nat) : run (before s) (n+1)=run s n := by
  rw [Nat.add_comm,run_add]
  change run (step (before s)) n=_
  rw [undo]

def Maximal (s : State) (n : Nat) :=
  Overlap s n ∧ ¬Overlap s (n+1) ∧ ¬Overlap (before s) (n+1)

def Stop (i j n : Nat) :=
  (n≤27 ∧ Streak i j n) ∧ ¬(n+1≤27 ∧ Streak i j (n+1))

instance (i j n : Nat) : Decidable (Stop i j n) := by unfold Stop;infer_instance

theorem Stop.end_at (h : Stop i j n) {m : Nat} :
    (m≤27 ∧ Streak i j m) ↔ m≤n := by
  constructor
  · rintro ⟨ha,hb⟩
    apply Nat.le_of_not_gt
    intro he
    exact h.2 ⟨by omega,hb.shorten (by omega)⟩
  · intro e
    exact ⟨Nat.le_trans e h.1.1,h.1.2.shorten e⟩

theorem maximal_iff (hi : i<104) (hj : j<104) (h : Twin s i j) (n : Nat) :
    Maximal s n ↔ Stop i j n ∧ ¬Streak j i 1 := by
  have hb : Twin (reverseC s) j i := ⟨h.2,by rw [reverseC_involutive];exact h.1⟩
  have hx : Tail (before s) ↔ Streak j i 1 := by
    have he := connected hj hi hb 1
    rw [Overlap,pullback,and_iff_right (h.2.tail hj),and_iff_right (by decide : 1≤27)] at he
    exact he
  have hy (hn : Overlap s n) : Overlap (before s) (n+1) ↔ Streak j i 1 := by
    rw [Overlap,restore,and_iff_left hn.2,hx]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨(connected hi hj h _).mp a,fun e => b ((connected hi hj h _).mpr e)⟩,
      fun e => c ((hy a).mpr e)⟩
  · rintro ⟨⟨a,b⟩,c⟩
    have hn := (connected hi hj h n).mpr a
    exact ⟨hn,fun e => b ((connected hi hj h _).mp e),fun e => c ((hy hn).mp e)⟩

end LangtonsAnt.Bilateral
