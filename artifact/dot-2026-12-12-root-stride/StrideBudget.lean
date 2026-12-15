import StrideScan

/-!
# Soundness of the strided scan

At a sample, a new key costs one of the proposed covering sites.
The proposed list can have repetitions; no assumptions on unqueried
coordinates or on the distances between chosen sites enter the proof.
-/

namespace LangtonsAnt.RangePower.Root.Stride

def Pending (A : List Point) (s : State) (T m : Nat) :=
  ∀ i≤m, T≤4*i → (run s (4*i-T)).pos∈A

variable {s : State} {t : Tape} {W : List Nat} {A : List Point} {n T m k : Nat}

theorem Pending.here (h : Pending A s T m) (ht : T≤4*m) (hf : T%4=0) :
    s.pos∈A := by
  have := h (T/4) (by omega) (by omega)
  rwa [show 4*(T/4)-T=0 by omega,run_zero] at this

theorem Pending.next (h : Pending A s T m) : Pending A (step s) (T+1) m := by
  intro i hi he
  have ht := h i hi (by omega)
  rw [show 4*i-T=1+(4*i-(T+1)) by omega,run_add] at ht
  exact ht

theorem sound (hc : scan n W t=true) (hg : t.Good s) (ha : A.length≤3)
    (hw : Budget A W) (hT : T+n=56) (ht : T≤4*m) (hm : 4*m≤56)
    (hp : Pending A s T m) : m+1<5*A.length := by
  induction n generalizing W s t T with
  | zero =>
    rw [scan,decide_eq_true_eq] at hc
    have := Nat.le_trans (hw.put hg (hp.here ht (by omega))).bound ha
    omega
  | succ n ih =>
    have hu : Budget A (update (n+1) W t) := by
      rw [update]
      split
      · exact hw.put hg (hp.here ht (by omega))
      · exact hw
    have hl := hu.bound
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with he|⟨he,hs⟩
    · omega
    by_cases hf : T=4*m
    · omega
    exact ih (hg.check hs) hg.advance hu (by omega) (by omega) hp.next

theorem origin (hc : scan 56 [] Profile.white=true)
    (hg : Profile.white.Good s) (ha : A.length≤3)
    (h : Covers A s (m+1)) (hm : 4*m≤56) : m+1<5*A.length :=
  sound hc hg ha (Nat.zero_le _) (T:=0) rfl (Nat.zero_le _) hm
    (fun i hi _ => h i (by omega))

end LangtonsAnt.RangePower.Root.Stride
