import DuoShape
import PhaseFloor

/-!
# Pair occupation in one coordinate-parity class

Returns to the same class take a multiple of four steps. Trimming
both empty tails saves exactly three ambient queries when paying for
the affected class with its actual number of observations.
-/

namespace LangtonsAnt.RangePower.Root.Duo.HueClock
open Phase
noncomputable section
open scoped Classical

variable {C : Hue} {p q : Point} {s : State} {m n : Nat}

theorem freq_one (C : Hue) (s : State) :
    freq C s 1=if hue s.pos=C then 1 else 0 := by
  rw [freq,Mouth.tally_step]
  have hz : Mouth.tally (fun p => hue p=C) (step s) 0=0 := rfl
  rw [hz,Nat.zero_add]
  by_cases h : hue s.pos=C <;> simp [h]

theorem freq_add (C : Hue) (s : State) (n k : Nat) :
    freq C s (n+k)=freq C s n+freq C (run s n) k := Picket.Mesh.tally_add _ _ _ _

theorem cycle (s : State) : hue (run s 4).pos=hue s.pos := by
  let C := hue s.pos
  have h₁ := freq_add C s 1 4
  have h₂ := freq_add C s 4 1
  rw [complete_block,freq_one,ite_eq_left (show hue s.pos=C by rfl)] at h₁
  rw [complete_block,freq_one,show 4+1=1+4 by rfl,h₁] at h₂
  split at h₂
  · assumption
  · contradiction

theorem congruent (h : hue (run s n).pos=hue s.pos) : n%4=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 4≤n
    · rw [show n=n-4+4 by omega,run_add,cycle] at h
      have := ih (n-4) (by omega) h
      omega
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl|rfl
    · rfl
    · exact (change s h).elim
    · exact (change_two s h).elim
    · exact (change_three s h).elim

theorem tariff (h : hue p=hue q) : toll p q≤60 := by
  have he := (same_hue p q).mp h
  simp only [toll]
  split
  · omega
  · split <;> omega

theorem touched (hp : hue p=C) (hq : hue q=C) {z : Point} (hz : z∈[p,q]) :
    hue z=C := by
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hp
  · rwa [List.mem_singleton.mp hz]

theorem tight (hc : seek m 0 0 0 Profile.white=true) (hp : hue p=C) (hq : hue q=C)
    (s : State) (n : Nat) :
    24*inside [p,q] s n≤20*freq C s n+45 := by
  induction n generalizing s with
  | zero => rw [show inside [p,q] s 0=0 by rfl];omega
  | succ n ih =>
    by_cases hs : s.pos∈[p,q]
    · by_cases he : (run s n).pos∈[p,q]
      · have ht := congruent ((touched hp hq he).trans (touched hp hq hs).symm)
        have hu := class_floor C s n
        have hv := (envelope_of hc p q s (n+1)).2.2.2.1
        have := tariff (hp.trans hq.symm)
        rw [freq_add,freq_one,ite_eq_left (touched hp hq he)]
        omega
      · have hz : inside [p,q] (run s n) 1=0 := by
          rw [inside,Mouth.tally_step,ite_eq_right he]
          rfl
        have := ih s
        rw [Adaptive.split,hz,freq_add]
        omega
    · have hz : inside [p,q] s 1=0 := by
        rw [inside,Mouth.tally_step,ite_eq_right hs]
        rfl
      have := ih (run s 1)
      rw [Nat.add_comm n 1,Adaptive.split,hz,freq_add]
      omega

end
end LangtonsAnt.RangePower.Root.Duo.HueClock
