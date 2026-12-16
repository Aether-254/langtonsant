import SignKinkWest

/-!
# The eight initial snapshots

At each offset 0≤r≤7 the initial board is white strictly west
of (−14,9) in lexicographic order, but black at (−14,10).
Its color at (−14,9) distinguishes two cancellation lengths.
-/

namespace LangtonsAnt.SignTrace.Kink

def seed (r : Nat) := run blank (7377+r)

def Guard (r : Nat) (s : PackedState) :=
  s.bits%2^6473=0 ∧ s.toState.board (-14,10)=true ∧
    s.toState.board (-14,9)=decide (r<7)

instance (r : Nat) (s : PackedState) : Decidable (Guard r s) := by
  unfold Guard;infer_instance

def inspect (r : Nat) :=
  match packedRun r mark7377 with
  | some s => decide (Guard r s)
  | none => false

theorem check : ∀ r : Fin 8, inspect r.val=true := by decide +kernel

theorem guard {r : Nat} (hr : r<8) : ∃ s, s.toState=seed r ∧ Guard r s := by
  have hh : inspect r=true := check ⟨r,hr⟩
  rw [inspect] at hh
  cases he : packedRun r mark7377 with
  | none => rw [he] at hh;contradiction
  | some s =>
    rw [he] at hh
    have ht := packedRun_sound he
    rw [snapshot,←run_add] at ht
    exact ⟨s,ht,of_decide_eq_true hh⟩

theorem low_clear {b : Nat} (hb : b%2^6473=0) {q : Point} (hq : West q) :
    packedBoard b q=false := by
  rw [packedBoard]
  split
  · rename_i hin
    have hi : bitIndex q<6473 := by
      unfold InBox at hin
      unfold West at hq
      unfold bitIndex
      omega
    have hw := Nat.testBit_mod_two_pow b 6473 (bitIndex q)
    rw [hb,decide_eq_true hi,Bool.true_and] at hw
    rw [←hw]
    simp
  rfl

variable {r : Nat}

theorem clear (hr : r<8) {q : Point} (hq : West q) : (seed r).board q=false := by
  obtain ⟨s,hs,hg⟩ := guard hr
  rw [←hs]
  exact low_clear hg.1 hq

theorem boundary (hr : r<8) :
    (seed r).board (-14,10)=true ∧ (seed r).board (-14,9)=decide (r<7) := by
  obtain ⟨s,hs,hg⟩ := guard hr
  rw [←hs]
  exact hg.2

theorem last (hr : r<8) :
    (seed r).board (run blank 9976).pos=true ∧
      ∀ j, 9977≤j → (seed r).board (run blank j).pos=false := by
  rw [←Oblique.Clock.landed9976]
  exact ⟨(boundary hr).1,fun _ hj => clear hr (forever _ hj)⟩

end LangtonsAnt.SignTrace.Kink
