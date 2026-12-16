import QuietLocalSupport

/-!
# A transition budget that omits surplus visits

r is the Hamming distance between the two endpoints, hence
the number of sites with odd visit multiplicity. Of m distinct
sites, each odd site consumes one slot, each even site two.
A remainder n−(2m−r) is not needed for the paired mask bound.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open Pigment
open Pigment.Prism (span)
open HueMarks (Word mask cost)
open HuePair (parity combine)
open HueMirror (representative)

def width (s : State) (a n : Nat) := Chronicle.total (run s a) n

def slots (s : State) (a n : Nat) := 2*width s a n-cost (run s a) n

def weight (w : Word) := (parity w).count true+2*(parity w).count false

def tape (s : State) (a n : Nat) := representative (Ledger.tape (run s a) n)

variable {s : State} {a n : Nat} {w : Word}

theorem kept (s : State) (a n : Nat) : tape s a n∈HueMirror.tint n false :=
  HueMirror.selected.mpr
    ⟨HueMirror.included (HueMarks.physical _ _),HueMirror.white _⟩

theorem valid (s : State) (a n : Nat) : (tape s a n).length=n :=
  Prism.width (HueMirror.selected.mp (kept s a n)).1

theorem span_eq (s : State) (a n : Nat) : span (tape s a n)=width s a n := by
  rw [tape,HueMirror.same_span (HueMarks.physical _ _),Prism.length]
  rfl

theorem jumps (s : State) (a n : Nat) :
    (parity (tape s a n)).count true=cost (run s a) n := by
  rw [parity,valid,tape,HuePair.equal (HueMirror.recovered (run s a) n),HuePair.odd_count]

theorem parts (s : State) (a n : Nat) :
    cost (run s a) n+(parity (tape s a n)).count false=width s a n := by
  rw [←jumps,HuePair.parts,HuePair.width,span_eq]

theorem weight_eq (s : State) (a n : Nat) : weight (tape s a n)=slots s a n := by
  rw [weight,jumps,slots]
  have := parts s a n
  omega

theorem positive (s : State) (a : Nat) (hn : 0<n) : 0<width s a n := by
  have hx : (run (run s a) 0).pos∈footprint s a n :=
    Chronicle.mem_sites.mpr ⟨0,hn,rfl⟩
  exact List.length_pos_of_mem hx

theorem limits (s : State) (a n : Nat) :
    width s a n≤slots s a n ∧ slots s a n≤n ∧
      slots s a n+cost (run s a) n=2*width s a n := by
  have hh : weight (tape s a n)≤n := HuePair.used (HueMirror.selected.mp (kept s a n)).1
  rw [weight_eq] at hh
  have hp := parts s a n
  unfold slots at *
  omega

theorem empty (s : State) (a : Nat) : width s a 0=0 ∧ slots s a 0=0 := by
  exact ⟨rfl,Nat.eq_zero_of_le_zero (limits s a 0).2.1⟩

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
