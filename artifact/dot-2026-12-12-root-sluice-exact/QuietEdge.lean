import QuietStored

/-!
# A deterministic quiet successor

The least-ink predictor guesses white on a fresh position and
the forced read on a return. A black miss is exactly an error
of the forward predictor. Given its proposed successor, a
black eviction is exactly an error of the reversed predictor.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Scribe (guess)
open Pigment.Ledger (tape)

def successor (x : List Bool) := x.tail ++ [guess x]
def accepts (x : List Bool) := guess (reverseBits (successor x)) == !(shade x)

variable {s : State} {W j t : Nat} {x : List Bool}

theorem shifted (s : State) (j W : Nat) :
    readColor (run s j) W=readColor s (j+W) := by
  simp only [readColor,run_add]

theorem miss (s : State) (j W : Nat) :
    guess (readSuffix s W (j+W))≠readColor s (j+W) ↔ cacheMissBit s W (j+W)=true := by
  rw [←Lexicon.repr,Nat.add_sub_cancel]
  have ht := Pigment.Scribe.error (run s j) W
  rw [shifted] at ht
  rw [ht,TwoWay.missed,Pigment.Scribe.Hit,and_comm]
  apply and_congr_left
  intro hf
  rw [←hf.untoggled,shifted]

theorem correct (s : State) (ht : W≤t) :
    guess (readSuffix s W t)=readColor s t ↔ cacheMissBit s W t=false := by
  have he := miss s (t-W) W
  rw [Nat.sub_add_cancel ht] at he
  simpa using not_congr he

theorem append (s : State) (ht : W≤t) :
    readSuffix s W t ++ [readColor s t]=
      readColor s (t-W)::readSuffix s W (t+1) := by
  have hh := Pigment.Ledger.tape_step (run s (t-W)) W
  rw [Pigment.Gloss.tape_succ,shifted,Nat.sub_add_cancel ht] at hh
  rw [←Lexicon.repr,←Lexicon.repr,show t+1-W=t-W+1 by omega,run_succ]
  exact hh

theorem advance (hW : 0<W) (ht : W≤t) (hm : cacheMissBit s W t=false) :
    shade (readSuffix s W t)=readColor s (t-W) ∧
    successor (readSuffix s W t)=readSuffix s W (t+1) := by
  have hn := Sluice.real hW s t
  have hh := append s ht
  rw [successor,(correct s ht).mpr hm]
  cases he : readSuffix s W t with
  | nil => contradiction
  | cons b bs =>
    rw [he,List.cons_append] at hh
    exact List.cons.inj hh

theorem accepted (hW : 0<W) (ht : W≤t) (hm : cacheMissBit s W t=false) :
    accepts (readSuffix s W t)=true ↔ cacheEviction s W t=[] := by
  have hu := TwoWay.reversed_miss s hW (t-W)
  rw [Nat.sub_add_cancel ht] at hu
  obtain ⟨hb,hc⟩ := advance hW ht hm
  rw [accepts,beq_iff_eq,hb,hc,←TwoWay.key s ht,←TwoWay.tint s ht,
    correct _ (Nat.le_refl W)]
  simpa using not_congr hu

end LangtonsAnt.BlackCountBound.Sluice.Exact
