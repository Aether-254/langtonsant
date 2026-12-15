import DuoHue

/-!
# Every fourth query: a single adaptive scan

At the multiples of four through time 56, keep the distinct tape
keys of sampled queries so far. If there are at most three keys the
scan verifies that the number of samples is less than five times
the current key count. Reaching a fourth key retires that path.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Cone (count cost)
open Phase (inside hue Hue)

def pin (t : Tape) := Tape.pair t.x t.y

def put (W : List Nat) (t : Tape) : List Nat :=
  if pin t∈W then W else pin t::W

def update (n : Nat) (W : List Nat) (t : Tape) :=
  if n%4=0 then put W t else W

def scan : Nat → List Nat → Tape → Bool
  | 0,W,t => decide (3<(put W t).length)
  | n+1,W,t =>
    let L := update (n+1) W t
    decide (3<L.length) ||
      (decide ((56-(n+1))/4+1<5*L.length) &&
       t.check (fun c => scan n L (t.advance c)))

def Covers (A : List Point) (s : State) (k : Nat) :=
  ∀ i<k, (run s (4*i)).pos∈A

def Budget (A : List Point) (W : List Nat) :=
  W.length ≤ count A (fun p => Tape.key p∈W)

variable {s : State} {t : Tape} {W : List Nat} {A : List Point}

theorem pin_eq (h : t.Good s) : pin t=Tape.key s.pos := by
  rw [pin,h.1,h.2.1];rfl

theorem Budget.bound (h : Budget A W) : W.length≤A.length :=
  Nat.le_trans h (List.length_filter_le _ _)

theorem Budget.put (h : Budget A W) (hg : t.Good s) (hp : s.pos∈A) :
    Budget A (Stride.put W t) := by
  rw [Stride.put,pin_eq hg]
  split
  · exact h
  · rename_i hn
    have ht := cost (P:=fun p => Tape.key p∈W)
      (R:=fun p => Tape.key p∈Tape.key s.pos::W)
      hp List.mem_cons_self hn (fun _ hu => List.mem_cons_of_mem _ hu)
    exact Nat.le_trans (Nat.add_le_add_right h 1) ht

end LangtonsAnt.RangePower.Root.Stride
