import SignSliceChain

/-!
# Exact finite observation equivalences

Observing the parity subgrid recovers the whole coincidence relation
on the same L queries for lags strictly below the length cap n.
Both n=0 and n=1 are valid; no endpoint at relative index L is read.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem Pairs.first (h : Pairs s z T U L n) (hl : a+d<L) (hn : d<n)
    (he : First s (T+a) (T+a+d)) : First z (U+a) (U+a+d) := by
  intro j hj ho hh
  obtain ⟨k,rfl⟩ := Nat.le.dest hj
  have hk : Hit z (U+(a+k)) (d-k) := by
    rw [Hit,Delta.Same,←Nat.add_assoc U a k,show U+a+k+(d-k)=U+a+d by omega]
    exact hh.symm
  have ht := (h (a+k) (d-k) (by omega) (by omega)).mpr hk
  rw [Hit,Delta.Same,←Nat.add_assoc T a k,show T+a+k+(d-k)=T+a+d by omega] at ht
  exact he _ (by omega) (by omega) ht.symm

theorem Pairs.rows (h : Pairs s z T U L n) : Rows s z T U L n := by
  have hh : Pairs z s U T L n := fun a d hl hn => (h a d hl hn).symm
  intro a m hl hn
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : First s (T+a) (T+a+m) ↔ First z (U+a) (U+a+m) :=
      ⟨h.first (by omega) (by omega),hh.first (by omega) (by omega)⟩
    rw [step,step,ih (by omega) (by omega),propext he]

theorem finite : Bits s z T U L n ↔ Pairs s z T U L n :=
  ⟨fun h => h.rows.turns.pairs,fun h => h.rows.bits⟩

theorem finite_next : Bits s z T U L n ↔ Turns s z T U L n :=
  ⟨fun h => h.rows.turns,fun h => h.pairs.rows.bits⟩

theorem entire (h : Bits s z T U L L) (hi : i<L) (hj : j<L) :
    (run s (T+i)).pos=(run s (T+j)).pos ↔
    (run z (U+i)).pos=(run z (U+j)).pos := by
  have hh := finite.mp h
  rcases Nat.le_total j i with hl|hl
  · have hx := hh j (i-j) (by omega) (by omega)
    rw [Hit,Hit,Delta.Same,Delta.Same,show T+j+(i-j)=T+i by omega,
      show U+j+(i-j)=U+i by omega] at hx
    exact hx
  have hx := hh i (j-i) (by omega) (by omega)
  rw [Hit,Hit,Delta.Same,Delta.Same,show T+i+(j-i)=T+j by omega,
    show U+i+(j-i)=U+j by omega] at hx
  exact ⟨fun he => (hx.mp he.symm).symm,fun he => (hx.mpr he.symm).symm⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
