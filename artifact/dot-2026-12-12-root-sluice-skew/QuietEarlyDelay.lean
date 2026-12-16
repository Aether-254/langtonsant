import QuietStart

/-!
# Residue delays also before full history

Suppose U>0 and 0≤p≤(U+p) mod 4. Widths U+p and U have the
same return cutoff. Miss timestamps agree, and eviction
timestamps differ by p. This includes a<U: neither history can
yet evict at the corresponding pair of timestamps.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Skew
open Lag (round)

variable {s : State} {V U W t a j p r n : Nat}

theorem exposed (hp : p≤(U+p)%4) (s : State) (j : Nat) :
    Exposed s j (U+p) ↔ Exposed s j U := by
  constructor
  · intro h
    exact ⟨h.1,fun k hk hu => h.2 k hk (by omega)⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro k hk hu he
    have hm := Lag.multiples he.symm (Nat.le_of_lt hk)
    exact h.2 k hk (by omega) he

theorem bit (hp : p≤(U+p)%4) (s : State) (t : Nat) :
    cacheMissBit s (U+p) t=cacheMissBit s U t := by
  have he : round (U+p)=round U := by unfold round;omega
  rw [Lag.rounded s (U+p),he,←Lag.rounded s U]

theorem leave (hU : 0<U) (hp : p≤(U+p)%4) (s : State) (t : Nat) :
    cacheEviction s (U+p) (t+p)≠[] ↔ cacheEviction s U t≠[] := by
  by_cases ht : t<U
  · rw [Start.empty s ht,Start.empty s (by omega : t+p<U+p)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
  rw [Nat.add_comm U j,Nat.add_assoc,TwoWay.evicted s (by omega : 0<U+p),
    TwoWay.evicted s hU,exposed hp]

theorem toll (hU : 0<U) (hp : p≤(U+p)%4) (s : State) (t : Nat) :
    (cacheEviction s (U+p) (t+p)).length=(cacheEviction s U t).length := by
  have hh := leave hU hp s t
  have ha := cacheEviction_length_le_one s (U+p) (t+p)
  have hb := cacheEviction_length_le_one s U t
  rw [←List.length_pos_iff,←List.length_pos_iff] at hh
  omega

theorem misses (hp : p≤(U+p)%4) (s : State) (a n : Nat) :
    missCount s (U+p) a n=missCount s U a n := by
  unfold missCount
  simp only [bit hp]

theorem evictions (hU : 0<U) (hp : p≤(U+p)%4) (s : State) (a n : Nat) :
    evictionCount s (U+p) (a+p) n=evictionCount s U a n := by
  unfold evictionCount
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFrom,sumFrom,ih,show a+p+n=a+n+p by omega,toll hU hp]

theorem aligned (hV : 0<V) (hv : V%4=0) (hr : r<4) (s : State) (a n : Nat) :
    Lag.paired s (V+r) a n=(Lexicon.mark s V a n : Int) := by
  have hh := (Width.clip hv hr).2
  have hp : r≤(V+r)%4 := Nat.le_of_eq hh.symm
  rw [Lag.paired,hh,misses hp,evictions hV hp,Lexicon.events]

end LangtonsAnt.BlackCountBound.Sluice.Skew
