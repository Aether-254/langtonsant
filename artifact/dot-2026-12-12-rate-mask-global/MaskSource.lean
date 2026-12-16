import MaskLift

/-!
# Choosing a bounded physical collision while retaining every future fresh post
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

open Span

variable {s : State} {v : View} {T q d : Nat}

theorem posts_tail (h : ∀ N, Posts s q N) (i N : Nat) :
    Posts (run s (tick q i)) q N := by
  have he (n : Nat) : run (run s (tick q i)) (tick q n)=run s (tick q (i+n)) := by
    rw [←run_add,tick_add]
  constructor
  · intro n hn
    rw [he]
    exact (h (i+N)).face _ (by omega)
  · intro n hn
    rw [he]
    exact (h (i+N)).fresh _ (by omega)
  intro n hn
  rw [he,he,←Nat.add_assoc]
  exact (h (i+N)).rise _ (by omega)

theorem progression (h : SignalCycle v.s v.a v.b v.c v.d T q) (hm : v.front (T+d))
    (N : Nat) : Spokes v (T+d) q N := by
  intro i _
  have he : tick q i=q*(2*i) := by unfold tick;rw [Nat.mul_comm 2 q,Nat.mul_assoc]
  rw [he]
  exact (Bool.eq_iff_iff.mp (h.iterate (Nat.le_add_right T d) (2*i))).mpr hm

theorem choose_post (h : SignalCycle v.s v.a v.b v.c v.d T q) (hl : v.Legit)
    (hq : 0<q) (hm : v.front (T+d)) (hd : v.facing (T+d+tick q q)=.east) :
    ∃ i k : Nat, ∃ w : Point, 0<k ∧ i+k≤budget q ∧ (k:Int)≤w.1 ∧
      let U := first T d q i
      let P := tick q k
      (∀ N, Posts (run v.s U) q N) ∧ HighwayFrom v.s U P w ∧
        ∀ n, readColor v.s (U+n)=readColor v.s (U+n+P) := by
  let L := launch (T+d) q
  have ha (N : Nat) : Posts (run v.s L) q N := (progression h hm (q+N)).posts hq hl hd
  obtain ⟨i,k,hk,hi,w,hw,hh,hr⟩ := (ha (samples q)).pump hq
  refine ⟨i,k,w,hk,hi,hw,?_,?_,?_⟩
  · intro N
    unfold first
    rw [run_add]
    exact posts_tail ha i N
  · intro n hn
    have hu : L+tick q i≤n := hn
    have ht := hh (n-L) (by omega)
    rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at ht
    exact ht
  intro n
  have he := hr n
  unfold readColor at he ⊢
  simp only [←run_add,←Nat.add_assoc] at he
  exact he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.posts_tail
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.progression
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.choose_post
