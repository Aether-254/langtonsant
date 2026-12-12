import MeanCharge

/-! Trace the actual finite crossing lists at m consecutive fresh cuts.
No two entries of their concatenation share a cyclic time residue. -/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120 DiagonalMultipleLanes EastExcursionReplay

variable {P m q i j e e' : Nat} {s : State} {L X : Int}

structure Trace (s : State) (X : Int) where
  times : List Nat
  finalTime : Nat
  unique : times.Nodup
  cross : ∀ e ∈ times, Crossing X s e
  replay : Replay 0 (align X s).board (times.map (height s)) (align X (run s finalTime))

theorem trace_exists (f : Frame s m P q) (hx : s.pos.1 < X) : Nonempty (Trace s X) := by
  obtain ⟨T,hT⟩ := f.east X
  obtain ⟨es,t,hpair,ha,_,hr⟩ := trace_replay 0 T (align X s)
    (fun h => by have h' := (align_east X s).1 h; unfold East at h'; omega)
    (fun n hn => by
      rw [translate_run]
      exact (align_east X _).2 (Int.le_of_lt (hT _ hn)))
  have hn : es.Nodup := List.nodup_iff_pairwise_ne.mpr (hpair.imp (fun h => by omega))
  have heq : height (align X s) = height s := funext (align_height _ _)
  rw [heq,translate_run] at hr
  exact ⟨⟨es,t,hn, fun e he => (align_crossing X s e).mp (ha e he).2, hr⟩⟩

theorem Frame.same_residue (f : Frame s m P q) (hi : i < m) (hj : j < m)
    (ha : Crossing (L+i) s e) (hb : Crossing (L+j) s e') (he : e%P = e'%P) :
    i = j ∧ e = e' := by
  have hpos (n : Nat) : (run s n).pos.1 =
      (run s (n%P)).pos.1 + ((n/P : Nat) : Int) * m :=
    congrArg Prod.fst (f.highway.word_position n)
  have x1 := (Fresh.crossing_facts (B := 0) ha).1
  have x2 := (Fresh.crossing_facts (B := 0) hb).1
  have u := hpos e
  have v := hpos e'
  rw [he] at u
  have hm := f.positive
  have hq : e/P = e'/P := by
    rcases Nat.lt_trichotomy (e/P) (e'/P) with hlt|heq|hgt
    · have h := Int.mul_le_mul_of_nonneg_right
        (show (↑(e/P : Nat) : Int)+1 ≤ ↑(e'/P : Nat) by omega) (show (0:Int) ≤ m by omega)
      rw [Int.add_mul, Int.one_mul] at h
      omega
    · exact heq
    · have h := Int.mul_le_mul_of_nonneg_right
        (show (↑(e'/P : Nat) : Int)+1 ≤ ↑(e/P : Nat) by omega) (show (0:Int) ≤ m by omega)
      rw [Int.add_mul, Int.one_mul] at h
      omega
  rw [hq] at u
  refine ⟨by omega, ?_⟩
  have he1 := Nat.div_add_mod e P
  rw [he, hq, Nat.div_add_mod] at he1
  exact he1.symm

abbrev Family (s : State) (L : Int) := (i : Nat) → Trace s (L+i)

def events (g : Family s L) (m : Nat) := (List.range m).flatMap (fun i => (g i).times)

def code (B : Int) (q : Nat) (g : Family s L) (i : Nat) :=
  encode B q ((g i).times.map (height s))

theorem no_alias (f : Frame s m P q) (g : Family s L) :
    ((events g m).map (· % P)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, events, List.pairwise_flatMap]
  constructor
  · intro i hi
    have hu := List.mem_range.mp hi
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (g i).unique)
    intro e e' ha hb hne heq
    exact hne (f.same_residue hu hu ((g i).cross e ha) ((g i).cross e' hb) heq).2
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro i j hi hj hne e ha e' hb heq
    exact hne (f.same_residue (List.mem_range.mp hi) (List.mem_range.mp hj)
      ((g i).cross e ha) ((g j).cross e' hb) heq).1

theorem family_cost (f : Frame s m P q) (g : Family s L) :
    lengths (List.range m) (code (botLayer P (readColor s)) q g) ≤ m * alphabetCost q := by
  have he : ∀ e ∈ events g m, ∃ X, Crossing X s e := by
    intro e he
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    exact ⟨L+i, (g i).cross e hi⟩
  have hp := f.code_bound _ he (no_alias f g)
  rw [events, List.map_flatMap, encode, List.flatMap_assoc, List.length_flatMap] at hp
  exact hp

end LangtonsAnt.DiagonalStrip.Mean
