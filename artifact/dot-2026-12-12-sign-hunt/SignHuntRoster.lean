import SignHuntBlack

/-!
# Bounded active stock versus finite discoveries

The site roster consists of distinct cells black at the observation
cut. Every site has its own first query before offset N; repeat visits
are free and no late-time color persistence is assumed.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {p : Point} {N i j k : Nat} {xs : List Point}

def Seen (k : Nat) (s : State) (N : Nat) :=
  ∃ xs : List Point, xs.Nodup ∧ xs.length=k ∧
    ∀ p ∈ xs, s.board p=true ∧ ∃ i, i<N ∧ (run s i).pos=p

theorem Found.seen (h : Found k s N) : Seen k s N := by
  obtain ⟨ts,ht,hl,hb⟩ := h
  refine ⟨ts.map (fun i => (run s i).pos),?_,by rwa [List.length_map],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ht
    intro i j hi hj hn
    exact (hb i hi).2.distinct (hb j hj).2 hn
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨(hb i hi).2.at_cut,i,(hb i hi).1,rfl⟩

theorem earliest (hp : s.board p=true) (h : ∃ i, i<N ∧ (run s i).pos=p) :
    ∃ i, i<N ∧ Black s i ∧ (run s i).pos=p := by
  obtain ⟨j,hj,he⟩ := h
  obtain ⟨i,hi,hf⟩ := exists_first_nat (fun k => (run s k).pos=p) ⟨j,he⟩
  have hl : i≤j := Nat.le_of_not_gt fun hg => hf j hg he
  have hm : p∉Trim.visits s i := by
    intro hx
    obtain ⟨k,hk,hh⟩ := visit_iff.mp hx
    exact hf k hk hh
  refine ⟨i,by omega,⟨?_,?_⟩,hi⟩
  · intro k hk hq
    exact hf k hk (hq.trans hi)
  · rw [readColor,hi,unchanged hm,hp]

theorem roster (hd : xs.Nodup)
    (h : ∀ p∈xs, s.board p=true ∧ ∃ i, i<N ∧ (run s i).pos=p) :
    ∃ ts : List Nat, ts.Nodup ∧ ts.map (fun i => (run s i).pos)=xs ∧
      ∀ i∈ts, i<N ∧ Black s i := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons p xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hp := h p (by simp)
    obtain ⟨i,hi,hb,he⟩ := earliest hp.1 hp.2
    obtain ⟨ts,ht,hm,hh⟩ := ih hd (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨i::ts,List.nodup_cons.mpr ⟨?_,ht⟩,?_,?_⟩
    · intro hx
      apply hn
      rw [←hm]
      exact List.mem_map.mpr ⟨i,hx,he⟩
    · rw [List.map_cons,hm,he]
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hx
    · exact ⟨hi,hb⟩
    · exact hh j hx

theorem Seen.found (h : Seen k s N) : Found k s N := by
  obtain ⟨xs,hd,hl,hx⟩ := h
  obtain ⟨ts,ht,hm,hh⟩ := roster hd hx
  rw [←hm,List.length_map] at hl
  exact ⟨ts,ht,hl,hh⟩

theorem Seen.le_cap (h : Seen k s N) (hc : Cap s j) : k≤j := by
  obtain ⟨xs,hd,rfl,hx⟩ := h
  apply extent hc hd
  intro p hp
  obtain ⟨hb,i,_,he⟩ := hx p hp
  exact ⟨⟨i,he⟩,hb⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
