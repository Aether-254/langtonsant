import RankedClocks

/-!
# Directed matching on a rank-sorted quotient class

This is the drift-independent variant of the matching lemma
in TwoCellDiagonalRank. No primitive-drift assumption is needed.
-/
namespace LangtonsAnt.RankPorts.Delay
open Drift

def atRank (v : Point) (P : Nat) (w : Nat → Bool) (c : Point) (r : Nat) : Nat :=
  ((classPhases v P w c).filter (fun i => decide (stableRank P w i = r))).headD 0

def ranked (v : Point) (P : Nat) (w : Nat → Bool) (c : Point) : List Nat :=
  (List.range (classPhases v P w c).length).map (atRank v P w c)

variable {v c u : Point} {P : Nat} {w : Nat → Bool} {d : Direction}

theorem atRank_ok (hd : wordDrift P w = v) (hv : v ≠ (0,0)) {r : Nat}
    (hr : r < (classPhases v P w c).length) :
    atRank v P w c r ∈ classPhases v P w c ∧
      stableRank P w (atRank v P w c r) = r := by
  let q (i : Nat) := decide (stableRank P w i = r)
  obtain ⟨i,hi,he⟩ := stableRank_surjective_on_class hd hv hr
  have h : i ∈ (classPhases v P w c).filter q := List.mem_filter.mpr ⟨hi,decide_eq_true he⟩
  have hm : atRank v P w c r ∈ (classPhases v P w c).filter q := by
    unfold atRank
    change ((classPhases v P w c).filter q).headD 0 ∈ _
    cases hl : (classPhases v P w c).filter q with
    | nil => rw [hl] at h; contradiction
    | cons x xs => exact List.mem_cons_self
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hm
  exact ⟨ha, of_decide_eq_true hb⟩

theorem ranked_lt (hd : wordDrift P w = v) (hv : v ≠ (0,0)) (c : Point) :
    (ranked v P w c).Pairwise (fun a b => stableRank P w a < stableRank P w b) := by
  rw [ranked, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_range, List.getElem_range]
  rw [List.length_range] at hi hj
  rw [(atRank_ok hd hv hi).2, (atRank_ok hd hv hj).2]
  exact hij

theorem ranked_perm (hd : wordDrift P w = v) (hv : v ≠ (0,0)) (c : Point) :
    (ranked v P w c).Perm (classPhases v P w c) := by
  have hn : (ranked v P w c).Nodup := (ranked_lt hd hv c).imp
    (fun {a b} h he => by rw [he] at h; exact Nat.lt_irrefl _ h)
  apply (List.perm_ext_iff_of_nodup hn (classPhases_nodup v P w c)).mpr
  intro i
  rw [ranked, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (atRank_ok hd hv (List.mem_range.mp hr)).1
  · intro hi
    have h := stableRank_lt_class_length hd hv hi
    have h' := atRank_ok hd hv h
    exact ⟨_, List.mem_range.mpr h, stableRank_injective_on_class hd hv h'.1 hi h'.2⟩

def depart (v : Point) (P : Nat) (w : Nat → Bool) (c : Point) (d : Direction) :=
  (ranked v P w c).filter (fun i => decide (outDir w i = d))

def arrive (v : Point) (P : Nat) (w : Nat → Bool) (c : Point) (d : Direction) :=
  (ranked v P w c).filter (fun i => decide (inDir w i = d))

theorem matched (hh : (wordTrace w P).2 = .north) (hd : wordDrift P w = v)
    (hv : v ≠ (0,0)) (he : SameClass v (move c d) u) :
    (depart v P w c d).map (Drift.succ P) = arrive v P w u d := by
  have hx : (depart v P w c d).Perm (departures v P w c d) :=
    (ranked_perm hd hv c).filter _
  have hy : (arrive v P w u d).Perm (arrivals v P w u d) :=
    (ranked_perm hd hv u).filter _
  have ha : (arrive v P w u d).Pairwise (fun a b => stableRank P w a < stableRank P w b) :=
    (ranked_lt hd hv u).filter _
  have hb : ((depart v P w c d).map (Drift.succ P)).Pairwise
      (fun a b => stableRank P w a < stableRank P w b) := by
    rw [List.pairwise_map]
    have hp : (depart v P w c d).Pairwise (fun a b => stableRank P w a < stableRank P w b) :=
      (ranked_lt hd hv c).filter _
    exact hp.imp_of_mem (fun {a b} h₁ h₂ h => (successor_rank_order hd hv
      (hx.mem_iff.mp h₁) (hx.mem_iff.mp h₂)).mp h)
  apply TwoCellDiagonal.eq_of_perm_of_pairwise_lt (stableRank P w) _ hb ha
  have hn : ∀ {xs : List Nat}, xs.Pairwise (fun a b => stableRank P w a < stableRank P w b) →
      xs.Nodup := fun h => h.imp (fun {a b} hl heq => by rw [heq] at hl; exact Nat.lt_irrefl _ hl)
  apply (List.perm_ext_iff_of_nodup (hn hb) (hn ha)).mpr
  intro j
  rw [List.mem_map, hy.mem_iff, ← arrivals_congr P w d he, successor_onto hh hd]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hx.mem_iff.mp hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hx.mem_iff.mpr hi,rfl⟩

end LangtonsAnt.RankPorts.Delay
