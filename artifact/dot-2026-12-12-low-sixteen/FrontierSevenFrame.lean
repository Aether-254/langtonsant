import FrontierCharge

/-!
## Reducing an underpaid seven-column excursion to a sparse rectangle

The initial board need not be finite.  A candidate with fewer than
eight surviving marks has no marks outside the last three columns of
the fresh band.  Each of these columns has even population, so the
whole band has at most six marks.  Both vertical extrema are attained
by surviving marks; the orthant lemma bounds *all* visits to the band.
-/

namespace LangtonsAnt.VirginCorner.SevenBand
open BoardTrace LowBlack TraceHull

structure Rim (s : State) (n : Nat) (X : Int) : Prop where
  start : s.pos.1 < X-6
  stop : (run s n).pos.1 < X-6
  fresh : ∀ p : Point, X-6 ≤ p.1 → s.board p = false
  outer : ∀ i ≤ n, (run s i).pos.1 ≤ X
  tip : ∃ p : Point, p.1 = X ∧ (run s n).board p = true

def Prize (s : State) (n : Nat) (X : Int) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 8 ≤ xs.length ∧
    ∀ p ∈ xs, X-6 ≤ p.1 ∧ p.1 ≤ X ∧ (run s n).board p = true

structure Light (s : State) (n : Nat) (X : Int)  : Prop extends Rim s n X where
  gap : ∀ p : Point, X-6 ≤ p.1 → p.1 < X-2 → (run s n).board p = false
  few : ∀ xs : List Point, xs.Nodup →
    (∀ p ∈ xs, X-6 ≤ p.1 ∧ (run s n).board p = true) → xs.length ≤ 6

structure Frame (s : State) (n : Nat) (X L U : Int)  : Prop extends Light s n X where
  low : ∃ p : Point, X-2 ≤ p.1 ∧ p.1 ≤ X ∧ p.2 = L ∧ (run s n).board p = true
  high : ∃ p : Point, X-2 ≤ p.1 ∧ p.1 ≤ X ∧ p.2 = U ∧ (run s n).board p = true
  span : ∀ i ≤ n, X-6 ≤ (run s i).pos.1 → L ≤ (run s i).pos.2 ∧ (run s i).pos.2 ≤ U

variable {s : State} {n : Nat} {X : Int}

theorem Rim.bound (h : Rim s n X) (p : Point) (hb : (run s n).board p = true) : p.1 ≤ X := by
  apply Classical.byContradiction
  intro hx
  rw [untouched s n p (fun i hi he => hx (he ▸ h.outer i (by omega))),
    h.fresh p (by omega)] at hb
  contradiction

private theorem parity (xs : List Point) :
    (xs.map checkerSign).sum % 2 = (xs.length : Int) % 2 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    rcases checkerSign_eq_one_or_neg_one q with he | he <;> omega

theorem Rim.census (h : Rim s n X) :
    ∃ xs : List Point, xs.Nodup ∧ xs.length % 2 = 0 ∧
      ∀ p, p ∈ xs ↔ X-2 ≤ p.1 ∧ p.1 ≤ X ∧ (run s n).board p = true := by
  have hs := h.start
  have ht := h.stop
  obtain ⟨a,ha,ma,ea⟩ := Wide.column (s := s) (n := n) (X := X-2)
    (by omega) (by omega) (fun p hp => h.fresh p (by omega))
  obtain ⟨b,hb,mb,eb⟩ := Wide.column (s := s) (n := n) (X := X-1)
    (by omega) (by omega) (fun p hp => h.fresh p (by omega))
  obtain ⟨c,hc,mc,ec⟩ := Wide.column (s := s) (n := n) (X := X)
    (by omega) (by omega) (fun p hp => h.fresh p (by omega))
  refine ⟨a ++ (b ++ c),?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨ha,List.nodup_append.mpr ⟨hb,hc,?_⟩,?_⟩
    · rintro p hp q hq rfl
      have := ((mb _).mp hp).1
      have := ((mc _).mp hq).1
      omega
    · rintro p hp q hq rfl
      have := ((ma _).mp hp).1
      rw [List.mem_append,mb,mc] at hq
      omega
  · have := parity a;have := parity b;have := parity c
    rw [List.length_append,List.length_append];omega
  · intro p
    rw [List.mem_append,List.mem_append,ma,mb,mc]
    by_cases hh : (run s n).board p = true <;> simp [hh] <;> omega

theorem Rim.light (h : Rim s n X) (hp : ¬ Prize s n X) : Light s n X := by
  have hs := h.start
  have ht := h.stop
  have gap (p : Point) (hx : X-6 ≤ p.1) (hy : p.1 < X-2) : (run s n).board p = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨q,hq,he,hh⟩ := stripe_partner s n false p
      (show s.pos.1 ≠ p.1 by omega) (show (run s n).pos.1 ≠ p.1 by omega)
      (fun r hr => h.fresh _ (by change r.1 = p.1 at hr;omega)) hb
    change q.1 = p.1 at he
    obtain ⟨xs,hd,hl,hm⟩ := Wide.edge_six (s := s) (n := n) (Y := X)
      (by omega) (by omega) (fun r hr => h.fresh r (by omega)) h.bound h.tip
    have hu : p ∉ xs := fun h => by have := (hm _ h).1;omega
    have hv : q ∉ xs := fun h => by have := (hm _ h).1;omega
    apply hp
    refine ⟨q::p::xs,by simp [hq,hu,hv,hd],by simp only [List.length_cons];omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by omega,by omega,hh⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by omega,by omega,hb⟩
    obtain ⟨ha,hb',hc⟩ := hm _ hz
    exact ⟨by omega,hb',hc⟩
  refine ⟨h,gap,?_⟩
  obtain ⟨xs,hd,he,hm⟩ := h.census
  have hlen : xs.length < 8 := by
    apply Nat.lt_of_not_ge
    intro hge
    apply hp
    refine ⟨xs,hd,hge,fun p hq => ?_⟩
    obtain ⟨ha,hb⟩ := (hm p).mp hq
    exact ⟨by omega,hb⟩
  intro ys hy hy'
  have hsub : ys ⊆ xs := by
    intro p hq
    obtain ⟨hx,hb⟩ := hy' _ hq
    refine (hm p).mpr ⟨?_,h.bound p hb,hb⟩
    apply Int.le_of_not_gt
    intro hz
    rw [gap p hx hz] at hb;contradiction
  have := hy.length_le_of_subset hsub
  omega

theorem Light.frame (h : Light s n X) : ∃ L U, Frame s n X L U := by
  obtain ⟨xs,_,_,hm⟩ := h.toRim.census
  obtain ⟨p,hp,hb⟩ := h.tip
  have hmem : p ∈ xs := (hm _).mpr ⟨by omega,by omega,hb⟩
  have ne := List.ne_nil_of_mem (List.mem_map_of_mem (f := Prod.snd) hmem)
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (List.min_mem ne)
  obtain ⟨b,hb',hf⟩ := List.mem_map.mp (List.max_mem ne)
  rcases (hm _).mp ha with ⟨hax,hay,haz⟩
  rcases (hm _).mp hb' with ⟨hbx,hby,hbz⟩
  refine ⟨a.2,b.2,h,⟨a,hax,hay,rfl,haz⟩,⟨b,hbx,hby,rfl,hbz⟩,?_⟩
  have seen (q : Point) (hx : X-6 ≤ q.1) (hc : Mark s (run s n) q) :
      a.2 ≤ q.2 ∧ q.2 ≤ b.2 := by
    rcases hc with hh | hh | hh
    · rw [hh] at hx;have := h.start;omega
    · rw [hh] at hx;have := h.stop;omega
    · rw [h.fresh q hx] at hh
      have ht : (run s n).board q = true := by
        cases hz : (run s n).board q <;> simp [hz] at hh ⊢
      have hg : X-2 ≤ q.1 := by
        apply Int.le_of_not_gt
        intro hz
        rw [h.gap q hx hz] at ht;contradiction
      have hq := List.mem_map_of_mem (f := Prod.snd) ((hm q).mpr ⟨hg,h.toRim.bound _ ht,ht⟩)
      rw [he,hf]
      exact ⟨List.min_le_of_mem hq,List.le_max_of_mem hq⟩
  intro i hi hx
  obtain ⟨j,_,h₁,h₂,h₃⟩ := orthant s n i hi .north
  obtain ⟨k,_,h₄,h₅,h₆⟩ := orthant s n i hi .west
  simp only [rotatePoint] at h₁ h₂ h₄ h₅
  have := seen _ (by omega) h₃
  have := seen _ (by omega) h₆
  omega

end LangtonsAnt.VirginCorner.SevenBand
