import BilateralRows
import BilateralNeeds
import BilateralAlign000
import BilateralAlign026
import BilateralAlign065

namespace LangtonsAnt.Bilateral.Plate

theorem paste {a b m n : Nat} (f : Aligned a m) (g : Aligned b n) (he : b=a+m) :
    Aligned a (m+n) := by
  intro i j
  by_cases hi : i.val<m
  · exact f ⟨i.val,hi⟩ j
  have h := g ⟨i.val-m,by omega⟩ j
  change matchBits (b+(i.val-m)) j.val ↔ listed (b+(i.val-m)) j.val at h
  rwa [show b+(i.val-m)=a+i.val by omega] at h

theorem allAligned : Aligned 0 104 :=
  (paste (paste align000 align026 (by decide)) align065 (by decide))

end LangtonsAnt.Bilateral.Plate

/-! ### BilateralIndex -/
/-!
# Exact two-sided start catalogue

The archived entries are both necessary and sufficient. Oriented
phase pairs classify possible *start observations* up to a rotation,
not whole boards. A record also gives every attainable number of
shared moves from that observation.
-/
namespace LangtonsAnt.Bilateral.Plate
open TimeReversal Onset Onset.Cost

variable {s : State} {i j n : Nat} {a : Row}

theorem table_safe (hi : i<104) (hj : j<104) : Safe i j ↔ 104*i+j ∈ roster := by
  rw [← match_iff hi hj,← listed_iff]
  have h := allAligned ⟨i,hi⟩ ⟨j,hj⟩
  simpa only [Nat.zero_add] using h

theorem catalogue (hi : i<104) (hj : j<104) :
    (∃ s : State, FiniteSupport s.board ∧ Twin s i j) ↔ 104*i+j ∈ roster :=
  (compatibility hi hj).trans (table_safe hi hj)

theorem row_safe (ha : a ∈ rows) : Safe a.i a.j := by
  obtain ⟨hi,hj⟩ := inside ha
  apply (table_safe hi hj).mpr
  rw [show 104*a.i+a.j=a.key by unfold Row.i Row.j;omega,← row_codes]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem row_seed (ha : a ∈ rows) : Twin (pairSeed a.i a.j).toState a.i a.j :=
  no_extra (inside ha).1 (inside ha).2 (row_safe ha)

theorem row_time (ha : a ∈ rows) (h : Twin s a.i a.j) (n : Nat) :
    Overlap s n ↔ n≤a.last :=
  (connected (inside ha).1 (inside ha).2 h _).trans ((steps.1 a ha).end_at)

theorem locate (h : Overlap s n) : ∃ a ∈ rows, Twin s a.i a.j ∧ n≤a.last := by
  obtain ⟨i,j,hi,hj,hh⟩ := encounter h
  obtain ⟨a,ha,h₁,h₂⟩ := row_of hj ((table_safe hi hj).mp (allowed hi hj hh))
  have he : Twin s a.i a.j := by rw [h₁,h₂];exact hh
  exact ⟨a,ha,he,(row_time ha he n).mp h⟩

theorem interval (ha : a ∈ rows) (h : Twin s a.i a.j) :
    Maximal s n ↔ a ∈ starts ∧ n=a.last := by
  rw [maximal_iff (inside ha).1 (inside ha).2 h,start_iff]
  have he := steps.1 a ha
  constructor
  · rintro ⟨hn,hj⟩
    exact ⟨⟨ha,hj⟩,Nat.le_antisymm (he.end_at.mp hn.1) (hn.end_at.mp he.1)⟩
  · rintro ⟨⟨_,hj⟩,h'⟩
    rw [h']
    exact ⟨he,hj⟩

theorem maximal_lengths (n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Maximal s n) ↔ n+1 ∈ lengths := by
  constructor
  · rintro ⟨s,_,h⟩
    obtain ⟨a,ha,he,_⟩ := locate h.1
    obtain ⟨hx,rfl⟩ := (interval ha he).mp h
    exact steps.2.2.1 a hx
  · intro h
    obtain ⟨a,ha,he⟩ := steps.2.2.2 _ h
    have hh := ((start_iff a).mp ha).1
    exact ⟨_,(pairSeed a.i a.j).finiteSupport,(interval hh (row_seed hh)).mpr ⟨ha,by omega⟩⟩

end LangtonsAnt.Bilateral.Plate

/-! ### BilateralElbow -/
/-!
# Outward directions at a simultaneous encounter

At a fixed orientation of the forward head there are 92 opposite,
38 counterclockwise and 38 clockwise pairs. Equal outward directions
are impossible; either quarter-turn permits at most four common
edges, and both signs attain this bound. Directions here compare the
two outward evolutions, not two forward-time velocities.
-/
namespace LangtonsAnt.Bilateral.Plate
open Onset TimeReversal

variable {s : State} {n : Nat} {v w : Point} {a : Row}

def Motion (s : State) (n : Nat) (v w : Point) :=
  HighwayFrom s 0 104 v ∧ HighwayFrom (reverseC (run s n)) 0 104 w

def Bend (s : State) (n : Nat) (d : Direction) :=
  ∃ v, Motion s n v (rotatePoint d v)

theorem unique_wind (h : HighwayFrom s 0 104 v) (g : HighwayFrom s 0 104 w) : v=w := by
  have he := (h 0 (Nat.zero_le _)).1.symm.trans (g 0 (Nat.zero_le _)).1
  apply Prod.ext <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega

theorem endpoint (h : Overlap s n) (g : HighwayFrom (reverseC s) 0 104 w) :
    HighwayFrom (reverseC (run s n)) 0 104 w := by
  obtain ⟨q,v,hq,hv⟩ := h.2.1.1
  apply cancel_tail (U:=n) hq hv
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_assoc,run_add _ n,run_add _ n,reverse_after]
  exact g k (Nat.zero_le _)

theorem motion_of_row (ha : a ∈ rows) (ht : Twin s a.i a.j) (hn : n≤a.last) :
    Motion s n (rotatePoint s.dir a.forward) (rotatePoint s.dir a.backward) := by
  obtain ⟨hf,hb⟩ := pair_law (inside ha).1 (inside ha).2 ht
  exact ⟨hf,endpoint ((row_time ha ht n).mpr hn) hb⟩

theorem commutes (r d : Direction) (p : Point) :
    rotatePoint r (rotatePoint d p)=rotatePoint d (rotatePoint r p) := by
  cases r <;> cases d <;> simp [rotatePoint]

theorem bend_row (ha : a ∈ rows) (ht : Twin s a.i a.j) (hn : n≤a.last) (d : Direction) :
    Bend s n d ↔ a.bend d := by
  obtain ⟨hf,hb⟩ := motion_of_row ha ht hn
  constructor
  · rintro ⟨v,hv,hw⟩
    have e := unique_wind hb hw
    rw [unique_wind hv hf,commutes d] at e
    unfold Row.bend
    simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation s.dir)) e
  · intro h
    refine ⟨_,hf,?_⟩
    rw [commutes d,← (show a.backward=rotatePoint d a.forward from h)]
    exact hb

theorem impossible (h : Overlap s n) (m : Motion s n v w) : v≠w := by
  obtain ⟨a,ha,ht,hn⟩ := locate h
  obtain ⟨hf,hb⟩ := motion_of_row ha ht hn
  rw [unique_wind m.1 hf,unique_wind m.2 hb]
  intro he
  apply (directions.1 _ ha).1
  simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation s.dir)) he

theorem forced_bend (h : Overlap s n) :
    Bend s n .south ∨ (Bend s n .west ∨ Bend s n .east) ∧ n≤4 := by
  obtain ⟨a,ha,ht,hn⟩ := locate h
  simp only [bend_row ha ht hn]
  rcases (directions.1 _ ha).2 with he|⟨he,hl⟩
  · exact Or.inl he
  · exact Or.inr ⟨he,Nat.le_trans hn hl⟩

theorem quarter (d : Direction) (hd : d=.west ∨ d=.east) (n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s n ∧ Bend s n d) ↔ n≤4 := by
  constructor
  · rintro ⟨s,_,h,hb⟩
    rcases forced_bend h with hs|⟨_,hx⟩
    · obtain ⟨v,hf,hr⟩ := hs
      obtain ⟨w,hf',hr'⟩ := hb
      have e := unique_wind hr hr'
      rw [← unique_wind hf hf'] at e
      have hv := impossible h (v:=v) (w:=rotatePoint .south v) ⟨hf,hr⟩
      rcases hd with rfl|rfl <;>
        simp only [rotatePoint,Prod.mk.injEq] at e <;>
        apply False.elim <;> apply hv <;> apply Prod.ext <;> simp only [rotatePoint] <;> omega
    · exact hx
  · intro hn
    have h : ∃ a ∈ rows, a.last=4 ∧ a.bend d := by
      rcases hd with rfl|rfl
      · exact directions.2.2.1
      · exact directions.2.2.2
    obtain ⟨a,ha,ht,hb⟩ := h
    have hm : n≤a.last := by omega
    have hh := row_seed ha
    exact ⟨_,(pairSeed a.i a.j).finiteSupport,(row_time ha hh n).mpr hm,(bend_row ha hh hm d).mpr hb⟩

theorem straight (n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s n ∧ Bend s n .south) ↔ n≤27 := by
  constructor
  · rintro ⟨s,_,h,_⟩
    exact upper h
  · intro hn
    obtain ⟨a,ha,ht,hb⟩ := directions.2.1
    have hm : n≤a.last := by omega
    have hh := row_seed ha
    exact ⟨_,(pairSeed a.i a.j).finiteSupport,(row_time ha hh n).mpr hm,
      (bend_row ha hh hm .south).mpr hb⟩

end LangtonsAnt.Bilateral.Plate

/-! ### BilateralFrontier -/
/-!
# Sharp three-way overlap tradeoff

Use n for moves, m for the black-cell budget at the first instant
and r for the Chebyshev radius there. Eleven incomparable triples
cover all possibilities, and each has a concrete simultaneous seed.
-/
namespace LangtonsAnt.Bilateral.Plate
open Onset.Cost

theorem sharp (n m r : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s n ∧ Fits s m r) ↔
      Offer n m r := by
  rw [offer_rows]
  constructor
  · rintro ⟨s,_,h,hf⟩
    obtain ⟨a,ha,he,hn⟩ := locate h
    obtain ⟨hi,hj⟩ := inside ha
    exact ⟨a,ha,hn,(limits ha _ _).mp (lower hi hj he hf)⟩
  · rintro ⟨a,ha,hn,hm⟩
    have h := (row_time ha (row_seed ha) n).mpr hn
    exact ⟨_,(pairSeed a.i a.j).finiteSupport,h,joint a.i a.j,(limits ha _ _).mpr hm,
      fun _ e => of_decide_eq_true e⟩

theorem offer_cons (a : Row) (l : List Row) (n m r : Nat) :
    (∃ x ∈ a :: l, Covers x n m r) ↔ Covers a n m r ∨ (∃ x ∈ l, Covers x n m r) := by
  constructor
  · rintro ⟨x,hx,h⟩
    rcases List.mem_cons.mp hx with he|hm
    · subst x;exact Or.inl h
    exact Or.inr ⟨x,hm,h⟩
  · rintro (h|⟨x,hx,h⟩)
    · exact ⟨a,List.mem_cons_self,h⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

theorem offer_nil (n m r : Nat) : ¬ (∃ x ∈ ([] : List Row), Covers x n m r) := by simp

theorem at_contact (m r : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s 0 ∧ Fits s m r) ↔
      (24≤m ∧ 6≤r) ∨ (28≤m ∧ 4≤r) := by
  rw [sharp]
  simp only [Offer,frontier,offer_cons,offer_nil,or_false]
  simp only [Covers,Nat.zero_le,true_and]
  omega

theorem longest (m r : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s 27 ∧ Fits s m r) ↔
      30≤m ∧ 7≤r := by
  rw [sharp]
  simp only [Offer,frontier,offer_cons,offer_nil,or_false]
  simp only [Covers]
  omega

end LangtonsAnt.Bilateral.Plate
