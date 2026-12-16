import CacheEdges

/-!
# Validate the whole rank and endpoint table before considering any stamp
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

open Punch.Bright Chart
attribute [local irreducible] Local

def line (C : Nat) (f : Nat → Option Nat) (t : Table) (z : Nat) :=
  let q := row t z
  decide (q.1<C) && decide (q.2<C) &&
    match f z with
    | none => q.1==0 && q.2==z
    | some y =>
      let c := row t y
      if q.1=0 then q.2==z && c.2==z
      else q.1==c.1+1 && q.2==c.2

def rows (C : Nat) (f : Nat → Option Nat) (t : Table) :=
  t.size==C && (List.range C).all (line C f t)

def Checked (C : Nat) (f : Nat → Option Nat) (t : Table) :=
  t.size=C ∧ (∀ z<C, R t z<C ∧ B t z<C) ∧ Chart.Guide f (R t) (B t)

variable {C z k : Nat} {f : Nat → Option Nat} {t : Table}

theorem line_iff :
    line C f t z=true ↔ (R t z<C ∧ B t z<C) ∧ Local f (R t) (B t) z := by
  unfold line R B Local
  cases f z with
  | none => simp
  | some y => by_cases he : (row t z).1=0 <;> simp [he]

theorem rows_iff (hf : Closed f C) : rows C f t=true ↔ Checked C f t := by
  simp only [rows,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,line_iff]
  constructor
  · rintro ⟨hs,he⟩
    refine ⟨hs,fun z hz => (he z hz).1,fun z => ?_⟩
    by_cases hz : z<C
    · exact (he z hz).2
    have hn : f z=none := by
      cases hx : f z with
      | none => rfl
      | some y => exact (hz (hf _ _ hx).1).elim
    have ho : t[z]?=none := Array.getElem?_eq_none (by omega)
    simp [Local,hn,R,B,row,ho]
  rintro ⟨hs,hb,hg⟩
  exact ⟨hs,fun z hz => ⟨hb z hz,hg z⟩⟩

theorem checked_break (hf : Closed f C) (ht : rows C f t=true)
    (hc : Claim f (R t) z k) : z<C ∧ 0<k ∧ k≤C ∧ Circuit f z k := by
  obtain ⟨_,hb,hg⟩ := (rows_iff hf).mp ht
  have hh := Chart.circuit hg hc
  obtain ⟨_,y,he,rfl⟩ := hc
  obtain ⟨hz,hy⟩ := hf _ _ he
  exact ⟨hz,Nat.succ_pos _,(hb y hy).1,hh⟩

theorem safe (hf : Closed f C) (ht : rows C f t=true) (hz : 0<Chart.cost f (R t) z) :
    z<C ∧ Chart.cost f (R t) z≤C ∧ Circuit f z (Chart.cost f (R t) z) := by
  obtain ⟨hs,_,hb,hc⟩ := checked_break hf ht (Chart.paid hz)
  exact ⟨hs,hb,hc⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.line_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.rows_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.checked_break
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.safe
