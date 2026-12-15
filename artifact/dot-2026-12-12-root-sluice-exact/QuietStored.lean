import SluiceMiddle

/-!
# Finite realizations with no hidden black sites

All initially black sites of a minimal realization of x are
queried in its |x| reads. At time |x| every black site is
therefore recent. During replay this stronger invariant rules
out black misses, and is preserved by each non-evicting step.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Ledger (tape model Covered)
open Pigment.Prism (tree)
open Lexicon (mark)

def Stored (s : State) (W t : Nat) :=
  ∀ p, (run s t).board p=true → p∈recentCells s W t

variable {s : State} {f : FiniteState} {W t a n : Nat} {x : List Bool}

theorem stored_of_covered (h : Covered f W) : Stored f.toState W W := by
  intro p hp
  apply Classical.byContradiction
  intro hn
  have hu := board_unchanged_of_avoids f.toState p W
    (fun i hi he => hn ((mem_recentCells _ _ _ _).mpr ⟨i,hi,by omega,he⟩))
  rw [hu] at hp
  obtain ⟨i,hi,he⟩ := h p (of_decide_eq_true hp)
  exact hn ((mem_recentCells _ _ _ _).mpr ⟨i,hi,by omega,he⟩)

theorem model_key (hx : x∈tree W) :
    readSuffix (model x).toState W W=x := by
  rw [←Lexicon.repr,Nat.sub_self,run_zero]
  exact (Pigment.Gloss.sound hx).1

theorem model_initial (hx : x∈tree W) :
    (model x).black.Nodup ∧ (model x).black.length≤W ∧
      Covered (model x) W ∧ Stored (model x).toState W W := by
  have h := (Pigment.Ledger.least (model x) W).2.2
  rw [(Pigment.Gloss.sound hx).1] at h
  exact ⟨Pigment.Ledger.distinct _,(Pigment.Gloss.sound hx).2,h,stored_of_covered h⟩

theorem Stored.no_miss (h : Stored s W t) : cacheMissBit s W t=false := by
  cases hb : readColor s t with
  | false => simp [cacheMissBit,hb]
  | true => simp [cacheMissBit,hb,h _ hb]

theorem Stored.next (hW : 0<W) (h : Stored s W t) (he : cacheEviction s W t=[]) :
    Stored s W (t+1) := by
  intro p hp
  by_cases hh : p=(run s t).pos
  · subst p
    exact current_mem_recent_next _ hW _
  have hb : (run s t).board p=true := by
    rw [run_succ] at hp
    simpa only [step,flip_other _ hh] using hp
  apply Classical.byContradiction
  intro hn
  have hu : p∈cacheEviction s W t :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h p hb,hp⟩,decide_eq_true hn⟩
  rw [he] at hu
  contradiction

theorem Stored.run (hW : 0<W) (h : Stored s W a)
    (he : ∀ i<n, cacheEviction s W (a+i)=[]) : Stored s W (a+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact Stored.next hW (ih (fun i hi => he i (by omega))) (he n (Nat.lt_succ_self _))

theorem Stored.quiet (hW : 0<W) (h : Stored s W a) :
    mark s W a n=0 ↔ ∀ i<n, cacheEviction s W (a+i)=[] := by
  constructor
  · exact fun hz _ hi => (Lexicon.empty hz hi).2
  intro he
  induction n with
  | zero => rfl
  | succ n ih =>
    have he' : ∀ i<n, cacheEviction s W (a+i)=[] := fun i hi => he i (by omega)
    have hm := (Stored.run hW h he').no_miss
    rw [Lexicon.split,ih he',Nat.zero_add]
    simp [mark,sumFrom,eventMass,bitInt,hm,he n (Nat.lt_succ_self _)]

end LangtonsAnt.BlackCountBound.Sluice.Exact
