import SignTraceShifts

/-!
# A contact deadline at an arbitrary time origin

The reference board is reset to the full board at t. All indices
in this file are absolute. An empty contact set has deadline t;
otherwise D is one past its last query. Existence is not assumed.
-/

namespace LangtonsAnt.SignTrace.Delta
open Signature (Profile Certified)
open Shifts (relative)

def atSite (s : State) (t i : Nat) := (run s t).board (run s i).pos

structure EndAt (s : State) (t D : Nat) : Prop where
  lo : t≤D
  clear : ∀ i, D≤i → atSite s t i=false
  last : t<D → atSite s t (D-1)=true

def deadline (f : FiniteState) (r : Profile) (t : Nat) :=
  t+(relative f r t).L

variable {s : State} {f : FiniteState} {r : Profile} {t i D E B : Nat}

theorem bound (h : EndAt s t D) :
    D≤B ↔ t≤B ∧ ∀ j, B≤j → atSite s t j=false := by
  constructor
  · intro hb
    exact ⟨Nat.le_trans h.lo hb,fun j hj => h.clear _ (by omega)⟩
  rintro ⟨ht,hh⟩
  exact Nat.le_of_not_lt fun hl => by
    have := h.last (by omega)
    rw [hh _ (by omega)] at this
    contradiction

theorem unique (h : EndAt s t D) (g : EndAt s t E) : D=E :=
  Nat.le_antisymm ((bound h).mpr ⟨g.lo,g.clear⟩) ((bound g).mpr ⟨h.lo,h.clear⟩)

theorem exists_iff :
    (∃ D, EndAt s t D) ↔ ∃ B, ∀ j, B≤j → atSite s t j=false := by
  constructor
  · rintro ⟨D,h⟩
    exact ⟨D,h.clear⟩
  rintro ⟨B,hh⟩
  obtain ⟨D,⟨ht,hd⟩,hle⟩ := exists_first_nat
    (fun D => t≤D ∧ ∀ j, D≤j → atSite s t j=false)
    ⟨max t B,by omega,fun j hj => hh j (by omega)⟩
  refine ⟨D,ht,hd,?_⟩
  intro he
  cases hx : atSite s t (D-1) with
  | false =>
    apply (hle (D-1) (by omega) _).elim
    refine ⟨by omega,?_⟩
    intro j hj
    by_cases hm : j=D-1
    · rw [hm,hx]
    exact hd j (by omega)
  | true => rfl

theorem origin (h : EndAt s t D) :
    D=t ↔ ∀ j, t≤j → atSite s t j=false :=
  ⟨fun he j hj => h.clear _ (by omega),
    fun hh => Nat.le_antisymm ((bound h).mpr ⟨Nat.le_refl _,hh⟩) h.lo⟩

theorem align (hr : Certified f r) (t : Nat) : EndAt f.toState t (deadline f r t) := by
  have hc := (Shifts.reset hr t).clock
  rw [FiniteState.toState_run] at hc
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · intro i hi
    unfold deadline at hi
    obtain ⟨j,hj⟩ := Nat.le.dest (show t≤i by omega)
    rw [atSite,←hj,run_add]
    exact Onset.contact hc (by omega)
  unfold deadline
  cases he : (relative f r t).L with
  | zero => omega
  | succ j =>
    intro _
    rw [he] at hc
    rw [atSite,show t+j.succ-1=t+j by omega,run_add]
    exact Onset.last hc

end LangtonsAnt.SignTrace.Delta
