import QuaySplit

/-!
# One and two additions in the actual starting pose

At overhead one no stationary invisible mark can occur.
At overhead two the decomposition allows one fixed invisible
mark, so this criterion must not be read as two distant marks.
-/
namespace LangtonsAnt.Pigment.Quay
open Strata Ledger
set_option maxHeartbeats 760000
variable {f g : FiniteState} {ps : List Point} {w : Nat} {p : Point}

def Direct (f : FiniteState) (w : Nat) :=
  ∀ N R, ∃ g, Dock.Extension f g N R w

theorem Direct.closure (d : Direct f w) :
    closure (Good (Cap (f.black.length+w))) (trace f) := by
  intro n
  obtain ⟨g,e⟩ := d n 0
  exact ⟨trace g,⟨⟨g,Nat.le_of_eq e.cost,rfl⟩,standard_trace.mpr e.road⟩,e.same.reads⟩

theorem Direct.bound (d : Direct f w) (h : Live f) :
    Tide.crest (trace f)≤f.black.length+w :=
  (Tide.limit h.min).mp d.closure

theorem Split.escape (a : Split f w ps) : Direct (stock f ps) (w-ps.length) := by
  intro n r
  obtain ⟨g,e,_⟩ := a.extend n r
  exact ⟨g,e⟩

theorem Split.empty (a : Split f w []) : Direct f w := by
  simpa only [stock,List.append_nil,List.length_nil,Nat.sub_zero] using a.escape

theorem one (h : Live f) :
    Tide.crest (trace f)≤f.black.length+1 ↔ Direct f 1 := by
  constructor
  · intro b
    obtain ⟨ps,a⟩ := (split h (Nat.zero_lt_succ _)).mp b
    have e := a.short
    have t := List.length_eq_zero_iff.mp (by omega : ps.length=0)
    rw [t] at a
    exact a.empty
  exact fun d => d.bound h

theorem uniform_one :
    Tide.Uniform 1 ↔ ∀ f, Live f → Direct f 1 := by
  rw [global (Nat.zero_lt_succ _)]
  exact ⟨fun a f h => (one h).mp ((split h (Nat.zero_lt_succ _)).mpr (a f h)),
    fun a f h => (split h (Nat.zero_lt_succ _)).mp ((one h).mpr (a f h))⟩

theorem ambient :
    (∀ f, Live f → Direct f 1) ↔
      ∀ c, derive (Good (Cap (c+1)))=Cap c :=
  uniform_one.symm.trans Tide.one

theorem alternatives (h : Live f) :
    Tide.crest (trace f)≤f.black.length+2 ↔
      Direct f 2 ∨ ∃ p, Split f 2 [p] := by
  constructor
  · intro b
    obtain ⟨ps,a⟩ := (split h (Nat.zero_lt_succ _)).mp b
    have e := a.short
    cases ps with
    | nil => exact .inl a.empty
    | cons p ps =>
      rw [List.length_cons] at e
      have u := List.length_eq_zero_iff.mp (by omega : ps.length=0)
      rw [u] at a
      exact .inr ⟨p,a⟩
  rintro (d|⟨_,a⟩)
  · exact d.bound h
  exact a.bound h

theorem two (h : Live f) :
    Tide.crest (trace f)≤f.black.length+2 ↔
      Direct f 2 ∨ ∃ p, Reserve.Unseen f.toState p ∧ Direct (stock f [p]) 1 := by
  constructor
  · intro b
    rcases (alternatives h).mp b with q|⟨p,a⟩
    · exact .inl q
    exact .inr ⟨p,a.stationary p (List.mem_cons_self ..),a.escape⟩
  rintro (q|⟨p,v,a⟩)
  · exact q.bound h
  have t : trace (stock f [p])=trace f := by
    apply (Reserve.agrees (g:=stock f [p]) (f:=f) rfl rfl).mpr
    intro i
    simp [stock,v i]
  have z := a.closure
  rw [t,show (stock f [p]).black.length+1=f.black.length+2 by simp [stock]] at z
  exact (Tide.limit h.min).mp z

theorem if_no_hidden (h : Live f) (u : ∀ p, ¬Reserve.Unseen f.toState p) (l : 0<w) :
    Tide.crest (trace f)≤f.black.length+w ↔ Direct f w := by
  constructor
  · intro b
    obtain ⟨ps,a⟩ := (split h l).mp b
    cases ps with
    | nil => exact a.empty
    | cons p _ => exact (u p (a.stationary p (List.mem_cons_self ..))).elim
  exact fun d => d.bound h

#print axioms Direct.bound
#print axioms Split.escape
#print axioms one
#print axioms uniform_one
#print axioms ambient
#print axioms alternatives
#print axioms two
#print axioms if_no_hidden
end LangtonsAnt.Pigment.Quay
