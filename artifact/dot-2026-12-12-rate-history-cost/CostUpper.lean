import CostLower

/-!
# Canonical witnesses achieve the missing mass with one fixed start
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel Grid

variable {s : State} {z : Box} {v : Point} {w : Nat → Bool} {T P : Nat}

theorem upper (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) (A : Nat) :
    ∃ t≥A, ∀ k, ∃ p, Panel s z t (P*k) p ∧ Reads s p t w (P*k) ∧
      gap p (fronts s z t)+k*marks w P=k*mass v ∧
      gap p z=gap (fronts s z t) z+gap p (fronts s z t) := by
  obtain ⟨q,hq,hc⟩ := hw.2
  obtain ⟨U,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  have ht := (hw.1.anchor_project ⟨T,P,v,hp,hh⟩ hc hq).change z
  obtain ⟨t,hu,hg⟩ := ht (U+A)
  refine ⟨t,by omega,fun k => ?_⟩
  obtain ⟨p,hp',hm⟩ := projection_panel hg (P*k)
  refine ⟨p,hp',hm,?_,?_⟩
  · have h := panel_ledger hp'
    rw [matched hh hp hw hm] at h
    exact h.trans (he t (by omega) k)
  rw [add_gap hp'.1 (expands s z t),Nat.add_comm]

theorem marks_bound (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w) :
    marks w P≤mass v := by
  obtain ⟨_,_,h⟩ := upper hh hp hw (anchor s) 0
  obtain ⟨_,_,_,he,_⟩ := h 1
  rw [Nat.one_mul,Nat.one_mul] at he
  omega

theorem exact_price (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) (A : Nat) :
    ∃ t≥A, ∀ k, ∃ p, Covers p z ∧ Reads s p t w (P*k) ∧
      gap p z=k*(mass v-marks w P)+gap (fronts s z t) z := by
  obtain ⟨t,ht,h⟩ := upper hh hp hw z A
  refine ⟨t,ht,fun k => ?_⟩
  obtain ⟨p,hp',hm,he,hg⟩ := h k
  refine ⟨p,hp'.covers,hm,?_⟩
  rw [Nat.mul_sub]
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.upper
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.marks_bound
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.exact_price
