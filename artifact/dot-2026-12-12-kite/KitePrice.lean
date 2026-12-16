import KiteThree

/-!
# Standard continuations of exact minimum cost with three marks of slack
-/
namespace LangtonsAnt.Pigment.Kite
open Ledger Dock Strata Chronicle
set_option maxHeartbeats 750000
variable {C D N : Nat} {x : Stream}

theorem price (h : Local x N C) :
    ∃ y, Good (Minimal (C+3)) y ∧ Near y x N := by
  obtain ⟨y,m,q⟩ := neighboring h
  obtain ⟨f,b,d,e,rfl,j,p⟩ := min_present m
  obtain ⟨g,r⟩ := distant f (N+j) 0
  rw [←e]
  exact ⟨_,r.minimal p (by omega) b d,
    Near.trans (y:=trace f) (shorten r.same.reads (by omega)) q⟩

theorem any_price (h : Physical x)
    (l : Strata.price x N+3≤D) :
    ∃ y, Good (Minimal D) y ∧ Near y x N := by
  have v := Kite.price (Graft.words (N:=N) (C:=D-3) h (by omega))
  rwa [Nat.sub_add_cancel (by omega : 3≤D)] at v

theorem accumulation (p : Cap C x) (l : C+3≤D) : derive (Good (Minimal D)) x := by
  intro n
  have h : Physical x := by
    obtain ⟨f,_,e⟩ := p
    exact ⟨f.toState,e⟩
  have c := (by_prefix.mp p n).realize.2.1
  obtain ⟨y,q,v⟩ := Kite.any_price (N:=n) (D:=D) h (by omega)
  exact ⟨y,q,v,fun e => q.1.2 C (by omega) (e.symm ▸ p)⟩

#print axioms price
#print axioms any_price
#print axioms accumulation
end LangtonsAnt.Pigment.Kite
