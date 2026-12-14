import FrontierLowerCaps
import FrontierUpperCap
import FrontierSevenCheck

/-!
## Eight marks on the final seven columns

The six-mark obstruction requires both endpoint crops.  The closed
7×6 test forces them to be disjoint; they cost at least 4+3, and the
column balance excludes a total of seven.
-/
namespace LangtonsAnt.VirginCorner
open TraceHull

namespace SevenBand

theorem Rim.prize {s : State} {n : Nat} {X : Int} (h : Rim s n X) : Prize s n X := by
  apply Classical.byContradiction
  intro hp
  obtain ⟨L,U,hf⟩ := (h.light hp).frame
  have hgap := hf.tall
  obtain ⟨xs,hd,hx,hb⟩ := hf.bottom Gate.Seven.certified
  obtain ⟨ys,he,hy,ht⟩ := hf.top
  have hd' : (xs ++ ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd,he,fun p ha q hc hq => ?_⟩
    subst q
    have := (hb _ ha).2.1
    have := (ht _ hc).2.1
    omega
  have hh := hf.few _ hd' (fun p hp => by
    rcases List.mem_append.mp hp with ha | ha
    · exact ⟨(hb _ ha).1,(hb _ ha).2.2⟩
    · exact ⟨(ht _ ha).1,(ht _ ha).2.2⟩)
  rw [List.length_append] at hh;omega

theorem excursion {s : State} {n : Nat} {X : Int}
    (hs : s.pos.1 < X-6) (ht : (run s n).pos.1 < X-6)
    (hf : ∀ q : Point, X-6 ≤ q.1 → s.board q = false)
    (he : ∃ i ≤ n, X ≤ (run s i).pos.1) :
    ∃ Y ≥ X, (∀ i ≤ n, (run s i).pos.1 ≤ Y) ∧ Prize s n Y := by
  obtain ⟨p,hp,hd,hu⟩ := record_mark s n X (by omega) (by omega) he
  have hb : (run s n).board p = true := by
    rw [hf _ (by omega)] at hd
    cases h : (run s n).board p <;> simp [h] at hd ⊢
  exact ⟨p.1,hp,hu,Rim.prize ⟨by omega,by omega,fun q hq => hf q (by omega),hu,p,rfl,hb⟩⟩

end SevenBand

theorem eight_charge : Charge 6 8 := by
  intro s n X hs ht hf he
  obtain ⟨Y,hY,_,xs,hd,hl,hx⟩ := SevenBand.excursion (s := s) (n := n) (X := X+6)
    (by omega) (by omega) (fun p hp => hf p (by omega)) he
  refine ⟨xs,hd,hl,fun p hp => ?_⟩
  obtain ⟨hy,_,hb⟩ := hx p hp
  exact ⟨by omega,hb⟩

end LangtonsAnt.VirginCorner
