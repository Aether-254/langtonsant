import SignTicketEnd

/-!
# The exact one-step ticket ledger

No ticket with a strictly later due time can disappear in this step.
A new ticket is possible only at the next visit to today's white site.
There may be no such visit.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

theorem Due.keep (h : Due s t j) (hk : t≤k) (hj : k≤j) : Due s k j :=
  ⟨hj,h.black,fun i hi => h.clear i (by omega)⟩

theorem Due.extend (h : Due s (t+1) j) :
    Due s t j ↔ (run s t).pos≠(run s j).pos := by
  have ho := h.order
  constructor
  · exact fun g => g.clear _ (Nat.le_refl _) ho
  intro he
  refine ⟨by omega,h.black,?_⟩
  intro i hi hj
  by_cases hm : i=t
  · rwa [hm]
  exact h.clear i (by omega) hj

theorem created (h : Next s t j) (hw : readColor s t=false) :
    Due s (t+1) j ∧ ¬Due s t j := by
  have hh := (span_iff (n:=t+1)).mpr ⟨h,Nat.lt_succ_self _,h.order,hw⟩
  exact ⟨⟨h.order,hh.black,fun k hk hl he =>
    h.clear k hk hl (he.trans h.same.symm)⟩,fun g =>
      g.clear _ (Nat.le_refl _) h.order h.same⟩

theorem new_iff :
    Due s (t+1) j ∧ ¬Due s t j ↔ Next s t j ∧ readColor s t=false := by
  constructor
  · rintro ⟨h,hn⟩
    have he : (run s t).pos=(run s j).pos :=
      Classical.byContradiction fun hx => hn (h.extend.mpr hx)
    have hm : Next s t j := ⟨h.order,he,fun k hk hl hx =>
      h.clear k hk hl (hx.trans he)⟩
    have hh := h.ink
    rw [←he] at hh
    exact ⟨hm,Span.white ⟨hm,Nat.lt_succ_self _,h.order,hh⟩⟩
  exact fun ⟨h,hw⟩ => created h hw

theorem step :
    Due s (t+1) j ↔ (Due s t j ∧ t<j) ∨ (Next s t j ∧ readColor s t=false) := by
  constructor
  · intro h
    by_cases hj : Due s t j
    · exact Or.inl ⟨hj,h.order⟩
    exact Or.inr (new_iff.mp ⟨h,hj⟩)
  rintro (⟨h,hh⟩|⟨h,hw⟩)
  · exact h.keep (Nat.le_succ _) hh
  exact (created h hw).1

theorem black (hb : readColor s t=true) : Due s (t+1) j ↔ Due s t j ∧ t<j := by
  simp [step,hb]

theorem white (hw : readColor s t=false) : Due s (t+1) j ↔ Due s t j ∨ Next s t j := by
  rw [step,and_iff_left hw]
  apply or_congr_left
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have ht := h.order
  have hm : t≠j := fun he => by rw [←he] at h;rw [now,hw] at h;contradiction
  omega

theorem distinct (h : Next s t i) (g : Next s t j) : i=j := by
  by_cases hl : i<j
  · exact (g.clear _ h.order hl h.same.symm).elim
  by_cases hr : j<i
  · exact (h.clear _ g.order hr g.same.symm).elim
  omega

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
