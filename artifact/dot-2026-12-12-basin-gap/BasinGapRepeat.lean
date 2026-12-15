import BasinGapCorner

/-!
# A repeated query opposite a thin parity forces a sparse column

If some other site at the same column and axis were also used, its
horizontal neighbor would occupy one of the two possible thin sites
next door. Every visit to the repeated site would then use the other
side, with its vertical neighbor already fixed by thinness. This
would force a common read color, impossible under toggling.
-/
namespace LangtonsAnt.Basin.Gap
open Tier Ford

variable {s : State} {A X : Int} {i j k : Nat} {b : Bool}

theorem later (h : s.pos.1<(run s i).pos.1) : 0<i := by
  by_cases hi : i=0
  · rw [hi,run_zero] at h;omega
  · omega

theorem Thin.avoid (h : Thin s A b) (hw : s.pos.1<X) (ha : A<X)
    (hi : (run s i).pos.1=X) (hk : (run s k).pos.1=X)
    (bi : (!axis s i)=b) (bk : (!axis s k)=b) (hne : (run s i).pos≠(run s k).pos) :
    (run s (across s i)).pos.1≠(run s (across s k)).pos.1 := by
  obtain ⟨ui,_,si,yi,_⟩ := neighbors s (later (s:=s) (i:=i) (by omega))
  obtain ⟨uk,_,_,yk,_⟩ := neighbors s (later (s:=s) (i:=k) (by omega))
  unfold side at si
  intro he
  have eq := h _ (by omega : A≤(run s (across s i)).pos.1) rfl he.symm
    (ui.trans bi) (uk.trans bk)
  rw [eq] at yi
  exact hne (Prod.ext (hi.trans hk.symm) (yi.symm.trans yk))

theorem Thin.restricted (h : Thin s A b) (hw : s.pos.1<X) (ha : A<X)
    (hi : (run s i).pos.1=X) (bi : (!axis s i)=b)
    (hij : i<j) (he : (run s i).pos=(run s j).pos)
    (hk : (run s k).pos.1=X) (bk : (!axis s k)=b) :
    (run s i).pos=(run s k).pos := by
  apply Classical.byContradiction
  intro hne
  have pi := later (s:=s) (i:=i) (by omega)
  have pk := later (s:=s) (i:=k) (by omega)
  obtain ⟨ui,vi,si,_,xi⟩ := neighbors s pi
  have sk := (neighbors s pk).2.2.1
  have hik := h.avoid hw ha hi hk bi bk hne
  apply unique (p:=(run s i).pos) _ rfl he.symm hij
  intro t ht
  have xt : (run s t).pos.1=X := by rw [ht,hi]
  have bt : (!axis s t)=b := by rw [axes ht,bi]
  have pt := later (s:=s) (i:=t) (by omega)
  obtain ⟨ut,vt,st,_,x'⟩ := neighbors s pt
  have htk := h.avoid hw ha xt hk bt bk (by rw [ht];exact hne)
  unfold side at si sk st
  apply same_read pt pi ht
  · apply h _ (by omega : A≤(run s (across s i)).pos.1) (by omega) rfl
      (ut.trans bt) (ui.trans bi)
  · exact h X (Int.le_of_lt ha) (x'.trans xt) (xi.trans hi) (vt.trans bt) (vi.trans bi)

theorem Thin.sparse (h : Thin s A b) (hw : s.pos.1<X) (ha : A<X)
    (hi : (run s i).pos.1=X) (bi : (!axis s i)=b)
    (hij : i<j) (he : (run s i).pos=(run s j).pos) : Sparse s X := by
  obtain ⟨_,vi,_,_,xi⟩ := neighbors s (later (s:=s) (i:=i) (by omega))
  intro N hN
  obtain ⟨ys,hn,hl,hh⟩ := hN
  have sub : ys⊆[(run s i).pos.2,(run s (along s i)).pos.2] := by
    intro y hy
    obtain ⟨k,_,hk⟩ := hh _ hy
    have hx : (run s k).pos.1=X := by rw [hk]
    by_cases hb : axis s k=b
    · have heq := h X (Int.le_of_lt ha) hx (xi.trans hi) hb (vi.trans bi)
      rw [hk] at heq
      exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (congrArg Prod.snd heq)))
    · have bk : (!axis s k)=b := by cases hc : axis s k <;> cases b <;> simp [hc] at hb ⊢
      have heq := h.restricted hw ha hi bi hij he hx bk
      rw [hk] at heq
      exact List.mem_cons.mpr (Or.inl (congrArg Prod.snd heq.symm))
  have := hn.length_le_of_subset sub
  rw [hl] at this
  exact (by decide : ¬(3:Nat)≤2) this

end LangtonsAnt.Basin.Gap
