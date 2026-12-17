import SignRecallCarry

/-!
# A uniform age decrease settles, including permanently fresh phases

At each residue, choose the least attained finite threshold after
the cutoff, if any. Once reached it cannot keep decreasing, and
the upper-threshold test at this minimum propagates forever.
No uniform bound on the first attainment time is assumed.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

theorem NoOlder.phase (h : NoOlder f P T) (r : Nat) :
    (∀ j, T≤j → j%P=r → ∀ e, ¬Seen f j e) ∨
    ∃ B d, T≤B ∧ B%P=r ∧ 0<d ∧
      ∀ j, B≤j → j%P=r → ∀ e, (Seen f j e ↔ d≤e) := by
  let A := fun e => ∃ j, T≤j ∧ j%P=r ∧ Seen f j e
  by_cases hh : ∃ e, A e
  · obtain ⟨d,⟨B,hb,hm,hd⟩,hl⟩ := exists_first_nat A hh
    have hp : 0<d := by
      by_cases hz : d=0
      · rw [hz] at hd
        exact False.elim (empty _ _ hd)
      omega
    refine .inr ⟨B,d,hb,hm,hp,?_⟩
    intro j hj hr e
    constructor
    · intro he
      by_cases hs : e<d
      · exact False.elim (hl e hs ⟨j,by omega,hr,he⟩)
      omega
    intro he
    have hw := Edge.march (P:=P) (f:=fun i => Seen f i d)
      (fun i hi => h i hi d) hb hd (d:=j-B)
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hr.trans hm.symm)))
    rw [Nat.add_sub_cancel' hj] at hw
    exact hw.raise he
  exact .inl (fun j hj hr e he => hh ⟨e,j,hj,hr,he⟩)

theorem NoOlder.exact (h : NoOlder f P T) : ∃ B, Exact f P B := by
  by_cases hp : 0<P
  · let R := fun r j => j%P=r ∧ ∃ e, Seen f (j+P) e ∧ ¬Seen f j e
    have hh (r : Nat) : ∃ B, ∀ j, B≤j → ¬R r j := by
      rcases h.phase r with he|⟨B,d,_,_,_,he⟩
      · refine ⟨T,?_⟩
        rintro j hj ⟨hr,e,hg,_⟩
        exact he _ (by omega) (by rw [Nat.add_mod_right,hr]) e hg
      refine ⟨B,?_⟩
      rintro j hj ⟨hr,e,hg,hn⟩
      exact hn ((he j hj hr e).mpr
        ((he (j+P) (by omega) (by rw [Nat.add_mod_right,hr]) e).mp hg))
    obtain ⟨B,hb⟩ := Blink.union R (List.range P) hh
    refine ⟨max B T,?_⟩
    intro j hj e
    exact ⟨h j (by omega) _,fun he => Classical.byContradiction (fun hn =>
      hb _ (List.mem_range.mpr (Nat.mod_lt j hp)) j (by omega) ⟨rfl,e,he,hn⟩)⟩
  rw [show P=0 by omega]
  exact ⟨0,fun _ _ _ => Iff.rfl⟩

theorem no_older_iff : (∃ T, NoOlder f P T) ↔ ∃ T, Exact f P T :=
  ⟨fun ⟨_,h⟩ => h.exact,fun ⟨T,h⟩ => ⟨T,fun j hj d => (h j hj d).mp⟩⟩

theorem keeps_iff : (∃ T, Keeps f P T) ↔ ∃ T, Exact f P T :=
  ⟨fun ⟨_,h⟩ => no_older_iff.mp h.noOlder,fun ⟨T,h⟩ => ⟨T,h.keeps⟩⟩

def Capped (f : Nat → α) := ∃ W, ∀ i j, Prev f i j → j-i≤W

theorem Exact.bound (h : Exact f P T) (hp : 0<P) (hj : Seen f j d) :
    Seen f j (T+P) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hh : j<T+P
    · obtain ⟨i,hi,_,he⟩ := hj
      exact ⟨i,hi,by omega,he⟩
    have hc := h (j-P) (by omega)
    rw [Nat.sub_add_cancel (by omega : P≤j)] at hc
    exact (hc _).mp (ih (j-P) (by omega) ((hc _).mpr hj))

theorem Exact.capped (h : Exact f P T) (hp : 0<P) : Capped f := by
  refine ⟨T+P,?_⟩
  intro i j he
  exact he.threshold.mp (h.bound hp (he.threshold.mpr (Nat.le_refl _)))

theorem Thresholds.exact (h : Thresholds f P) (hg : Capped f) : ∃ T, Exact f P T := by
  apply keeps_iff.mp
  obtain ⟨W,hw⟩ := hg
  obtain ⟨T,ht⟩ := thresholds_iff.mp h (W+1)
  exact ⟨T,fun i j hi he => ht i j hi (Nat.lt_succ_of_le (hw i j he)) he⟩

end LangtonsAnt.SignTrace.Grid.Local.Recall
