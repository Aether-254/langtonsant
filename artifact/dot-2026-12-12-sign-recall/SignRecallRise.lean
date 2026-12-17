import SignRecallFloor

/-!
# A fixed residue witnessing unbounded age losses

A rise at j says the old age is finite and the next age, P steps
later, is strictly greater (possibly infinite). On a phase supporting
cofinally many rises, every finite threshold eventually fails if the
fixed-threshold laws hold. No monotonicity of the age on that phase
is concluded.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

def Rise (f : Nat → α) (P i j : Nat) :=
  Prev f i j ∧ ¬Seen f (j+P) (j-i)

def Cold (f : Nat → α) (P r : Nat) :=
  ∀ d, ∃ T, ∀ j, T≤j → j%P=r → ¬Seen f j d

def Rising (f : Nat → α) (P r : Nat) :=
  ∀ B, ∃ i j, B≤j ∧ j%P=r ∧ Rise f P i j

def Losses (f : Nat → α) (P r : Nat) :=
  ∀ B d, ∃ i j, B≤i ∧ d<j-i ∧ j%P=r ∧ Rise f P i j

theorem Rise.lost (h : Rise f P i j) : f (i+P)≠f (j+P) := by
  have := h.1.order
  intro he
  exact h.2 ⟨i+P,by omega,by omega,he⟩

theorem rise_iff : (∃ i, Rise f P i j) ↔ ∃ d, Seen f j d ∧ ¬Seen f (j+P) d := by
  constructor
  · rintro ⟨i,hi,hn⟩
    exact ⟨j-i,hi.threshold.mpr (Nat.le_refl _),hn⟩
  rintro ⟨d,hh,hn⟩
  obtain ⟨i,hi,hd⟩ := hh.prev
  exact ⟨i,hi,fun he => hn (he.raise hd)⟩

theorem rising (hp : 0<P) : (¬∃ T, Exact f P T) ↔ ∃ r, r<P ∧ Rising f P r := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hu
    let R := fun r j => r<P ∧ j%P=r ∧ ∃ i, Rise f P i j
    have hh (r : Nat) : ∃ B, ∀ j, B≤j → ¬R r j := by
      by_cases hr : r<P
      · apply Classical.byContradiction
        intro hl
        apply hu
        refine ⟨r,hr,?_⟩
        intro B
        apply Classical.byContradiction
        intro hm
        apply hl
        refine ⟨B,?_⟩
        rintro j hj ⟨_,he,i,hi⟩
        exact hm ⟨i,j,hj,he,hi⟩
      exact ⟨0,fun _ _ hx => hr hx.1⟩
    obtain ⟨B,hb⟩ := Blink.union R (List.range P) hh
    apply hn
    apply no_older_iff.mp
    refine ⟨B,?_⟩
    intro j hj d hd
    apply Classical.byContradiction
    intro hx
    have ht := Nat.mod_lt j hp
    exact hb _ (List.mem_range.mpr ht) j hj ⟨ht,rfl,rise_iff.mpr ⟨d,hd,hx⟩⟩
  rintro ⟨r,_,hr⟩ ⟨T,ht⟩
  obtain ⟨i,j,hj,_,hi,hn⟩ := hr T
  exact hn ((ht j hj _).mp (hi.threshold.mpr (Nat.le_refl _)))

theorem Rising.cold (h : Rising f P r) (hl : Thresholds f P) : Cold f P r := by
  intro d
  obtain ⟨T,ht⟩ := hl.through d
  refine ⟨T,?_⟩
  intro j hj hr he
  obtain ⟨a,b,hb,hm,hp,hn⟩ := h j
  have hu := Edge.march (P:=P) (f:=fun k => Seen f k d)
    (fun k hk => (ht k hk d (Nat.le_refl _)).mp) hj he (d:=b-j)
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hm.trans hr.symm)))
  rw [Nat.add_sub_cancel' hb] at hu
  exact hn ((ht b (by omega) _ (hp.threshold.mp hu)).mp (hp.threshold.mpr (Nat.le_refl _)))

theorem Rising.losses (h : Rising f P r) (hc : Cold f P r) : Losses f P r := by
  intro B d
  obtain ⟨U,hu⟩ := discard f B
  obtain ⟨V,hv⟩ := hc d
  obtain ⟨i,j,hj,hm,hh⟩ := h (max U V)
  have h₁ := hv j (by omega) hm
  rw [hh.1.threshold] at h₁
  exact ⟨i,j,hu i j (by omega) hh.1,by omega,hm,hh⟩

theorem losses (hp : 0<P) (h : Thresholds f P) :
    (¬∃ T, Exact f P T) ↔ ∃ r, r<P ∧ Cold f P r ∧ Losses f P r := by
  rw [rising hp]
  constructor
  · rintro ⟨r,hr,hu⟩
    exact ⟨r,hr,hu.cold h,hu.losses (hu.cold h)⟩
  rintro ⟨r,hr,_,hu⟩
  refine ⟨r,hr,?_⟩
  intro B
  obtain ⟨i,j,hi,_,hm,hh⟩ := hu B 0
  have := hh.1.order
  exact ⟨i,j,by omega,hm,hh⟩

end LangtonsAnt.SignTrace.Grid.Local.Recall
