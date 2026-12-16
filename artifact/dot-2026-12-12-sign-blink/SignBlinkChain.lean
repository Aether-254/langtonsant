import SignBlinkLog

/-!
# Linked gains cannot persist as new exceptions

After the finitely many losses the forward rule holds. Even across the
earlier part of the suffix, any two gains with the same ordered phase
residues must coincide. Push their permanent equalities into that
forward tail to align their other endpoints; a later linked gain
would contradict the permanence of the first.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

variable {s : State} {T P i j a b r : Nat}

theorem forward_tail (h : NoPulse s T P) (hp : 0<P) :
    ∃ V, T≤V ∧ Forward s V P := by
  obtain ⟨W,hw⟩ := width (transient h hp) T P
  obtain ⟨L,_,_,hl⟩ := losses h hp hw
  have hh : T≤start T L := (cutoff.mp (Nat.le_refl (start T L))).1
  exact ⟨_,hh,(settle hl hh).mpr (Nat.le_refl _)⟩

theorem joined (h : NoPulse s T P) (he : Defect s T P i j) (hr : P∣r) (hl : P≤r) :
    Meets s (i+r) (j+r) := by
  have hh := gains.mp h i j he.left he.right he.before he.after
    (r-P) (Nat.dvd_sub hr (Nat.dvd_refl _))
  rwa [show i+P+(r-P)=i+r by omega,show j+P+(r-P)=j+r by omega] at hh

theorem off (h : NoPulse s T P) (he : Defect s T P i j) : i%P≠j%P :=
  fun hm => he.before (pull h he.left he.right hm (Nat.dvd_refl _) he.after)

theorem chain (h : NoPulse s T P) (hp : 0<P) (he : Defect s T P i j) (hg : Defect s T P a b)
    (hi : i%P=a%P) (hj : j%P=b%P) (hl : i≤a) : i=a ∧ j=b := by
  obtain ⟨V,_,hf⟩ := forward_tail h hp
  let u := P*(V+1)
  have hu : P∣u := Nat.dvd_mul_right _ _
  have huv : V+1≤u := Nat.le_mul_of_pos_left _ hp
  have hpu : P≤u := Nat.le_of_dvd (by omega) hu
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hi.symm)
  have hk := joined h he (Nat.dvd_add hd hu) (by omega)
  have hs := joined h hg hu hpu
  rw [show i+(a-i+u)=a+u by omega,←Nat.add_assoc j] at hk
  have hm : (j+(a-i)+u)%P=(b+u)%P :=
    Nat.add_mod_eq_add_mod_right _ ((shift j hd).trans hj)
  have hx := Grid.injective hf (by omega) (by omega) ((Eq.symm hk).trans hs) hm
  by_cases ha : i=a
  · omega
  have hh := joined h he hd (Nat.le_of_dvd (by omega) hd)
  rw [show i+(a-i)=a by omega,show j+(a-i)=b by omega] at hh
  exact (hg.before hh).elim

theorem gain_unique (h : NoPulse s T P) (hp : 0<P)
    (he : Defect s T P i j) (hg : Defect s T P a b) (hi : i%P=a%P) (hj : j%P=b%P) :
    i=a ∧ j=b := by
  by_cases hl : i≤a
  · exact chain h hp he hg hi hj hl
  obtain ⟨rfl,rfl⟩ := chain h hp hg he hi.symm hj.symm (by omega)
  exact ⟨rfl,rfl⟩

end LangtonsAnt.SignTrace.Grid.Blink
