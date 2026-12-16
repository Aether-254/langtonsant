import SignBlinkChain

/-!
# A single roster covering all gains, even before the last loss

Pairs are ordered in this count. Unlike the loss budget, the gain
budget does not use a bound on returns to the first P query sites.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

variable {s : State} {T P d i j a b : Nat}

theorem sides (h : NoPulse s T P) (hd : d∣P) (h4 : d∣4) (he : Defect s T P i j) :
    stripe P d i≠stripe P d j ∧ i%P%d=j%P%d := by
  refine ⟨fun hx => off h he (stripe_eq hd h4 he.hue hx),?_⟩
  rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,
    ←Nat.mod_mod_of_dvd i h4,←Nat.mod_mod_of_dvd j h4,he.hue]

theorem charged (h : NoPulse s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4)
    (he : Defect s T P i j) (hg : Defect s T P a b)
    (hc : card P d (i,j)=card P d (a,b)) : (i,j)=(a,b) := by
  simp only [card,Prod.mk.injEq] at hc ⊢
  obtain ⟨hi,hc⟩ := hc
  obtain ⟨hl,hm⟩ := sides h hd h4 he
  obtain ⟨hr,hn⟩ := sides h hd h4 hg
  have hx : stripe P d i=stripe P d a := by rw [stripe,stripe,hi]
  rw [hx] at hl hc
  have hh : stripe P d j=stripe P d b := by
    unfold drop at hc
    repeat' first | omega | split at hc
  have hb := Nat.mod_add_div (j%P) d
  unfold stripe at hh
  rw [←hm,hi,hn,hh,Nat.mod_add_div] at hb
  exact gain_unique h hp he hg hi hb.symm

theorem ordered_gains (h : NoPulse s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length≤P*(P/d-1) ∧
      ∀ i j, (i,j)∈L ↔ Defect s T P i j := by
  obtain ⟨L,hn,hl,he⟩ := roster (fun x : Nat × Nat => Defect s T P x.1 x.2)
    (card P d) (table P d) (by
      rintro ⟨i,j⟩ ⟨a,b⟩ he hg hc
      exact charged h hp hd h4 he hg hc)
  rw [Grid.size] at hl
  refine ⟨L,hn,hl,?_⟩
  intro i j
  rw [he]
  refine ⟨And.left,fun he => ⟨he,?_⟩⟩
  have hi := stripe_bound hp hd h4 i
  have hj := stripe_bound hp hd h4 j
  have hh := (sides h hd h4 he).1
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt i hp),
    List.mem_map.mpr ⟨_,List.mem_range.mpr ?_,rfl⟩⟩
  dsimp only
  unfold drop
  split <;> omega

end LangtonsAnt.SignTrace.Grid.Blink
