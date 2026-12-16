import SignGridMerge

/-!
# Charging ordered defects to distinct non-diagonal phase pairs

For the second endpoint, its residue modulo d is fixed by the first
and its quotient cannot be the same as the first endpoint's quotient.
Deleting this forbidden entry leaves P/d−1 labels per first phase.
-/

namespace LangtonsAnt.SignTrace.Grid

def drop (a b : Nat) := if b<a then b else b-1

def card (P d : Nat) (x : Nat × Nat) :=
  (x.1%P,drop (stripe P d x.1) (stripe P d x.2))

def table (P d : Nat) :=
  (List.range P).flatMap fun a => (List.range (P/d-1)).map fun b => (a,b)

variable {s : State} {T P i j k l d : Nat}

theorem Defect.diff (h : Defect s T P i j) (hf : Forward s T P)
    (hd : d∣P) (h4 : d∣4) : stripe P d i≠stripe P d j :=
  fun hh => h.off hf (stripe_eq hd h4 h.hue hh)

theorem card_unique (hf : Forward s T P) (hd : d∣P) (h4 : d∣4)
    (h : Defect s T P i j) (g : Defect s T P k l)
    (he : card P d (i,j)=card P d (k,l)) : i=k ∧ j=l := by
  simp only [card,Prod.mk.injEq] at he
  obtain ⟨hi,hc⟩ := he
  have hx : stripe P d i=stripe P d k := by rw [stripe,stripe,hi]
  have hy := h.diff hf hd h4
  have hz := g.diff hf hd h4
  rw [hx] at hc hy
  have hh : stripe P d j=stripe P d l := by
    unfold drop at hc
    repeat' first | omega | split at hc
  have hmod {a b : Nat} (h : Defect s T P a b) : b%P%d=a%P%d := by
    rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,
      ←Nat.mod_mod_of_dvd b h4,←Nat.mod_mod_of_dvd a h4,h.hue]
  have hb := Nat.mod_add_div (j%P) d
  unfold stripe at hh
  rw [hmod h,hi,←hmod g,hh,Nat.mod_add_div] at hb
  exact unique_defect hf h g hi hb.symm

theorem card_ok (hf : Forward s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4)
    (h : Defect s T P i j) : card P d (i,j)∈table P d := by
  have hh := h.diff hf hd h4
  have hi := stripe_bound hp hd h4 i
  have hj := stripe_bound hp hd h4 j
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt i hp),
    List.mem_map.mpr ⟨_,List.mem_range.mpr ?_,rfl⟩⟩
  dsimp only
  unfold drop
  split <;> omega

theorem size (P d : Nat) : (table P d).length=P*(P/d-1) := by
  have len (L : List Nat) : (L.flatMap fun a =>
      (List.range (P/d-1)).map fun b => (a,b)).length=L.length*(P/d-1) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [table,len,List.length_range]

theorem defects (hf : Forward s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length≤P*(P/d-1) ∧
      ∀ i j, (i,j)∈L ↔ Defect s T P i j := by
  obtain ⟨L,hn,hl,he⟩ := roster (fun x : Nat × Nat => Defect s T P x.1 x.2)
    (card P d) (table P d) (by
      rintro ⟨i,j⟩ ⟨k,l⟩ hi hj hc
      exact Prod.mk.injEq _ _ _ _ |>.mpr (card_unique hf hd h4 hi hj hc))
  rw [size] at hl
  refine ⟨L,hn,hl,?_⟩
  intro i j
  rw [he]
  exact ⟨And.left,fun h => ⟨h,card_ok hf hp hd h4 h⟩⟩

end LangtonsAnt.SignTrace.Grid
