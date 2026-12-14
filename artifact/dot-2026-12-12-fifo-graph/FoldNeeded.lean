import FoldAlignment

/-!
# Exact per-signature observation horizon

The required horizon of a phase is the maximum of its preterminal
excursion durations and its terminal delay. The required horizon of
the circuit is the maximum over all phases. Under FIFO success this
is an exact cutoff, not just a sufficient estimate.
-/

namespace LangtonsAnt.FreshPieces.Fold

def preparation (P : Nat) : State → List Int → Nat
  | _,[] => 0
  | s,y::ys => max (duration P s) (preparation P (launch (returned P s).board y) ys)

def required (P : Nat) (l : List Int) :=
  max (preparation P (launch (fun _ => false) 0) l) (delay P l)

def horizon (v : Point) (P : Nat) (l : List Int) :=
  ((orbit v P l).map (required P)).foldr max 0

variable {s : State} {v : Point} {B P n i : Nat} {l : List Int}

theorem Ready.preparation_iff (hr : Ready P s l) :
    Ready B s l ↔ preparation P s l≤B := by
  induction l generalizing s with
  | nil => simp [Ready,preparation]
  | cons y ys ih =>
    rw [Ready] at hr ⊢
    obtain ⟨hx,hp⟩ := hr
    rw [preparation]
    constructor
    · rintro ⟨hw,h⟩
      have he : returned B s=returned P s ∧ duration B s=duration P s := by
        rcases Nat.le_total P B with hb|hb
        · exact return_stable hx hb
        obtain ⟨hs,hd⟩ := return_stable hw hb
        exact ⟨hs.symm,hd.symm⟩
      rw [he.1] at h
      have ha := (ih hp).mp h
      have hb := (duration_valid B s).1
      rw [he.2] at hb
      omega
    · intro h
      obtain ⟨_,he,hi⟩ := duration_valid P s
      have hh : returned B s=returned P s := by
        rw [he] at hx ⊢
        exact returned_at (by omega) hx hi
      rw [hh]
      exact ⟨hx,(ih hp).mpr (by omega)⟩

theorem test_required (ht : test v P l=true) :
    Fits B P l ↔ required P l≤B := by
  have hs := test_settled ht (F:=P) (by omega)
  unfold Settled at hs
  rw [Fits,Settled,hs.preparation_iff,required]
  omega

private theorem fold_bound (xs : List Nat) :
    xs.foldr max 0≤B ↔ ∀ x, x∈xs → x≤B := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldr_cons]
    have hh : max y (ys.foldr max 0)≤B ↔ y≤B ∧ ys.foldr max 0≤B := by omega
    simp only [hh,ih,List.mem_cons]
    exact ⟨fun h x hx => hx.elim (fun he => he.symm ▸ h.1) (h.2 x),
      fun h => ⟨h y (.inl rfl),fun x hx => h x (.inr hx)⟩⟩

theorem horizon_iff (ht : test v P l=true) :
    horizon v P l≤B ↔ ∀ i, i<v.1.toNat → Fits B P (climb P l i) := by
  rw [horizon,fold_bound]
  constructor
  · intro h i hi
    exact (test_required (test_climb ht i).1).mpr (h _ (List.mem_map.mpr
      ⟨_,orbit_mem.mpr ⟨i,hi,rfl⟩,rfl⟩))
  intro h x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,rfl⟩ := orbit_mem.mp hr
  exact (test_required (test_climb ht i).1).mp (h i hi)

theorem test_cutoff (ht : test v P l=true) :
    circuit B l v.1.toNat=some (v,P) ↔ horizon v P l≤B := by
  rw [horizon_iff ht]
  refine ⟨fun h _ hi => circuit_fits h hi,?_⟩
  intro hf
  have hm := (test_positive ht).1
  have hh (j : Nat) (hj : j≤v.1.toNat) :
      climb B l j=climb P l j ∧ winding B l j=winding P l j ∧
        elapsed B l j=elapsed P l j := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ j ih =>
      obtain ⟨ha,hy,he⟩ := ih (by omega)
      obtain ⟨_,hd,hr,hc⟩ := test_fits (test_climb ht j).1 (hf j (by omega))
      simp only [climb,winding,elapsed,ha,hy,he,hd,hr,hc,true_and]
  obtain ⟨ha,hy,he⟩ := hh _ (Nat.le_refl _)
  obtain ⟨hc,hw⟩ := test_winding ht
  refine circuit_iff.mpr ⟨by omega,?_,ha.trans hc,
    Prod.ext (Int.toNat_of_nonneg (Int.le_of_lt hm)) (hy.trans hw),
    he.trans (test_elapsed ht)⟩
  intro i hi
  rw [(hh i (Nat.le_of_lt hi)).1]
  exact (test_fits (test_climb ht i).1 (hf i hi)).1

theorem test_cutoff_bound (ht : test v P l=true) :
    horizon v P l≤P-2*(v.1.toNat-1) :=
  (test_cutoff ht).mp (test_circuit ht (by omega))

theorem circuit_stable (h : circuit B l n=some (v,P)) {C : Nat} (hc : B≤C) :
    circuit C l n=some (v,P) := by
  have ht := circuit_sound h
  have hn : n=v.1.toNat := by
    have he := congrArg Prod.fst (circuit_iff.mp h).2.2.2.1
    simp only at he
    omega
  rw [hn] at h ⊢
  exact (test_cutoff ht).mpr (Nat.le_trans ((test_cutoff ht).mp h) hc)

#print axioms Ready.preparation_iff
#print axioms test_required
#print axioms horizon_iff
#print axioms test_cutoff
#print axioms test_cutoff_bound
#print axioms circuit_stable

end LangtonsAnt.FreshPieces.Fold
