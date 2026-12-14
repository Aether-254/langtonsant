import FoldBitCircuit

/-!
# Exact detection of every translation of the same signature

If a list succeeds more than once, all those periods construct the
same seed. They also have the same observation horizon, by taking a
common multiple of the periods. Thus once a live circuit is found at
a fixed horizon, that one graph detects *every* positive translating
period of its seed, even if a later starting time is allowed.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {v w : Point} {P Q T B n : Nat} {l : List Int}

theorem same_test_seed (ht : test v P l=true) (hg : test w Q l=true) :
    seed P l=seed Q l :=
  ((test_settled ht (F:=P) (by omega)).unique (test_settled hg (F:=Q) (by omega))).1

theorem same_test_horizon (ht : test v P l=true) (hg : test w Q l=true) :
    horizon v P l=horizon w Q l := by
  have hp := (test_positive ht).2
  have hq := (test_positive hg).2
  have hh := ((test_highway ht).word_blocks Q 0).1
  rw [same_test_seed ht hg,Nat.mul_comm P Q,((test_highway hg).word_blocks P 0).1] at hh
  have he : scalePoint w P=scalePoint v Q := by
    rw [Prod.ext_iff] at hh
    apply Prod.ext <;> simp only [addPoint] at hh <;> omega
  rw [←horizon_power ht hq,←horizon_power hg hp,he,Nat.mul_comm P Q]

theorem test_all_translations (ht : test v P l=true) (hq : 0<Q) :
    HighwayFrom (seed P l) T Q w ↔ test w Q l=true := by
  constructor
  · intro h
    obtain ⟨hw,hc,he,hy⟩ := (test_shift_iff ht).mp h
    have hm : 0<w.1.toNat := by
      by_cases hx : w.1.toNat=0
      · rw [hx,elapsed] at he
        omega
      omega
    have hh : circuit P l w.1.toNat=some (w,Q) :=
      circuit_iff.mpr ⟨hm,fun i _ => test_horizon_live ht (by omega) i,hc,
        Prod.ext (Int.toNat_of_nonneg hw) hy,he⟩
    exact circuit_sound hh
  intro hg i _
  rw [same_test_seed ht hg]
  exact test_highway hg i (Nat.zero_le _)

theorem Code.find_all (h : Code.find B l n=some (v,P)) (hq : 0<Q) :
    HighwayFrom (seed B l) T Q w ↔ Code.find B l w.1.toNat=some (w,Q) := by
  have hc := h
  rw [Code.find_eq] at hc
  have ht := circuit_sound hc
  have hn : n=v.1.toNat := by
    have he := congrArg Prod.fst (circuit_iff.mp hc).2.2.2.1
    simp only at he
    omega
  rw [hn] at hc
  have hb := (test_cutoff ht).mp hc
  have hm := (test_positive ht).1
  have hs : Settled B l := ((horizon_iff ht).mp hb 0 (by omega)).1
  have he := (hs.unique (test_settled ht (F:=P) (by omega))).1
  rw [he,test_all_translations ht hq,Code.find_eq,circuit_exact]
  exact ⟨fun hg => ⟨hg,by rw [←same_test_horizon ht hg];exact hb⟩,And.left⟩

theorem Complete.all_translations {s : State} {X Y : Int} {t : Nat}
    (h : Complete s X Y l t) (ht : test v P l=true) (hT : t≤T) (hq : 0<Q) :
    HighwayFrom s T Q w ↔ test w Q l=true := by
  constructor
  · intro hh
    have hs := (h.prepare (Nat.le_refl _)).1
    have he := (hs.unique (test_settled ht (F:=P) (by omega))).1
    have hr := h.reference (Nat.le_refl _)
    rw [he] at hr
    apply (test_all_translations (T:=T) ht hq).mp
    apply hr.highway_iff.mp
    intro j hj
    rw [←run_add,←run_add,←Nat.add_assoc]
    exact hh _ (by omega)
  intro hg j hj
  exact h.test_highway hg j (by omega)

#print axioms same_test_seed
#print axioms same_test_horizon
#print axioms test_all_translations
#print axioms Code.find_all
#print axioms Complete.all_translations

end LangtonsAnt.FreshPieces.Fold
