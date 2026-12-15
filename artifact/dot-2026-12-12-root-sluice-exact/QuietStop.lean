import QuietReplay

/-!
# Exact stopping time from a legal starting key

Use a proved upper bound for finite fuel. The canonical orbit
reaches its stopping transition without a black miss and must
then evict exactly one black site. Additional fuel cannot help.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Ledger (model)
open Pigment.Prism (tree)
open Lexicon (mark)

def reach (W : Nat) := duration (TwoWay.cost W)

variable {s : State} {W a n F : Nat} {x : List Bool}

theorem upper (hW : 0<W) (ha : W≤a) (hz : mark s W a n=0) :
    n ≤ reach W (readSuffix s W a) :=
  simulated hW ha hz (Nat.le_of_lt (cap hW ha hz))

theorem reachable (hW : 0<W) (hx : x∈tree W) :
    mark (model x).toState W W n=0 ↔ n≤reach W x := by
  constructor
  · intro hz
    have ht := upper hW (Nat.le_refl W) hz
    rwa [model_key hx] at ht
  · intro hn
    exact TwoWay.zero (canonical hW hx _) hn

theorem stable (hW : 0<W) (hx : x∈tree W) :
    duration F x=min F (reach W x) := by
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨fuel _ _,(reachable hW hx).mp (canonical hW hx F)⟩
  have ht := simulated hW (Nat.le_refl W)
    ((reachable hW hx).mpr (Nat.min_le_right F _)) (Nat.min_le_left _ _)
  rwa [model_key hx] at ht

theorem budget (hW : 0<W) (hx : x∈tree W) (hf : TwoWay.cost W≤F+1) :
    duration F x=reach W x := by
  have hc : reach W x<TwoWay.cost W := paid hW hx _
  rw [stable hW hx,Nat.min_eq_right (by omega)]

theorem ends (hW : 0<W) (hx : x∈tree W) :
    cacheMissBit (model x).toState W (W+reach W x)=false ∧
    (cacheEviction (model x).toState W (W+reach W x)).length=1 ∧
    mark (model x).toState W W (reach W x+1)=1 := by
  let t := (model x).toState
  let m := reach W x
  have hz : mark t W W m=0 := (reachable hW hx).mpr (Nat.le_refl _)
  have hs : Stored t W W := (model_initial hx).2.2.2
  have hx' := Stored.run hW hs ((Stored.quiet hW hs).mp hz)
  have hm := hx'.no_miss
  have hn : cacheEviction t W (W+m)≠[] := by
    intro he
    have ha : mark t W W (m+1)=0 := by
      rw [Lexicon.split,hz,Nat.zero_add]
      simp [mark,sumFrom,eventMass,bitInt,hm,he]
    exact (Nat.not_succ_le_self m) ((reachable hW hx).mp ha)
  have hl : (cacheEviction t W (W+m)).length=1 := by
    have hh := cacheEviction_length_le_one t W (W+m)
    have hp := List.length_pos_iff.mpr hn
    omega
  refine ⟨hm,hl,?_⟩
  change mark t W W (m+1)=1
  rw [Lexicon.split,hz,Nat.zero_add]
  simp [mark,sumFrom,eventMass,bitInt,hm,hl]

theorem at_key (hW : 0<W) (hx : x∈tree W) :
    (∃ s a, W≤a ∧ readSuffix s W a=x ∧ mark s W a n=0) ↔ n≤reach W x := by
  constructor
  · rintro ⟨s,a,ha,rfl,hz⟩
    exact upper hW ha hz
  · intro hn
    exact ⟨_,W,Nat.le_refl _,model_key hx,(reachable hW hx).mpr hn⟩

end LangtonsAnt.BlackCountBound.Sluice.Exact
