import QuietEdge

/-!
# Bounded quiet replay is exact with all live sites recent

The fuel counts transitions. An accepted replay of n transitions
uses n+1 consecutive W-keys. On an arbitrary board actual quiet
duration can be shorter; its keys agree with the deterministic
successors only until the first event.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Ledger (model)
open Pigment.Prism (tree)
open Lexicon (mark)

def duration : Nat → List Bool → Nat
  | 0, _ => 0
  | F+1, x => if accepts x then duration F (successor x)+1 else 0

variable {s : State} {W a n F : Nat} {x : List Bool}

theorem decompose (s : State) (W a n : Nat) :
    mark s W a (n+1)=0 ↔
      cacheMissBit s W a=false ∧ cacheEviction s W a=[] ∧ mark s W (a+1) n=0 := by
  rw [Nat.add_comm n 1,Lexicon.split]
  constructor
  · intro h
    have he := Lexicon.empty (by omega : mark s W a 1=0) (Nat.zero_lt_succ 0)
    exact ⟨he.1,he.2,by omega⟩
  · rintro ⟨hm,he,h⟩
    rw [h,Nat.add_zero]
    simp [mark,sumFrom,eventMass,bitInt,hm,he]

theorem fuel (F : Nat) (x : List Bool) : duration F x ≤ F := by
  induction F generalizing x with
  | zero => exact Nat.le_refl _
  | succ F ih =>
    rw [duration]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

theorem simulated (hW : 0<W) (ha : W≤a) (hz : mark s W a n=0) (hf : n≤F) :
    n≤duration F (readSuffix s W a) := by
  induction n generalizing a F with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases F with
    | zero => omega
    | succ F =>
      obtain ⟨hm,he,ht⟩ := (decompose _ _ _ _).mp hz
      rw [duration,ite_eq_left ((accepted hW ha hm).mpr he),(advance hW ha hm).2]
      exact Nat.succ_le_succ (ih (by omega) ht (by omega))

theorem realized (hW : 0<W) (ha : W≤a) (hs : Stored s W a) (F : Nat) :
    mark s W a (duration F (readSuffix s W a))=0 := by
  induction F generalizing a with
  | zero => rfl
  | succ F ih =>
    rw [duration]
    split
    · next hh =>
      have hm := hs.no_miss
      have he := (accepted hW ha hm).mp hh
      rw [(advance hW ha hm).2]
      exact (decompose _ _ _ _).mpr ⟨hm,he,ih (by omega) (Stored.next hW hs he)⟩
    · rfl

theorem exact (hW : 0<W) (ha : W≤a) (hs : Stored s W a) (hf : n≤F) :
    mark s W a n=0 ↔ n≤duration F (readSuffix s W a) :=
  ⟨fun hz => simulated hW ha hz hf,
    fun h => TwoWay.zero (realized hW ha hs F) h⟩

theorem canonical (hW : 0<W) (hx : x∈tree W) (F : Nat) :
    mark (model x).toState W W (duration F x)=0 := by
  have hh := realized hW (Nat.le_refl W) (model_initial hx).2.2.2 F
  rwa [model_key hx] at hh

theorem next_key (hW : 0<W) (hx : x∈tree W) : successor x∈tree W := by
  have h := (advance hW (Nat.le_refl W) (model_initial hx).2.2.2.no_miss).2
  rw [model_key hx] at h
  rw [h]
  exact Lexicon.physical _ _ _

theorem cap (hW : 0<W) (ha : W≤a) (hz : mark s W a n=0) : n<TwoWay.cost W :=
  TwoWay.short hW ha (by decide) (TwoWay.paid s hW ha n) hz

theorem paid (hW : 0<W) (hx : x∈tree W) (F : Nat) : duration F x<TwoWay.cost W :=
  cap hW (Nat.le_refl W) (canonical hW hx F)

end LangtonsAnt.BlackCountBound.Sluice.Exact
