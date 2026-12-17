import MooringJoin

/-!
# Quantify all gains from joining surplus cuts

The two inequalities compare the same two lists of
stretches. The price gain is at least one and at most
eighty times the number of discarded cuts. Equal lengths
cannot change the list.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

structure Trade (ds ts : List Nat) : Prop where
  fewer : ts.length ≤ ds.length
  rebate : (ds.map fee).sum + ds.length ≤ (ts.map fee).sum + ts.length
  ceiling : (ts.map fee).sum + 80*ts.length ≤ (ds.map fee).sum + 80*ds.length
  same : ds.length=ts.length → ds=ts

variable {ds ts us : List Nat}

theorem Trade.ident (ds : List Nat) : Trade ds ds :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _ => rfl⟩

theorem Trade.compose (h : Trade ds ts) (g : Trade ts us) : Trade ds us := by
  refine ⟨Nat.le_trans g.fewer h.fewer,Nat.le_trans h.rebate g.rebate,
    Nat.le_trans g.ceiling h.ceiling,?_⟩
  intro e
  have a := h.fewer
  have b := g.fewer
  exact (h.same (by omega)).trans (g.same (by omega))

theorem Trade.cons (h : Trade ds ts) (k : Nat) : Trade (k::ds) (k::ts) := by
  have a := h.rebate
  have b := h.ceiling
  refine ⟨Nat.succ_le_succ h.fewer,?_,?_,?_⟩
  · simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
  · simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
  intro e
  rw [h.same (by simpa using e)]

theorem Trade.fold (e : 0<k) (z : ∀ m∈ts, 0<m) :
    Trade (k::ts) (blend k ts) := by
  cases ts with
  | nil => exact Trade.ident _
  | cons m ms =>
    have hb := bounded_join m k
    have ht := strict_join (z m List.mem_cons_self) e
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp only [blend,List.length_cons,List.map_cons,List.sum_cons] <;> omega

theorem Trade.best (h : Trade ds ts) :
    (ds.map fee).sum ≤ (ts.map fee).sum ∧
    ((ds.map fee).sum=(ts.map fee).sum ↔ ds=ts) := by
  have a := h.rebate
  have b := h.fewer
  exact ⟨by omega,fun p => h.same (by omega),fun p => by rw [p]⟩

#print axioms Trade.ident
#print axioms Trade.compose
#print axioms Trade.cons
#print axioms Trade.fold
#print axioms Trade.best
end LangtonsAnt.Foreland.Mooring
