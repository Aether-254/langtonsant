import PocketBounds
import PocketIntegral

/-!
# Residence with unrestricted re-entry, charged to queried rows

At width at most nine, no initial-support assumption is required.
Only initially black cells actually queried inside the chosen columns
can create a row charge. Each exterior query can create at most one
extra row and counts once towards side leakage.
-/

namespace LangtonsAnt.Mouth.Pocket
open Local (outside depth beyond)
noncomputable section

variable {X Y B : Int} {s : State} {n W H M K : Nat} {rows : List Int}

theorem on_queries {f g : Point → Prop}
    (h : ∀ i, i<n → f (run s i).pos → g (run s i).pos) :
    tally f s n ≤ tally g s n := by
  have hd : (times f s n).Nodup := List.nodup_range.sublist List.filter_sublist
  apply hd.length_le_of_subset
  intro i hi
  obtain ⟨hm,he⟩ := List.mem_filter.mp hi
  have hf := @of_decide_eq_true _ (Classical.propDecidable _) he
  exact List.mem_filter.mpr ⟨hm,@decide_eq_true _ (Classical.propDecidable _)
    (h _ (List.mem_range.mp hm) hf)⟩

def charge (W H K : Nat) := (33*K+83*H+13)*(4*H+1)^(depth W+1)

theorem charge_mono (W : Nat) {a b : Nat} (h : a≤b) (K : Nat) :
    charge W a K ≤ charge W b K := by
  unfold charge
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem enclosed (hb : Y≤B)
    (he : ∀ i, i≤n → Y≤(run s i).pos.2 →
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+H)
    (hk : outside X Y W s n ≤ K) :
    upper Y s n ≤ charge W H K := by
  have hh : upper Y s n ≤ upper B s n :=
    on_queries (fun i hi hy => (he i (by omega) hy).1)
  have ht : spill X B W H s n ≤ outside X Y W s n := by
    apply on_queries
    intro i hi hp
    unfold miss at hp
    have := he i (by omega) (by omega)
    unfold beyond
    omega
  exact Nat.le_trans hh (total (Nat.le_trans ht hk))

theorem covered (hw : W≤9) (hc : Cover X Y W s n rows) (hk : outside X Y W s n ≤ K) :
    upper Y s n ≤ charge W (12*rows.length+25) K := by
  obtain ⟨B,hb,he⟩ := spread hw hc
  exact enclosed hb he hk

theorem covered_from_below (hw : W≤9) (hc : Cover X Y W s n rows)
    (hy : s.pos.2<Y) (hk : outside X Y W s n ≤ K) :
    upper Y s n ≤ charge W (12*rows.length+12) K :=
  enclosed (Int.le_refl Y) (fun i hi hl => ⟨hl,height hw hc hy i hi⟩) hk

def Ink (X Y : Int) (W : Nat) (s : State) (n : Nat) (rows : List Int) : Prop :=
  ∀ i, i<n → Y≤(run s i).pos.2 → (run s i).pos.2≠s.pos.2 →
    X≤(run s i).pos.1 → (run s i).pos.1<X+W →
    s.board (run s i).pos=true → (run s i).pos.2∈rows

def exterior (X Y : Int) (W : Nat) (s : State) (n : Nat) :=
  (times (fun p => Y≤p.2 ∧ beyond X W p) s n).map fun i => (run s i).pos.2

theorem combined (hi : Ink X Y W s n rows) :
    Cover X Y W s n (rows ++ exterior X Y W s n) := by
  intro i ht hy hr hp
  apply List.mem_append.mpr
  by_cases hx : beyond X W (run s i).pos
  · refine Or.inr (List.mem_map.mpr ⟨i,?_,rfl⟩)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ht,
      @decide_eq_true _ (Classical.propDecidable _) ⟨hy,hx⟩⟩
  have hc : s.board (run s i).pos=true := hp.resolve_left hx
  unfold beyond at hx
  exact Or.inl (hi _ ht hy hr (by omega) (by omega) hc)

theorem combined_length (rows : List Int) (X Y : Int) (W : Nat) (s : State) (n : Nat) :
    (rows ++ exterior X Y W s n).length = rows.length + outside X Y W s n := by
  rw [List.length_append,exterior,List.length_map]
  rfl

def budget (W M K : Nat) := charge W (12*(M+K)+25) K

theorem occupation (hw : W≤9) (hi : Ink X Y W s n rows)
    (hm : rows.length≤M) (hk : outside X Y W s n≤K) :
    upper Y s n ≤ budget W M K := by
  have h := covered hw (combined hi) hk
  rw [combined_length] at h
  exact Nat.le_trans h (charge_mono W (by omega) K)

theorem from_below (hw : W≤9) (hi : Ink X Y W s n rows) (hy : s.pos.2<Y)
    (hm : rows.length≤M) (hk : outside X Y W s n≤K) :
    upper Y s n ≤ charge W (12*(M+K)+12) K := by
  have h := covered_from_below hw (combined hi) hy hk
  rw [combined_length] at h
  exact Nat.le_trans h (charge_mono W (by omega) K)

end
end LangtonsAnt.Mouth.Pocket
