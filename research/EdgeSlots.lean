import EdgeWalls
import ObliqueAlphabet

/-!
A fresh window of span 14, with both endpoints on horizontal axes.
At a vertical dividing line we count east crossings from the cheaper
of the two walls. Heights are relative to Y, one below the window.
-/
namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip EastExcursionReplay

structure Sill (s : State) (A B Y : Int) : Prop where
  band : Window s A B (Y+1) 14
  axis : Y%2=axisParity s

variable {s : State} {A B X Y : Int} {i n k : Nat}

def Budget (d K : Nat) := ∃ fuel C, Roof.Safe d K fuel C

structure Budgets : Prop where
  two : Budget 2 6
  three : Budget 3 10
  four : Budget 4 15
  five : Budget 5 29

def costAt : Nat → Nat
  | 0 => 3
  | 1 => 10
  | 2 => 29
  | 3 => 88
  | 4 => 15
  | 5 => 6
  | 6 => 1
  | _ => 0

theorem costs : (List.range 7).map costAt = [3,10,29,88,15,6,1] := by decide +kernel

theorem Sill.slot (w : Sill s A B Y) (hl : A+7 ≤ X) (hr : X+7 ≤ B)
    (hi : Crossing X s i) : ∃ k : Nat, k<7 ∧ weight (run s i).pos=Y+2+2*k := by
  obtain ⟨hx,he,ha⟩ := crossing_source hi
  have hw := w.band.span i (by omega) (by omega)
  have hz : (run s (i+1)).pos.1=X := by rw [he];simp only [move];omega
  have hv := w.band.span (i+1) (by omega) (by omega)
  rw [he] at hv
  have := w.axis
  refine ⟨(weight (run s i).pos-Y-2).toNat/2,?_⟩
  simp only [move,weight] at hv hw ha ⊢
  omega

theorem Sill.bound (w : Sill s A B Y) (hb : Budgets) (hl : A+7 ≤ X) (hr : X+7 ≤ B)
    (hi : Crossing X s i) (hk : k<7) (hh : weight (run s i).pos=Y+2+2*k) (n : Nat) :
    count s (run s i).pos (run s (i+1)).pos n ≤ costAt k := by
  obtain ⟨hx,he,_⟩ := crossing_source hi
  have hz : (run s (i+1)).pos.1=X := by rw [he];simp only [move];omega
  have hw : weight (run s (i+1)).pos=Y+3+2*k := by
    rw [he];simp only [move,weight] at hh ⊢;omega
  have := w.axis
  have ha : (Y+1-1)%2=axisParity s := by omega
  have ht : (Y+1+(14:Nat)+1)%2=axisParity s := by omega
  have hback : move (run s (i+1)).pos .west = (run s i).pos := by
    rw [he];simp [move]
  have hun : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hun with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hu : upperColor s (run s i).pos=true := by
      unfold upperColor;exact decide_eq_true (by omega)
    have h := (w.band.edge false 1 (run s i).pos n (by omega) (by omega)
      (by simp only [depth,Bool.false_eq_true,ite_false];omega)).2
    rw [hu] at h
    rw [he]
    exact h
  · obtain ⟨_,_,h⟩ := hb.three
    rw [he]
    exact w.band.low h ha (by omega) (by omega) (by omega) n
  · obtain ⟨_,_,h⟩ := hb.five
    rw [he]
    exact w.band.low h ha (by omega) (by omega) (by omega) n
  · obtain ⟨_,_,h⟩ := hb.five
    rw [symmetric,←hback]
    exact w.band.high_next h ht (by omega) (by omega) (by omega) n
  · obtain ⟨_,_,h⟩ := hb.four
    rw [symmetric,←hback]
    exact w.band.high h ht (by omega) (by omega) (by omega) true n
  · obtain ⟨_,_,h⟩ := hb.two
    rw [symmetric,←hback]
    exact w.band.high h ht (by omega) (by omega) (by omega) true n
  · have hu : upperColor s (run s (i+1)).pos=false := by
      unfold upperColor;exact decide_eq_false (by omega)
    have h := (w.band.edge true 0 (run s (i+1)).pos n (by omega) (by omega)
      (by simp only [depth,ite_true];omega)).2
    change count s _ (move _ .west) n ≤ _ at h
    rw [hu,hback,symmetric] at h
    exact h

def bucket (s : State) (X Y : Int) (n k : Nat) :=
  (eastEntries X s n).filter (fun i => decide (weight (run s i).pos=Y+2+2*k))

theorem bucket_le {K : Nat}
    (hcap : ∀ i, Crossing X s i → weight (run s i).pos=Y+2+2*k →
      count s (run s i).pos (run s (i+1)).pos n ≤ K) :
    (bucket s X Y n k).length ≤ K := by
  have hd : (bucket s X Y n k).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)
  have hm (t : Nat) (ht : t ∈ bucket s X Y n k) :
      t<n ∧ Crossing X s t ∧ weight (run s t).pos=Y+2+2*k := by
    obtain ⟨ht,h⟩ := List.mem_filter.mp ht
    exact ⟨(mem_eastEntries.mp ht).1,(mem_eastEntries.mp ht).2,of_decide_eq_true h⟩
  by_cases hn : ∃ i, i ∈ bucket s X Y n k
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨_,h,hk'⟩ := hm i hi
    apply Nat.le_trans _ (hcap i h hk')
    unfold count
    apply hd.length_le_of_subset
    intro j hj
    obtain ⟨hj,hj',hw⟩ := hm j hj
    have he : (run s j).pos=(run s i).pos := by
      have hx := (crossing_source h).1
      have hx' := (crossing_source hj').1
      unfold weight at hk' hw
      apply Prod.ext <;> omega
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,decide_eq_true (.inl ⟨he,by
      rw [(crossing_source hj').2.1,(crossing_source h).2.1,he]⟩)⟩
  · have h := List.eq_nil_iff_forall_not_mem.mpr (fun i hi => hn ⟨i,hi⟩)
    simp [h]

theorem Sill.bucket_bound (w : Sill s A B Y) (hb : Budgets) (hl : A+7 ≤ X) (hr : X+7 ≤ B)
    (n : Nat) (hk : k<7) : (bucket s X Y n k).length ≤ costAt k :=
  bucket_le (fun _ hi hh => w.bound hb hl hr hi hk hh n)

def Quotas (s : State) (X Y : Int) (rate : Nat → Nat) : Prop :=
  ∀ n k : Nat, k<7 → (bucket s X Y n k).length ≤ rate k

def Controls (rate : Nat → Nat) : Prop :=
  ∀ {s : State} {A B X Y : Int}, Sill s A B Y → A+7 ≤ X → X+7 ≤ B → Quotas s X Y rate

theorem Budgets.controls (hb : Budgets) : Controls costAt := by
  intro s A B X Y w hl hr n k hk
  exact w.bucket_bound hb hl hr n hk

theorem Sill.total {rate : Nat → Nat} (w : Sill s A B Y)
    (hl : A+7 ≤ X) (hr : X+7 ≤ B) (h : Quotas s X Y rate) (n : Nat) :
    (eastEntries X s n).length ≤ ((List.range 7).map rate).sum := by
  have hd : (eastEntries X s n).Nodup := List.filter_sublist.nodup List.nodup_range
  have hs : eastEntries X s n ⊆ (List.range 7).flatMap (bucket s X Y n) := by
    intro i hi
    obtain ⟨k,hk,h⟩ := w.slot hl hr (mem_eastEntries.mp hi).2
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_filter.mpr ⟨hi,decide_eq_true h⟩⟩
  exact Nat.le_trans (hd.length_le_of_subset hs)
    (length_map_sum (List.range 7) (bucket s X Y n) rate
      (fun k hk => h n k (List.mem_range.mp hk)))

theorem Sill.crossings (w : Sill s A B Y) (hb : Budgets)
    (hl : A+7 ≤ X) (hr : X+7 ≤ B) (n : Nat) :
    (eastEntries X s n).length ≤ 152 := by
  have h := w.total (rate:=costAt) hl hr (fun t _ hk => w.bucket_bound hb hl hr t hk) n
  rw [costs] at h
  exact h

#print axioms Sill.crossings
end LangtonsAnt.Oblique.Flow
