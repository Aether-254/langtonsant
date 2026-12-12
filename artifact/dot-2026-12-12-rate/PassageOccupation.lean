import PassageCatalogue

/-!
# Amortized occupation of shelves

Each slot can be occupied by at most one fresh cut at any instant before
a finite passage certificate. This remains true even on long excursions
back west: closed excursions at an already reached cut are not discarded.
-/
namespace LangtonsAnt.FinitePassage
namespace Catalogue

theorem occupied_reached {s : State} {X : Int} {N : Nat} (h : shape s X N ≠ []) :
    ∃ i ≤ N, X ≤ (run s i).pos.1 := by
  cases he : stack X s N with
  | nil => exact (h (by simp [shape,he,normalized])).elim
  | cons b w =>
    obtain ⟨e,he',hc,_⟩ := stack_height_mem (show b ∈ stack X s N by simp [he])
    exact ⟨e+1,by omega,hc.2⟩

theorem reached_occupied {s : State} {X : Int} {N : Nat}
    (h₀ : s.pos.1 < X) (hr : ∃ i ≤ N, X ≤ (run s i).pos.1) : stack X s N ≠ [] := by
  obtain ⟨i,hi,he⟩ := hr
  obtain ⟨e,he₀,he',hc⟩ := crossing_after (s := s) (i := 0) (by omega) h₀ he
  have h := stack_grows he₀ (show e < N by omega) hc
  intro hnil
  rw [hnil,List.length_nil] at h
  omega

/-- Occupation bound at a single instant, including completed excursions. -/
theorem slot_bound {s : State} {A : Int} {M N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A M) (hN : N ≤ M)
    {F : List (List Int)} (hf : ∀ w ∈ F, w ≠ [])
    {xs : List Int} (hn : xs.Nodup)
    (hc : ∀ X ∈ xs, A ≤ X ∧ shape s X N ∈ F) : xs.length ≤ F.length := by
  let f := fun X => shape s X N
  have inj {X Y} (hx : X ∈ xs) (hy : Y ∈ xs) (hne : X ≠ Y) : f X ≠ f Y := by
    obtain ⟨hxa,hxe⟩ := hc X hx
    obtain ⟨hya,hye⟩ := hc Y hy
    by_cases h : X < Y
    · exact hd.reached h₀ hw hN hxa h (occupied_reached (hf _ hye))
        ((stack X s N).headD 0) ((stack Y s N).headD 0)
    · exact Ne.symm (hd.reached h₀ hw hN hya (by omega) (occupied_reached (hf _ hxe))
        ((stack Y s N).headD 0) ((stack X s N).headD 0))
  have hn' : (xs.map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.Pairwise.map (R := fun a b => f a ≠ f b) f (fun _ _ h => h)
    exact (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem (fun ha hb hn => inj ha hb hn)
  have hsub : xs.map f ⊆ F := by
    intro y hy
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hy
    exact (hc X hx).2
  simpa only [List.length_map] using hn'.length_le_of_subset hsub

def totalFee (s : State) (F : List (List Int)) (N : Nat) (xs : List Int) : Nat :=
  (xs.map fun X => fee s X F N).sum

private theorem totalFee_cons (s : State) (F : List (List Int)) (N : Nat)
    (X : Int) (xs : List Int) :
    totalFee s F N (X::xs) = fee s X F N + totalFee s F N xs := by
  simp [totalFee]

theorem totalFee_step (s : State) (F : List (List Int)) (N : Nat) (xs : List Int) :
    totalFee s F (N+1) xs = totalFee s F N xs +
      (xs.filter (fun X => decide (shape s X N ∈ F))).length := by
  induction xs with
  | nil => simp [totalFee]
  | cons X xs ih =>
    rw [totalFee_cons,totalFee_cons,ih,fee]
    by_cases h : shape s X N ∈ F <;> simp [h] <;> omega

/-- Integral of the simultaneous occupation bound. -/
theorem totalFee_bound {s : State} {A : Int} {M N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A M) (hN : N ≤ M)
    {F : List (List Int)} (hf : ∀ w ∈ F, w ≠ [])
    {xs : List Int} (hn : xs.Nodup)
    (hc : ∀ X ∈ xs, A ≤ X) : totalFee s F N xs ≤ N*F.length := by
  induction N with
  | zero =>
    clear hn hc hN
    induction xs with
    | nil => simp [totalFee]
    | cons X xs ih => rw [totalFee_cons,fee,Nat.zero_add];exact ih
  | succ n ih =>
    have h := ih (by omega)
    have hslot := slot_bound h₀ hw hd (show n ≤ M by omega) hf
      (xs := xs.filter (fun X => decide (shape s X n ∈ F))) (List.filter_sublist.nodup hn) (by
        intro X hx
        obtain ⟨hx',hm⟩ := List.mem_filter.mp hx
        exact ⟨hc X hx',of_decide_eq_true hm⟩)
    rw [totalFee_step,Nat.succ_mul]
    exact Nat.add_le_add h hslot

theorem totalFee_floor {s : State} {F : List (List Int)} {N D : Nat} {xs : List Int}
    (hc : ∀ X ∈ xs, D ≤ fee s X F N) : D*xs.length ≤ totalFee s F N xs := by
  induction xs with
  | nil => simp [totalFee]
  | cons X xs ih =>
    have h := ih (fun Y hy => hc Y (List.mem_cons_of_mem X hy))
    have hx := hc X (by simp)
    rw [totalFee_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

def Expired (s : State) (N k J : Nat) (X : Int) : Prop :=
  ∃ j < J, deadline k j ≤ fee s X (shelf k j) N

/-- Across J shelves, only J*N/k² cuts can exhaust a budget. -/
theorem expired_bound {s : State} {A : Int} {M N k J : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A M) (hN : N ≤ M)
    {xs : List Int} (hn : xs.Nodup)
    (hc : ∀ X ∈ xs, A ≤ X ∧ Expired s N k J X) : k*k*xs.length ≤ J*N := by
  induction J generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons X xs =>
      obtain ⟨_,j,hj,_⟩ := hc X (by simp)
      omega
  | succ j ih =>
    obtain ⟨ys,zs,ny,nz,hl,hy,hz⟩ := split_list xs
      (fun X => deadline k j ≤ fee s X (shelf k j) N) hn
    have hold := ih nz (by
      intro X hx
      obtain ⟨hx',hno⟩ := hz X hx
      obtain ⟨ha,i,hi,hfee⟩ := hc X hx'
      have hne : i ≠ j := by intro he;subst i;exact hno hfee
      exact ⟨ha,i,by omega,hfee⟩)
    have hnew : k*k*ys.length ≤ N := by
      have hlow := totalFee_floor (s := s) (N := N) (D := deadline k j) (F := shelf k j)
        (xs := ys) (fun X h => (hy X h).2)
      have hhi := totalFee_bound h₀ hw hd hN (F := shelf k j) (fun _ h => shelf_ne_nil h)
        ny (fun X h => (hc X (hy X h).1).1)
      have hmid := Nat.le_trans hlow (Nat.le_trans hhi (Nat.mul_le_mul_left N (shelf_length k j)))
      rw [deadline,Nat.mul_right_comm] at hmid
      exact Nat.le_of_mul_le_mul_right hmid (capacity_pos k j)
    rw [hl,Nat.mul_add,Nat.succ_mul]
    omega

end Catalogue
end LangtonsAnt.FinitePassage
