import PassageSlabs

/-!
# Logarithmic local work in crossed bands

At a common horizon, all normalized entry words on fresh cuts already
crossed by a nonperiodic ant are distinct. This supplies an explicit
entropy bound, charging *only* observations in the selected columns.
A fixed vertical range per column is sufficient, even if its location
varies from one column to the next. The alphabet argument itself only
requires the eastward entry heights.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

variable {s : State} {A B : Int} {K H N : Nat}

structure FreshBand (s : State) (A B : Int) (N : Nat) : Prop where
  west : s.pos.1 < A
  white : ∀ p : Point, A ≤ p.1 → s.board p = false
  crossed : B ≤ (run s N).pos.1

theorem FreshBand.distinct (h : FreshBand s A B N) (hp : ¬ PeriodicTail s) :
    DistinctThrough s A N := by
  intro n _ X Y hx hxy hy L J he
  obtain ⟨t,P,hP,_,hh,_⟩ := finite_passage_shift (X:=X) (Y:=Y)
    (by have := h.west;omega) hxy (fun p hq => h.white p (by omega)) hy he
  exact hp ⟨t,P,_,hP,hh⟩

def InAlphabet (s : State) (N : Nat) (alphabet : List Int) (X : Int) : Prop :=
  ∃ c : Int, ∀ h ∈ stack X s N, h-c ∈ alphabet

theorem words_length_step (alphabet : List Int) (K : Nat) :
    (words alphabet (K+1)).length = 1 + alphabet.length * (words alphabet K).length := by
  have aux (ys : List Int) :
      (ys.flatMap (fun a => (words alphabet K).map (fun w => a::w))).length =
        ys.length * (words alphabet K).length := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_map,ih,Nat.succ_mul]
      omega
  rw [words,List.length_cons,aux,Nat.add_comm]

theorem words_length_bound (alphabet : List Int) (K : Nat) :
    (words alphabet K).length ≤ (alphabet.length+1)^K := by
  induction K with
  | zero => exact Nat.le_refl 1
  | succ K ih =>
    have h₁ := Nat.mul_le_mul_left alphabet.length ih
    have h₂ : 0 < (alphabet.length+1)^K := Nat.pow_pos (by omega)
    rw [words_length_step,Nat.pow_succ,Nat.mul_comm _ (alphabet.length+1),Nat.succ_mul]
    omega

/-- Bound the number of selected columns carrying short entry words, not
necessarily consecutive. An arbitrary recentering is allowed per cut. -/
theorem short_columns {xs : List Int} {alphabet : List Int}
    (hd : DistinctThrough s A N) (hn : xs.Nodup)
    (hb : ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s N).pos.1)
    (ha : ∀ X ∈ xs, InAlphabet s N alphabet X)
    (hk : ∀ X ∈ xs, (stack X s N).length ≤ K) :
    xs.length ≤ (words alphabet K).length := by
  classical
  let shift (X : Int) := if h : X ∈ xs then Classical.choose (ha X h) else 0
  let f := fun X => key X (shift X) s N
  have inj {X Y} (hx : X ∈ xs) (hy : Y ∈ xs) (hne : X ≠ Y) : f X ≠ f Y := by
    obtain ⟨hxa,hxe⟩ := hb X hx
    obtain ⟨hya,hye⟩ := hb Y hy
    by_cases h : X < Y
    · exact hd _ (Nat.le_refl _) X Y hxa h hye _ _
    · exact Ne.symm (hd _ (Nat.le_refl _) Y X hya (by omega) hxe _ _)
  have hn' : (xs.map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.Pairwise.map (R := fun a b => f a ≠ f b) f (fun _ _ h => h)
    exact (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem (fun h₁ h₂ h => inj h₁ h₂ h)
  have hsub : xs.map f ⊆ words alphabet K := by
    intro y hy
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hy
    apply mem_words (by simpa only [f,key,List.length_map] using hk X hx)
    intro v hv
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hv
    have hs : shift X = Classical.choose (ha X hx) := by simp [shift,hx]
    rw [hs]
    exact Classical.choose_spec (ha X hx) h hh
  simpa only [List.length_map] using hn'.length_le_of_subset hsub

theorem entries_vs_hits (s : State) (X : Int) (N : Nat) :
    (stack X s N).length ≤ hits s X N + if (run s N).pos.1 = X then 1 else 0 := by
  induction N with
  | zero => simp [stack,hits,mass]
  | succ n ih =>
    unfold hits at ih ⊢
    rw [mass,stack]
    split
    · rename_i he
      have := x_step_bounds s n
      rw [List.length_cons]
      simp only [decide_eq_true_eq]
      split at ih <;> split <;> split <;> omega
    · simp only [decide_eq_true_eq]
      split at ih <;> split <;> split <;> omega

def bill (s : State) (xs : List Int) (N : Nat) : Nat :=
  mass s (fun x => decide (x ∈ xs)) N

theorem bill_cons {xs : List Int} {X : Int} (hn : X ∉ xs) (s : State) (N : Nat) :
    bill s (X::xs) N = hits s X N + bill s xs N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold bill hits at *
    simp only [mass]
    rw [ih]
    simp only [decide_eq_true_eq,List.mem_cons]
    by_cases he : (run s n).pos.1 = X
    · rw [he]; simp [hn]; omega
    · simp [he,Ne.symm he,Nat.add_assoc]

theorem bill_lower {xs : List Int} (hn : xs.Nodup)
    (hb : ∀ X ∈ xs, K ≤ hits s X N) : K*xs.length ≤ bill s xs N := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hn
    have := ih h₂ (fun Y hy => hb Y (List.mem_cons_of_mem X hy))
    have := hb X (by simp)
    rw [List.length_cons,Nat.mul_succ,bill_cons h₁]
    omega

/-- An integer entropy bound. Each of the cuts not paid for by a
short word contributes at least K+1 observations at its own column. -/
theorem alphabet_bill {xs : List Int} {alphabet : List Int}
    (hd : DistinctThrough s A N) (hn : xs.Nodup)
    (hb : ∀ X ∈ xs, A ≤ X ∧ X < (run s N).pos.1)
    (ha : ∀ X ∈ xs, InAlphabet s N alphabet X) (K : Nat) :
    (K+1)*(xs.length-(words alphabet K).length) ≤ bill s xs N := by
  obtain ⟨ys,zs,ny,nz,hl,hy,hz⟩ := split_list xs
    (fun X => (stack X s N).length ≤ K) hn
  have hs : ys.length ≤ (words alphabet K).length := by
    apply short_columns hd ny
    · intro X hx
      obtain ⟨h₁,h₂⟩ := hb _ (hy X hx).1
      exact ⟨h₁,by omega⟩
    · exact fun X hx => ha X (hy X hx).1
    · exact fun X hx => (hy X hx).2
  have he : (K+1)*zs.length ≤ bill s zs N := by
    apply bill_lower nz
    intro X hx
    obtain ⟨hx',hk⟩ := hz X hx
    have := (hb X hx').2
    have h := entries_vs_hits s X N
    rw [ite_eq_right (by omega)] at h
    omega
  have hsub : bill s zs N ≤ bill s xs N := by
    apply mass_compare
    intro j _ hj
    simp only [decide_eq_true_eq] at hj ⊢
    exact (hz _ hj).1
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega :
    xs.length-(words alphabet K).length ≤ zs.length)) (Nat.le_trans he hsub)

theorem InAlphabet.of_spread (s : State) (N : Nat) (X lo : Int) (H : Nat)
    (h : ∀ v ∈ stack X s N, lo ≤ v ∧ v < lo+H) :
    InAlphabet s N ((List.range H).map (fun j : Nat => (j : Int))) X := by
  refine ⟨lo,?_⟩
  intro v hv
  have := h v hv
  apply List.mem_map.mpr
  exact ⟨(v-lo).toNat,List.mem_range.mpr (by omega),by omega⟩

def Narrow (s : State) (A B : Int) (H N : Nat) : Prop :=
  ∀ X, A ≤ X → X < B → ∃ lo : Int, ∀ v ∈ stack X s N, lo ≤ v ∧ v < lo+H

def columns (A : Int) (D : Nat) : List Int :=
  (List.range D).map fun n : Nat => A+n

theorem columns_nodup (A : Int) (D : Nat) : (columns A D).Nodup :=
  List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
    (fun j : Nat => A+j) (fun _ _ h => by omega))

theorem mem_columns {A X : Int} {D : Nat} :
    X ∈ columns A D ↔ A ≤ X ∧ X < A+D := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    omega
  · rintro ⟨h₁,h₂⟩
    exact List.mem_map.mpr ⟨(X-A).toNat,List.mem_range.mpr (by omega),by omega⟩

/-- Local work bound in a band of D columns. For fixed H choose K of
order log D, e.g. any K satisfying 2(H+1)^K ≤ D. -/
theorem entropy_band {D : Nat} (hp : ¬ PeriodicTail s)
    (hb : FreshBand s A (A+D) N) (ha : Narrow s A (A+D) H N) (K : Nat) :
    (K+1)*(D-(H+1)^K) ≤ band s A (A+D) N := by
  let alphabet := (List.range H).map (fun j : Nat => (j : Int))
  have hx : ∀ X ∈ columns A D, A ≤ X ∧ X < (run s N).pos.1 := by
    intro X h
    have := hb.crossed
    obtain ⟨h₁,h₂⟩ := mem_columns.mp h
    omega
  have hy : ∀ X ∈ columns A D, InAlphabet s N alphabet X := by
    intro X h
    obtain ⟨h₁,h₂⟩ := mem_columns.mp h
    obtain ⟨lo,hl⟩ := ha X h₁ h₂
    exact InAlphabet.of_spread s N X lo H hl
  have hcost := alphabet_bill (hb.distinct hp) (columns_nodup A D) hx hy K
  have hsub : bill s (columns A D) N ≤ band s A (A+D) N := by
    apply mass_compare
    intro j _ hj
    simp only [decide_eq_true_eq,mem_columns] at hj ⊢
    exact hj
  have he := words_length_bound alphabet K
  simp only [alphabet,List.length_map,List.length_range] at he
  rw [show (columns A D).length = D by simp [columns]] at hcost
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left he D))
    (Nat.le_trans hcost hsub)

theorem entropy_scale {D : Nat} (hp : ¬ PeriodicTail s)
    (hb : FreshBand s A (A+D) N) (ha : Narrow s A (A+D) H N) (K : Nat)
    (hk : 2*(H+1)^K ≤ D) : (K+1)*D ≤ 2*band s A (A+D) N := by
  have he := entropy_band hp hb ha K
  have h₁ := Nat.mul_le_mul_left (K+1)
    (show D ≤ 2*(D-(H+1)^K) by omega)
  rw [Nat.mul_left_comm] at h₁
  omega

end LangtonsAnt.FinitePassage

