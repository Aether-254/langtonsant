import QuietRankTotal

/-!
# Exact envelope recursion

In decreasing order of radii the charges must cover each
radius, with successive heights descending by at least two.
The envelope is unchanged by ties. Removing a farthest
point shifts all positive ranks down by one.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea

variable {s : State} {xs : List Point} {p : Point} {n j k D : Nat} {f : Point → Nat}

theorem peak_le (h : ∀ p∈xs, f p≤k) : peak f xs≤k := by
  have := ceiling (f:=f) (xs:=xs) (k:=4*k) (fun p hp => Nat.mul_le_mul_left _ (h p hp))
  omega

theorem exact_height (hd : xs.Nodup) (hj : 0<j) :
    height s n xs j≤k ↔
      ∀ D, j≤size s n xs D → D+2*(size s n xs D-j)≤k := by
  constructor
  · exact fun ht _ hr => Nat.le_trans (threshold hd hj hr) ht
  intro hh
  apply peak_le
  intro p hp
  unfold request
  dsimp only
  split
  · exact hh _ (by assumption)
  exact Nat.zero_le _

theorem slope (hd : xs.Nodup) (hj : 0<j) (hm : j<xs.length) (s : State) (n : Nat) :
    height s n xs (j+1)+2≤height s n xs j := by
  have hb := base hd hj (by omega) s n
  suffices height s n xs (j+1)≤height s n xs j-2 by omega
  apply (exact_height hd (by omega)).mpr
  intro D hr
  have := threshold hd hj (s:=s) (n:=n) (D:=D) (by omega)
  omega

def Farthest (s : State) (n : Nat) (xs : List Point) (p : Point) :=
  p∈xs ∧ ∀ q∈xs, radius s n q≤radius s n p

theorem farthest (s : State) (n : Nat) (h : xs≠[]) :
    ∃ p, Farthest s n xs p := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    by_cases hn : xs=[]
    · exact ⟨p,by simp [Farthest,hn]⟩
    obtain ⟨q,hq,hm⟩ := ih hn
    rcases Nat.le_total (radius s n p) (radius s n q) with hl|hl
    · refine ⟨q,List.mem_cons_of_mem _ hq,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|hx
      · exact hl
      exact hm _ hx
    refine ⟨p,List.mem_cons_self ..,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hx
    · exact Nat.le_refl _
    exact Nat.le_trans (hm _ hx) hl

theorem shift_size (hp : Farthest s n xs p) (hr : 0<size s n xs D) :
    size s n xs D=size s n (xs.erase p) D+1 := by
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hr)
  obtain ⟨hx,he⟩ := member.mp hq
  have hd := Nat.le_trans he (hp.2 _ hx)
  have h := ((List.perm_cons_erase hp.1).filter (fun a => decide (D≤radius s n a))).length_eq
  simpa [size,cohort,hd] using h

theorem shift (hd : xs.Nodup) (hp : Farthest s n xs p) (hj : 0<j) :
    height s n xs (j+1)=height s n (xs.erase p) j := by
  have hu := hd.erase p
  apply Nat.le_antisymm
  · apply (exact_height hd (by omega)).mpr
    intro D hr
    have := shift_size hp (D:=D) (by omega)
    have := threshold hu hj (s:=s) (n:=n) (D:=D) (by omega)
    omega
  apply (exact_height hu hj).mpr
  intro D hr
  have hh : size s n (xs.erase p) D≤size s n xs D := by
    have he : (cohort s n (xs.erase p) D).Nodup := hu.filter _
    apply he.length_le_of_subset
    intro q hq
    exact member.mpr ⟨List.erase_subset (member.mp hq).1,(member.mp hq).2⟩
  have := shift_size hp (D:=D) (by omega)
  have := threshold hd (j:=j+1) (by omega) (s:=s) (n:=n) (D:=D) (by omega)
  omega

theorem first (hd : xs.Nodup) (hp : p∈xs) (s : State) (n : Nat) :
    radius s n p≤height s n xs 1 := by
  have ht := threshold hd (j:=1) (by decide) (s:=s) (n:=n) (D:=radius s n p)
    (List.length_pos_iff.mpr (List.ne_nil_of_mem (member.mpr ⟨hp,Nat.le_refl _⟩)))
  omega

theorem step (hd : xs.Nodup) (hp : Farthest s n xs p) :
    price s n xs=height s n xs 1+price s n (xs.erase p) := by
  have eq (a : Nat) :
      bill s n xs (a+1)=height s n xs 1+bill s n (xs.erase p) a := by
    induction a with
    | zero => simp [bill]
    | succ a ih =>
      rw [bill,ih,shift hd hp (Nat.succ_pos a),bill,Nat.add_assoc]
  have hh := (List.perm_cons_erase hp.1).length_eq
  rw [List.length_cons] at hh
  rw [price,hh,eq,price]

end LangtonsAnt.BlackCountBound.Sluice.RankArea
