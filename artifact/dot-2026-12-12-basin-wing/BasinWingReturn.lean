import BasinWingPrices

/-!
# The price of a completed excursion

Suppose the first marked position is west of the start and a later
one is east. Its column, excluded from the two interior ledgers,
already contains an adjacent pair of genuine queries. The central
column also has a pair, since it is crossed in between.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

variable {s : State} {N i j : Nat} {L : List Point} {X : Int}

theorem endpoint_pair (hi : i<j) (hj : j≤N)
    (ha : (run s i).pos.1≠s.pos.1)
    (hb : (run s i).pos.1≠(run s j).pos.1) :
    Group s N (run s i).pos.1 2 := by
  let x := (run s i).pos.1
  let y := (run s i).pos.2
  have hn : ∃ z, z≠y ∧ Hit s N x z := by
    by_cases hd : (run s i).dir.horizontal=true
    · have hv : (run s (i+1)).pos=(x,y-1) ∨ (run s (i+1)).pos=(x,y+1) := by
        cases h : (run s i).dir <;> cases hc : (run s i).board (run s i).pos <;>
          simp [run_succ,step,h,hc,x,y,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
      have ht : i+1<N := by
        by_cases he : j=i+1
        · rw [he] at hb
          rcases hv with h|h <;> rw [h] at hb <;> exact False.elim (hb rfl)
        · omega
      rcases hv with h|h
      · exact ⟨y-1,by omega,_,ht,h⟩
      · exact ⟨y+1,by omega,_,ht,h⟩
    · have h0 : i≠0 := by intro h;rw [h,run_zero] at ha;exact ha rfl
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hv : (run s k).pos=(x,y-1) ∨ (run s k).pos=(x,y+1) := by
        unfold x y
        rw [hk,run_succ,step] at hd ⊢
        cases h : turn ((run s k).board (run s k).pos) (run s k).dir <;>
          simp only [h,Direction.horizontal,move,Prod.ext_iff,true_and] at hd ⊢ <;>
          first | contradiction | omega
      rcases hv with h|h
      · exact ⟨y-1,by omega,k,by omega,h⟩
      · exact ⟨y+1,by omega,k,by omega,h⟩
  obtain ⟨z,hz,h⟩ := hn
  refine ⟨[z,y],by simp [hz],rfl,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact h
  · rw [List.mem_singleton.mp hu]
    exact ⟨i,by omega,rfl⟩

theorem center_pair (hi : i<j) (hj : j≤N)
    (ha : (run s i).pos.1<X) (hb : X<(run s j).pos.1)
    (hL : Covers s N L) : 2≤bill L X := by
  have he : X<(run (run s i) (j-i)).pos.1 := by
    rw [←run_add,show i+(j-i)=j by omega]
    exact hb
  have hc : Covers (run s i) (j-i) L := by
    intro k hk
    rw [←run_add]
    exact hL _ (by omega)
  exact (pair ha he).charge hc (Nat.le_refl _)

theorem separate (L : List Point) (X : Int) :
    (left L X).length+(right L X).length≤L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons p L ih =>
    unfold left right at *
    simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem partition_four (L : List Point) {X Y Z : Int} (h : X<Y) :
    (inner L X Y).length+(inner L Y Z).length+bill L X+bill L Y≤L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons p L ih =>
    unfold inner bill at *
    simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
    split <;> split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

end LangtonsAnt.Basin.Wing
