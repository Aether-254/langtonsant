import BasinSpitSum

/-!
# Two peak phases per contact are never enough on average

A true singleton pays three. Among nonempty run lengths, only a
pair can attain the ratio five peak phases to two contacts.
-/
namespace LangtonsAnt.Basin.Spit
open Grid Gulf Delta Estuary Strand Shoal

def stray (m : Nat) := (2-m) + 2*(m-2)
def imbalance (k : Nat) (l : List Int) := ((widths k l).map stray).sum

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem deviation (u : 1≤m) :
    5*m + stray m ≤ 2*(Dike.peaks m + if m=1 then 1 else 0) := by
  unfold stray Dike.peaks
  split <;> omega

theorem rigid {v : List Nat} (h : (v.map stray).sum=0) :
    ∀ m, m∈v → m=2 := by
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons,List.sum_cons] at h
    intro m e
    rcases List.mem_cons.mp e with rfl|e
    · unfold stray at h;omega
    exact ih (by omega) m e

theorem distances (h : Residues k l) (v : List Int) (u : v⊆starts k l) :
    5*(v.map (extent k l)).sum + ((v.map (extent k l)).map stray).sum ≤
      2*(((v.map (extent k l)).map Dike.peaks).sum+
        (v.filter fun c => decide ((c+1)%(k:Int)∉l)).length) := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons c v ih =>
    have a := maximal h (u (List.mem_cons_self (a:=c)))
    have y := deviation a.pos
    have t := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    split
    · rename_i g
      rw [ite_eq_left ((isolated a).mpr g)] at y
      rw [List.length_cons]
      omega
    rename_i g
    rw [ite_eq_right (fun e => g ((isolated a).mp e))] at y
    omega

theorem estimate (h : Residues k l) (nd : l.Nodup) (g : ¬Full k l) :
    5*l.length+imbalance k l≤2*(((widths k l).map Dike.peaks).sum+(alone k l).length) := by
  rw [←total h nd g]
  exact distances h _ (fun _ x => x)

end LangtonsAnt.Basin.Spit
