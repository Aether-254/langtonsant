import BasinSeven

/-!
# Adjacent-column accounting

A column of cost six may borrow one unit from its unique successor.
The local rule forces that successor to have eight. Only the previous
column may borrow from it. In a cycle the two endpoint loans agree;
for a finite interval any final loan is backed by an actual charge
in the extra column immediately beyond it.
-/
namespace LangtonsAnt.Basin

def amount (L : List Point) (X : Int) (n : Nat) :=
  (L.filter fun p => decide (X≤p.1 ∧ p.1<X+n)).length

def loan (L : List Point) (c : Int) : Nat := if bill L c=6 then 1 else 0

theorem next_amount (L : List Point) (X : Int) (n : Nat) :
    amount L X (n+1)=amount L X n+bill L (X+n) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold amount bill at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem money_le (L : List Point) (X : Int) (n : Nat) : amount L X n≤L.length :=
  List.length_filter_le _ _

theorem paid (L : List Point) (X : Int) (n : Nat) (q : Int → Nat)
    (h : ∀ c, X≤c → c<X+n → 7+q c≤bill L c+q (c+1)) :
    7*n+q X≤amount L X n+q (X+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun c hc hc' => h c hc (by omega))
    have h₂ := h (X+n) (by omega) (by omega)
    rw [next_amount,Int.natCast_succ,←Int.add_assoc]
    omega

theorem settle (L : List Point) (c : Int) (p : Nat)
    (h : 6≤bill L c) (hp : p≤1) (hh : p=1 → 8≤bill L c) :
    7+p≤bill L c+loan L c := by
  unfold loan
  split <;> omega

theorem advance (L : List Point) (X : Int) (n : Nat)
    (h : ∀ c, X≤c → c<X+n → 6≤bill L c ∧ (7≤bill L c ∨ 8≤bill L (c+1))) :
    7*n≤L.length := by
  let q := fun c => if c=X then 0 else loan L (c-1)
  have hw (c) (hc : X≤c) (hc' : c<X+n) : 7+q c≤bill L c+q (c+1) := by
    have hq : q (c+1)=loan L c := by simp [q,show c+1≠X by omega]
    rw [hq]
    apply settle _ _ _ (h c hc hc').1
    · simp only [q,loan]; split <;> (try split) <;> omega
    intro hprev
    have hi : c≠X := by intro hh;simp [q,hh] at hprev
    have hl := (h (c-1) (by omega) (by omega)).2
    simp only [q,ite_eq_right hi,loan] at hprev
    rw [Int.sub_add_cancel] at hl
    split at hprev <;> omega
  have ht := paid L X n q hw
  have hf : q (X+n)≤bill L (X+n) := by
    by_cases hn : n=0
    · simp [q,hn]
    have hl := (h (X+n-1) (by omega) (by omega)).2
    rw [Int.sub_add_cancel] at hl
    simp only [q,ite_eq_right (by omega : X+n≠X),loan]
    split <;> omega
  have hb := money_le L X (n+1)
  rw [next_amount] at hb
  omega

theorem circular (L : List Point) (d : Nat)
    (h : ∀ c : Int, 0≤c → c<d → 6≤bill L c ∧
      (7≤bill L c ∨ 8≤bill L (if c+1=d then 0 else c+1))) :
    7*d≤L.length := by
  by_cases hd : d=0
  · simp [hd]
  let q := fun c => loan L (if c=0 then (d:Int)-1 else c-1)
  have hw (c) (hc : 0≤c) (hc' : c<0+(d:Int)) : 7+q c≤bill L c+q (c+1) := by
    have hq : q (c+1)=loan L c := by simp [q,show c+1≠0 by omega]
    rw [hq]
    apply settle _ _ _ (h c hc (by omega)).1
    · simp only [q,loan];split <;> (try split) <;> omega
    intro hprev
    let k := if c=0 then (d:Int)-1 else c-1
    have hr : (if k+1=(d:Int) then 0 else k+1)=c := by
      unfold k;split <;> split <;> omega
    have hl := (h k (by unfold k;split <;> omega) (by unfold k;split <;> omega)).2
    rw [hr] at hl
    change loan L k=1 at hprev
    unfold loan at hprev
    split at hprev <;> omega
  have ht := paid L 0 d q hw
  have eq : q (0+d)=q 0 := by simp [q,hd]
  rw [eq] at ht
  have hb := money_le L 0 d
  omega

end LangtonsAnt.Basin
