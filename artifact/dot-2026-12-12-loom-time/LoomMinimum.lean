import LoomHalo
import LoomBand
import LoomSharp

/-! # Disjointness of the nine forced cuts -/
namespace LangtonsAnt.Loom

theorem raw_delta (L : Int) (a : State) (xs : List State) (Z : Int) :
    (word L Z (a::xs)).length =
      (word L Z xs).length + (if raw a=Z then 1 else 0) := by
  rw [word]
  split <;> simp

theorem raw_sum_delta (A L : Int) (a : State) (xs : List State) (m : Nat) :
    sum A (fun Z => (word L Z (a::xs)).length) m =
      sum A (fun Z => (word L Z xs).length) m +
        (if A<raw a ∧ raw a≤A+m then 1 else 0) := by
  induction m with
  | zero =>
    rw [sum,sum,ite_eq_right (by omega)]
  | succ m ih =>
    rw [sum,sum,ih,raw_delta]
    split <;> split <;> split <;> omega

theorem disjoint (A L : Int) (xs : List State) (m : Nat) :
    sum A (fun Z => (word L Z xs).length) m ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_trans (sum_bound A (fun Z => (word L Z []).length) m 0 (fun _ => Nat.le_refl _)) (by simp)
  | cons a xs ih =>
    rw [raw_sum_delta,List.length_cons]
    split <;> omega

theorem nine (Z : Int) (f : Int → Nat)
    (h₀ : 20 ≤ f Z) (hp : ∀ v, Prices f Z v) :
    80 ≤ sum (Z-5) f 9 := by
  have he : sum (Z-5) f 9 = f (Z-4)+f (Z-3)+f (Z-2)+f (Z-1)+f Z+f (Z+1)+f (Z+2)+f (Z+3)+f (Z+4) := by
    have h1 : Z-5+↑(1:Nat) = (Z-4) := by omega
    have h2 : Z-5+↑(2:Nat) = (Z-3) := by omega
    have h3 : Z-5+↑(3:Nat) = (Z-2) := by omega
    have h4 : Z-5+↑(4:Nat) = (Z-1) := by omega
    have h5 : Z-5+↑(5:Nat) = Z := by omega
    have h6 : Z-5+↑(6:Nat) = (Z+1) := by omega
    have h7 : Z-5+↑(7:Nat) = (Z+2) := by omega
    have h8 : Z-5+↑(8:Nat) = (Z+3) := by omega
    have h9 : Z-5+↑(9:Nat) = (Z+4) := by omega
    simp only [sum,h1,h2,h3,h4,h5,h6,h7,h8,h9,Nat.zero_add]
  rw [he]
  have hn := hp false
  have hs := hp true
  simp [Prices,shift] at hn hs
  omega

theorem landings_length (s : State) (n : Nat) : (landings s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [landings,ih]

theorem eighty {s : State} {L : Int} {n : Nat} (hv : Vertical s)
    (hw : Strip L s (2*n)) (he : word L (raw s) (s::landings s n)=record) :
    80 ≤ n := by
  have h := both_prices hv hw he
  have he' := congrArg List.length he
  rw [raw_delta,ite_eq_left rfl] at he'
  have h₀ : 20 ≤ (word L (raw s) (landings s n)).length := by
    rw [show record.length=21 by rfl] at he'
    omega
  have hl := Nat.le_trans (nine (raw s) (fun Z => (word L Z (landings s n)).length) h₀ h) (disjoint _ _ _ _)
  rwa [landings_length] at hl


theorem Prices.mono {f g : Int → Nat} {Z : Int} {v : Bool}
    (h : Prices f Z v) (he : ∀ z, f z ≤ g z) : Prices g Z v :=
  ⟨Nat.le_trans h.1 (he _),Nat.le_trans h.2.1 (he _),
    Nat.le_trans h.2.2.1 (he _),Nat.le_trans h.2.2.2 (he _)⟩

theorem step_price {s : State} (Z : Int) (n : Nat) :
    crossings Z (step s) n ≤ crossings Z s (n+1) := by
  rw [crossings]
  omega

theorem record_minimum {s : State} {L Z : Int} {n : Nat}
    (hw : Strip L s n) (he : trace L Z s n = record) :
    161 ≤ n ∧ ∀ v, Prices (fun z => crossings z s n) Z v := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    have ht : Strip L (step s) n := hw.tail 1 (by omega)
    by_cases ha : Across Z s
    · have hh : s.dir.horizontal = true := by
        cases h : s.dir.horizontal
        · exact (no_cross (s:=s) h Z ha).elim
        · rfl
      have hv := vert_step hh
      have hz := (cross_raw hh Z).mp ha
      subst Z
      rw [trace_cons hh L _ n (trace_vert hv L _ n)] at he
      have hh' := ht.trim (m:=2*(n/2)) (by omega)
      have hx := eighty hv hh' he
      refine ⟨by omega,?_⟩
      intro v
      apply (both_prices hv hh' he v).mono
      intro z
      rw [← trace_vert hv,trace_length]
      exact step_price _ _
    · rw [trace,ite_eq_right ha] at he
      obtain ⟨hl,hp⟩ := ih ht he
      exact ⟨by omega,fun v => (hp v).mono (fun z => step_price z n)⟩

/-- The 21-crossing extremum costs at least 161 ant steps, and
forces 8,10,6,6 crossings of the four nearest cuts on either side. -/
theorem minimum {s : State} {L Z : Int} {n : Nat}
    (hw : Strip L s n) (he : crossings Z s n = 21) :
    161 ≤ n ∧ ∀ v, Prices (fun z => crossings z s n) Z v :=
  record_minimum hw ((extremal hw Z).mp he)

theorem deadline (N : Nat) :
    (∃ (s : State) (L Z : Int) (n : Nat), FiniteSupport s.board ∧
      n ≤ N ∧ Strip L s n ∧ crossings Z s n = 21) ↔ 161 ≤ N := by
  constructor
  · rintro ⟨s,L,Z,n,_,hn,hw,he⟩
    exact Nat.le_trans (minimum hw he).1 hn
  · exact fun h => ⟨seed,-1,0,161,seed_finite,h,attaining⟩

end LangtonsAnt.Loom
