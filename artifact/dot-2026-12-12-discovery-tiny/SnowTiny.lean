import SnowRisePlus

/-!
# The three smallest exact ink budgets

For B=0,1,2 we will use two nontrivial supporting lines through
(t,m), with the steeper one also passing through (z,z). The
half-open query interval [0,z) can be entirely fresh.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Tiny
open Survey

def z (B : Nat) := 4+3*B
def a (B : Nat) := if B=2 then 2 else 3
def b (B : Nat) := a B+1
def t := Center.time
def m := Center.count

def Realized (B n V : Nat) : Prop :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState n=V

def Corner (B n V : Nat) : Prop :=
  (n=t B ∧ V=m B) ∨ (n=z B ∧ V=z B) ∨
    (B=2 ∧ (n=13 ∧ V=12 ∨ n=16 ∧ V=14))

def lonely : FiniteState := ⟨[(0,-1)],(0,0),.north⟩

variable {s : State} {n V B i : Nat}

theorem witness : reach finiteBlank.toState 4=4 ∧ reach lonely.toState 7=7 := by
  decide +kernel

theorem first (hb : B≤2) : Realized B (z B) (z B) := by
  have h : B=0 ∨ B=1 ∨ B=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨finiteBlank,by decide,rfl,witness.1⟩
  · exact ⟨lonely,by decide,rfl,witness.2⟩
  exact ⟨Square.hook,Square.ten.1,Square.ten.2.1,Square.ten.2.2.1⟩

theorem last (B : Nat) : Realized B (t B) (m B) := Center.sample B

theorem size (s : State) (n : Nat) : reach s n≤n := by
  simpa only [Nat.zero_add,show reach s 0=0 from rfl] using (gap s 0 n).2

theorem fresh_before (h : reach s n=n) (hi : i<n) : Survey.fresh s i=true := by
  cases he : Survey.fresh s i with
  | true => rfl
  | false =>
    have hg := (gap s (i+1) (n-(i+1))).2
    rw [Nat.add_sub_of_le hi] at hg
    have hs := size s i
    have hr : reach s (i+1)=reach s i := by
      unfold reach
      rw [advance,he]
      rfl
    omega

private theorem blank_stop (f : FiniteState) (h : f.black.length=0)
    (hn : reach f.toState n=n) : n≤4 := by
  apply Nat.le_of_not_lt
  intro he
  have hw (i : Nat) (hi : i<4) : readColor f.toState i=false := by
    rw [(fresh_iff.mp (fresh_before hn (by omega : i<n))).ink]
    simp [FiniteState.toState,List.eq_nil_of_length_eq_zero h]
  have hr := (Tail.empty f.toState).extend.extend.extend.extend
  change Tail f.toState 4 [readColor f.toState 0,readColor f.toState 1,
    readColor f.toState 2,readColor f.toState 3] at hr
  rw [hw 0 (by decide),hw 1 (by decide),hw 2 (by decide),hw 3 (by decide)] at hr
  have hx := (hr.forced (by decide)).1
  rw [fresh_before hn he] at hx
  contradiction

theorem diagonal_iff (hb : B≤2) : Realized B n n ↔ n≤z B := by
  constructor
  · rintro ⟨f,_,rfl,h⟩
    have := Square.marks f h
    unfold z
    by_cases he : f.black.length=0
    · have := blank_stop f he h
      omega
    omega
  · intro hn
    obtain ⟨f,hu,hf,hv⟩ := first hb
    have hg := (gap f.toState n (z B-n)).2
    rw [Nat.add_sub_of_le hn] at hg
    have := size f.toState n
    exact ⟨f,hu,hf,by omega⟩

theorem vertex (hb : B≤2) : b B*m B=a B*t B+z B := by
  have h : B=0 ∨ B=1 ∨ B=2 := by omega
  rcases h with rfl|rfl|rfl <;> rfl

theorem lower (hb : B≤2) (h : Realized B n V) :
    11*V+7*t B≤7*n+11*m B ∧
    (11*V+7*t B=7*n+11*m B ↔ n=t B ∧ V=m B) := by
  obtain ⟨f,_,rfl,rfl⟩ := h
  have hu := (Center.endpoints f n).2
  have he := Center.measured f n
  have hs := size f.toState n
  have ht : t f.black.length≤m f.black.length+3 := by
    unfold t m Center.time Center.count
    split <;> omega
  change 11*reach f.toState n+7*t f.black.length≤7*n+11*m f.black.length at hu
  change 5*n+8*m f.black.length=8*reach f.toState n+5*t f.black.length+_ at he
  omega

theorem upper (hb : B≤2) (h : Realized B n V) :
    b B*V≤a B*n+z B ∧ (b B*V=a B*n+z B ↔ Corner B n V) := by
  have hl := (lower hb h).1
  have hv : V≤n := by
    obtain ⟨f,_,_,rfl⟩ := h
    exact size _ _
  have hd : V=n → n≤z B := fun he => (diagonal_iff hb).mp (he ▸ h)
  have hB : B=0 ∨ B=1 ∨ B=2 := by omega
  rcases hB with rfl|rfl|rfl <;>
    simp [Corner,b,a,z,t,m,Center.time,Center.count] at hl hd ⊢ <;> omega

#print axioms witness
#print axioms first
#print axioms last
#print axioms fresh_before
#print axioms diagonal_iff
#print axioms vertex
#print axioms lower
#print axioms upper
end LangtonsAnt.Oblique.Clock.Snow.Tiny
