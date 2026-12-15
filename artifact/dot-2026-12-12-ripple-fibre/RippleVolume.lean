import RippleFibre

/-!
# Measuring innovation with the opposite invoice

The number of distinct interior queries equals the sum of the
correct and incorrect invoices. On finite initial boards the correct
invoice eventually stays fixed, so all subsequent range growth can
be measured by the incorrect invoice alone.
-/
namespace LangtonsAnt.Ripple.Fibre

def volume (a : State) (n : Nat) := (roll (readColor a) n).length

def Grows (f : Nat → Nat) (P K : Nat) := ∃ N, ∀ n, N≤n → f (n+P)=f n+K

def rival (a : State) (n : Nat) := bill (guess (signal a) (!key a)) n

variable {a b : State} {U V i n P K : Nat}

theorem fresh_iff : Fresh a i ↔ wordPos (readColor a) i∉roll (readColor a) i := by
  simp only [Fresh,mem_roll,not_exists,not_and,same_site,ne_eq]

theorem counted (a : State) (i : Nat) :
    volume a (i+1)=volume a i+1 ↔ Fresh a i := by
  rw [fresh_iff,volume,volume,roll]
  split <;> simp_all

theorem retained (a : State) (i : Nat) :
    volume a (i+1)=volume a i ↔ ¬Fresh a i := by
  rw [fresh_iff,volume,volume,roll]
  split <;> simp_all

theorem matched (h : Fresh a U ↔ Fresh b V) :
    volume a (U+1)+volume b V=volume a U+volume b (V+1) := by
  by_cases hh : Fresh a U
  · rw [(counted a _).mpr hh,(counted b _).mpr (h.mp hh)];omega
  · rw [(retained a _).mpr hh,(retained b _).mpr (mt h.mpr hh)]

theorem aligned (h : readColor (run a U)=readColor (run b V)) :
    ∃ N, ∀ i, N≤i → ∀ d, volume a (U+i+d)+volume b (V+i)=
      volume a (U+i)+volume b (V+i+d) := by
  obtain ⟨N,hN⟩ := common_fresh h
  refine ⟨N,?_⟩
  intro i hi d
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := matched (hN (i+d) (by omega))
    rw [←Nat.add_assoc U,←Nat.add_assoc V] at ht
    rw [show U+i+d.succ=U+i+d+1 by omega,show V+i+d.succ=V+i+d+1 by omega]
    omega

theorem transport (h : readColor (run a U)=readColor (run b V))
    (hg : Grows (volume b) P K) : Grows (volume a) P K := by
  obtain ⟨N,hN⟩ := aligned h
  obtain ⟨M,hM⟩ := hg
  refine ⟨U+N+M,?_⟩
  intro n hn
  obtain ⟨i,rfl⟩ : ∃ i,n=U+i := ⟨n-U,by omega⟩
  have ht := hN i (by omega) P
  rw [hM (V+i) (by omega)] at ht
  omega

theorem translated (h : ∀ n, U≤n → readColor a (n+P)=readColor a n) :
    ∃ K, Grows (volume a) P K := by
  have he : readColor (run a (U+P))=readColor (run a U) := by
    funext i
    have hh := h (U+i) (by omega)
    rw [show U+i+P=U+P+i by omega] at hh
    simpa only [readColor,run_add] using hh
  obtain ⟨N,hN⟩ := aligned he
  let j := U+N
  have hm : volume a j ≤ volume a (j+P) :=
    (roll_clean _ _).length_le_of_subset (roll_mono _ (by omega))
  refine ⟨volume a (j+P)-volume a j,j,?_⟩
  intro i hi
  obtain ⟨d,rfl⟩ : ∃ d, i=j+d := ⟨i-j,by omega⟩
  have ht := hN N (Nat.le_refl _) d
  change volume a (U+P+N+d)+volume a j=volume a (U+P+N)+volume a (j+d) at ht
  rw [show U+P+N=j+P by unfold j;omega,show j+P+d=j+d+P by omega] at ht
  omega

theorem paid_as_reads (a : State) :
    guess (signal a) (key a)=readColor (step a) := by
  rw [right_guess];exact funext (normalize_readColor _ _ _)

theorem total (a : State) (n : Nat) :
    bill (guess (signal a) (key a)) n + rival a n = volume (step a) n := by
  have hh := split_bill (opposite_guess (signal a) (key a)) n
  rw [paid_as_reads] at hh ⊢
  exact hh

theorem fixed (h : FiniteSupport a.board) :
    ∃ N c, ∀ n, N≤n → c+rival a n=volume (step a) n := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨N,hN⟩ := stabilizes (bill_le (a:=a) (m:=L.length) ⟨_,Nat.le_refl _,hL⟩)
  refine ⟨N,bill (guess (signal a) (key a)) N,?_⟩
  intro n hn
  rw [←total,show bill (guess (signal a) (key a)) n=bill (guess (signal a) (key a)) N
    from congrArg List.length (hN n hn)]

theorem measured (hf : FiniteSupport a.board) :
    Grows (rival a) P K ↔ Grows (volume (step a)) P K := by
  obtain ⟨N,c,hN⟩ := fixed hf
  constructor <;> rintro ⟨M,hM⟩ <;> refine ⟨N+M,?_⟩ <;> intro n hn <;>
    have h₁ := hN n (by omega) <;> have h₂ := hN (n+P) (by omega) <;>
    have h₃ := hM n (by omega) <;> omega

end LangtonsAnt.Ripple.Fibre
