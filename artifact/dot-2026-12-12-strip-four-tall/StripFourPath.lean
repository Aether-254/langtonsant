import StripFourScan

/-!
# Soundness of local excess checks

The last index of a path counts departures from the chosen row. It
charges two for a full move pair, one for the final horizontal move,
and nothing for arrivals or time strictly away from the row.
-/

namespace LangtonsAnt.StripFour.Tariff
open Return

inductive Path : Row → Place → List Bool → List Bool → Nat → Prop where
  | stop (r q) : Path r q [] [] 0
  | half {r : Row} {d x} : r.legal d x = true → Path r (.here d x) [] [] 1
  | enterUp {r x l u m} : Path r (.here true x) l u m → Path r .below (x::l) u m
  | enterDown {r x l u m} : Path r (.here false x) l u m → Path r .above l ((!x)::u) m
  | exitUp {r : Row} {d x l u m} :
      r.legal d x = true → r.out d x = true →
      Path (r.next d x) .above l u m → Path r (.here d x) l ((!r.edge d x)::u) (m+2)
  | exitDown {r : Row} {d x l u m} :
      r.legal d x = true → r.out d x = false →
      Path (r.next d x) .below l u m → Path r (.here d x) ((r.edge d x)::l) u (m+2)

variable {r : Row} {q : Place} {l u : List Bool} {a b : Rate} {n m c : Nat}
  {hub : Bool} {t v : Trie}

theorem cover_sound (hc : covers n t v a=true) (ht : t.accept l=true)
    (hv : v.accept (l.map Bool.not)=true) : (a.walk l).live=true := by
  induction n generalizing t v a l with
  | zero => simp [covers,Trie.live_of_accept ht,Trie.live_of_accept hv] at hc
  | succ n ih =>
    simp only [covers,Trie.live_of_accept ht,Trie.live_of_accept hv,Bool.not_true,
      Bool.false_or,Bool.and_eq_true] at hc
    cases l with
    | nil => exact hc.1.1
    | cons x l =>
      rw [Trie.accept,Bool.and_eq_true] at ht
      rw [List.map_cons,Trie.accept,Bool.and_eq_true] at hv
      rw [Rate.walk]
      cases x
      · exact ih hc.1.2 ht.2 hv.2
      · exact ih hc.2 ht.2 hv.2

theorem Rate.start (h : (a.walk l).live=true) : a.live=true := by
  cases a with
  | node => rfl
  | dead =>
    have hd : Rate.dead.walk l=Rate.dead := by
      clear h
      induction l with
      | nil => rfl
      | cons x xs ih => exact ih
    rw [hd] at h
    exact h

theorem read_test {i : Nat} (h : test hub a b c=true) (hi : i≤12) :
    if hub then 117+c ≤ a.fee i + b.fee (12-i)
    else a.fee i+c ≤ b.fee (i-1)+34 := by
  have he := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  cases hub <;> simpa using he

private theorem weaken (h : test hub a b (c+1)=true) : test hub a b c=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have he := read_test h (i:=i) (by have := List.mem_range.mp hi; omega)
  cases hub <;> simp at he ⊢ <;> omega

theorem Path.sound (hp : Path r q l u m) (hs : scan hub n a b r q c = true)
    (ha : (a.walk (l.map (swap hub))).live=true) (hb : (b.walk u).live=true) :
    test hub (a.walk (l.map (swap hub))) (b.walk u) (c+m)=true := by
  induction hp generalizing a b c n with
  | stop r q =>
    have hl := Rate.start ha
    have hu := Rate.start hb
    change test hub a b c=true
    cases n with
    | zero => simp [scan,hl,hu] at hs
    | succ n =>
      cases q with
      | below | above =>
        simp only [scan,hl,hu,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hs
        exact hs.1
      | here d x =>
        simp only [scan,hl,hu,Bool.not_true,Bool.false_or] at hs
        split at hs
        · rw [Bool.and_eq_true] at hs
          exact weaken hs.1
        · exact hs
  | half hlegal =>
    have hl := Rate.start ha
    have hu := Rate.start hb
    cases n with
    | zero => simp [scan,hl,hu] at hs
    | succ n =>
      simp only [scan,hl,hu,hlegal,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        ↓reduceIte] at hs
      exact hs.1
  | @enterUp r x l u m hp ih =>
    have hl := Rate.start ha
    have hu := Rate.start hb
    cases n with
    | zero => simp [scan,hl,hu] at hs
    | succ n =>
      simp only [scan,hl,hu,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hs
      simp only [List.map_cons,Rate.walk] at ha ⊢
      cases x
      · exact ih hs.2.1 ha hb
      · exact ih hs.2.2 ha hb
  | @enterDown r x l u m hp ih =>
    have hl := Rate.start ha
    have hu := Rate.start hb
    cases n with
    | zero => simp [scan,hl,hu] at hs
    | succ n =>
      simp only [scan,hl,hu,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hs
      simp only [Rate.walk] at hb ⊢
      cases x
      · exact ih hs.2.1 ha hb
      · exact ih hs.2.2 ha hb
  | @exitUp r d x l u m hlegal hout hp ih =>
    have hl := Rate.start ha
    have hu := Rate.start hb
    cases n with
    | zero => simp [scan,hl,hu] at hs
    | succ n =>
      simp only [scan,hl,hu,hlegal,hout,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        ↓reduceIte] at hs
      rw [show c+(m+2)=c+2+m by omega,Rate.walk]
      exact ih hs.2 ha hb
  | @exitDown r d x l u m hlegal hout hp ih =>
    have hl := Rate.start ha
    have hu := Rate.start hb
    cases n with
    | zero => simp [scan,hl,hu] at hs
    | succ n =>
      simp only [scan,hl,hu,hlegal,hout,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        Bool.false_eq_true,↓reduceIte] at hs
      rw [show c+(m+2)=c+2+m by omega,List.map_cons,Rate.walk]
      exact ih hs.2 ha hb

variable {d x : Bool}

theorem Path.low (hp : Path r .below l u m)
    (ha : (rate.walk l).live=true) (hb : (rate.walk u).live=true) :
    test false (rate.walk l) (rate.walk u) m=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  have hl : l.map (swap false)=l := by change l.map id=l; simp
  have he := hp.sound h.1.1 (by rw [hl]; exact ha) hb
  rw [hl,Nat.zero_add] at he
  exact he

theorem Path.center (hp : Path r (.here d x) l u m)
    (ha : (rate.walk (l.map Bool.not)).live=true) (hb : (rate.walk u).live=true) :
    test true (rate.walk (l.map Bool.not)) (rate.walk u) m=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  have hs : scan true 48 rate rate r (.here d x) 0 = true := by
    cases d <;> cases x
    · exact h.1.2.2.1
    · exact h.1.2.2.2
    · exact h.1.2.1.1
    · exact h.1.2.1.2
  rw [←Nat.zero_add m]
  exact hp.sound hs ha hb

theorem Path.goLow (hp : Path r .below l u m)
    (ha : (rate.walk ((x::l).map Bool.not)).live=true) (hb : (rate.walk u).live=true) :
    test true (rate.walk ((x::l).map Bool.not)) (rate.walk u) (m+1)=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  have hs : scan true 48 (rate.next (!x)) rate r .below 1 = true := by
    cases x
    · exact h.2.1.2
    · exact h.2.1.1
  rw [Nat.add_comm m 1]
  exact hp.sound hs ha hb

theorem Path.goHigh (hp : Path r .above l u m)
    (ha : (rate.walk (l.map Bool.not)).live=true) (hb : (rate.walk (x::u)).live=true) :
    test true (rate.walk (l.map Bool.not)) (rate.walk (x::u)) (m+1)=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  have hs : scan true 48 rate (rate.next x) r .above 1 = true := by
    cases x
    · exact h.2.2.1
    · exact h.2.2.2
  rw [Nat.add_comm m 1]
  exact hp.sound hs ha hb
end LangtonsAnt.StripFour.Tariff
