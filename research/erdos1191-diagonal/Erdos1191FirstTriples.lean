import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic

/-! # Certificates for multiple long distances with one signed carry

The Lucas certificates form a finite table. Every prime factor used
by a row appears in an earlier row. Binary modular powering is proved
correct before any concrete calculation is used.
-/

namespace Erdos1191FirstTriples

private def fast (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel+1, e =>
    if e=0 then 1 % n else
    let x := fast n a fuel (e/2)
    if e%2=0 then (x*x)%n else (x*x*a)%n

private lemma fast_lt (n a fuel e : ℕ) (pos : 0<n) : fast n a fuel e<n := by
  cases fuel with
  | zero => exact Nat.mod_lt _ pos
  | succ k =>
    simp only [fast]
    split
    · exact Nat.mod_lt _ pos
    · split <;> exact Nat.mod_lt _ pos

private lemma fast_correct (n a fuel e : ℕ) (bound : e<2^fuel) :
    (fast n a fuel e : ZMod n)=(a:ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have he : e=0 := by simpa using bound
    subst e
    simp [fast,ZMod.natCast_mod]
  | succ k ih =>
    rw [pow_succ] at bound
    have small : e/2<2^k := by omega
    by_cases zero : e=0
    · subst e
      simp [fast,ZMod.natCast_mod]
    · simp only [fast,if_neg zero]
      split
      next h =>
        rw [ZMod.natCast_mod,Nat.cast_mul,ih _ small,← pow_add]
        congr 1
        omega
      next h =>
        rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ small,← pow_add,← pow_succ]
        congr 1
        omega

private abbrev Row := ℕ × ℕ × List ℕ

private def rowChecks (known : List ℕ) (r : Row) : Prop :=
  1<r.1 ∧ r.1<2^64 ∧ r.2.2.prod=r.1-1 ∧ (∀ q ∈ r.2.2, q∈known) ∧
  fast r.1 r.2.1 64 (r.1-1)=1 ∧ ∀ q ∈ r.2.2, fast r.1 r.2.1 64 ((r.1-1)/q)≠1

private instance (known : List ℕ) (r : Row) : Decidable (rowChecks known r) := by
  unfold rowChecks
  infer_instance

private def tableChecks (known : List ℕ) : List Row → Bool
  | [] => true
  | r::rs => decide (rowChecks known r) && tableChecks (r.1::known) rs

private lemma mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (pr : ∀ x ∈ L, x.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime (pr x (by simp))).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => pr v (List.mem_cons_of_mem _ hv)) h))

private lemma row_prime {K : List ℕ} {r : Row} (pr : ∀ q ∈ K, q.Prime)
    (good : rowChecks K r) : r.1.Prime := by
  obtain ⟨hp,lim,fac,inside,fermat,rest⟩ := good
  have bound : r.1-1<2^64 := by omega
  apply lucas_primality r.1 (r.2.1 : ZMod r.1)
  · rw [← fast_correct _ _ 64 _ bound,fermat,Nat.cast_one]
  · intro q hq hd he
    have mem := mem_factors hq r.2.2 (fun v hv => pr _ (inside v hv)) (fac.symm ▸ hd)
    have small := (Nat.div_le_self (r.1-1) q).trans_lt bound
    rw [← fast_correct _ _ 64 _ small] at he
    have he' : (fast r.1 r.2.1 64 ((r.1-1)/q) : ZMod r.1)=(1:ℕ) := by simpa using he
    exact rest q mem (((ZMod.natCast_eq_natCast_iff _ _ _).mp he').eq_of_lt_of_lt
      (fast_lt _ _ _ _ (by omega)) hp)

private lemma table_primes (K : List ℕ) (rs : List Row) (pr : ∀ q ∈ K, q.Prime)
    (good : tableChecks K rs=true) : ∀ r ∈ rs, r.1.Prime := by
  induction rs generalizing K with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨first,others⟩ := Bool.and_eq_true_iff.mp good
    have hp := row_prime pr (of_decide_eq_true first)
    intro r hr
    rcases List.mem_cons.mp hr with hr|hr
    · simpa [hr] using hp
    · apply ih (head.1::K) _ others r hr
      intro q hq
      rcases List.mem_cons.mp hq with h|h
      · simpa [h] using hp
      · exact pr _ h

private def rows : List Row := [
  (2,1,[]),
  (3,2,[2]),
  (5,2,[2, 2]),
  (7,3,[2, 3]),
  (11,2,[2, 5]),
  (13,2,[2, 2, 3]),
  (17,3,[2, 2, 2, 2]),
  (19,2,[2, 3, 3]),
  (23,5,[2, 11]),
  (29,2,[2, 2, 7]),
  (31,3,[2, 3, 5]),
  (37,2,[2, 2, 3, 3]),
  (41,6,[2, 2, 2, 5]),
  (43,3,[2, 3, 7]),
  (47,5,[2, 23]),
  (53,2,[2, 2, 13]),
  (59,2,[2, 29]),
  (61,2,[2, 2, 3, 5]),
  (67,2,[2, 3, 11]),
  (71,7,[2, 5, 7]),
  (73,5,[2, 2, 2, 3, 3]),
  (79,3,[2, 3, 13]),
  (83,2,[2, 41]),
  (89,3,[2, 2, 2, 11]),
  (97,5,[2, 2, 2, 2, 2, 3]),
  (101,2,[2, 2, 5, 5]),
  (103,5,[2, 3, 17]),
  (107,2,[2, 53]),
  (109,6,[2, 2, 3, 3, 3]),
  (113,3,[2, 2, 2, 2, 7]),
  (127,3,[2, 3, 3, 7]),
  (137,3,[2, 2, 2, 17]),
  (163,2,[2, 3, 3, 3, 3]),
  (179,2,[2, 89]),
  (181,2,[2, 2, 3, 3, 5]),
  (211,2,[2, 3, 5, 7]),
  (227,2,[2, 113]),
  (229,6,[2, 2, 3, 19]),
  (239,7,[2, 7, 17]),
  (241,7,[2, 2, 2, 2, 3, 5]),
  (277,5,[2, 2, 3, 23]),
  (281,3,[2, 2, 2, 5, 7]),
  (349,2,[2, 2, 3, 29]),
  (353,3,[2, 2, 2, 2, 2, 11]),
  (359,7,[2, 179]),
  (433,5,[2, 2, 2, 2, 3, 3, 3]),
  (461,2,[2, 2, 5, 23]),
  (479,13,[2, 239]),
  (487,3,[2, 3, 3, 3, 3, 3]),
  (593,3,[2, 2, 2, 2, 37]),
  (607,3,[2, 3, 101]),
  (619,2,[2, 3, 103]),
  (643,11,[2, 3, 107]),
  (683,5,[2, 11, 31]),
  (1129,11,[2, 2, 2, 3, 47]),
  (1187,2,[2, 593]),
  (1237,2,[2, 2, 3, 103]),
  (1367,5,[2, 683]),
  (1531,2,[2, 3, 3, 5, 17]),
  (1811,6,[2, 5, 181]),
  (1831,3,[2, 3, 5, 61]),
  (2281,7,[2, 2, 2, 3, 5, 19]),
  (2477,2,[2, 2, 619]),
  (2543,5,[2, 31, 41]),
  (2713,5,[2, 2, 2, 3, 113]),
  (3191,11,[2, 5, 11, 29]),
  (3761,3,[2, 2, 2, 2, 5, 47]),
  (4517,2,[2, 2, 1129]),
  (5087,5,[2, 2543]),
  (6701,2,[2, 2, 5, 5, 67]),
  (8803,2,[2, 3, 3, 3, 163]),
  (8969,3,[2, 2, 2, 19, 59]),
  (9973,11,[2, 2, 3, 3, 277]),
  (22567,3,[2, 3, 3761]),
  (23609,6,[2, 2, 2, 13, 227]),
  (27103,3,[2, 3, 4517]),
  (37339,3,[2, 3, 7, 7, 127]),
  (40697,3,[2, 2, 2, 5087]),
  (41011,2,[2, 3, 5, 1367]),
  (45569,3,[2, 2, 2, 2, 2, 2, 2, 2, 2, 89]),
  (52769,3,[2, 2, 2, 2, 2, 17, 97]),
  (142039,3,[2, 3, 3, 13, 607]),
  (157109,2,[2, 2, 7, 31, 181]),
  (406207,3,[2, 3, 3, 22567]),
  (481177,5,[2, 2, 2, 3, 3, 41, 163]),
  (821459,2,[2, 11, 37339]),
  (957409,7,[2, 2, 2, 2, 2, 3, 9973]),
  (1066001,3,[2, 2, 2, 2, 5, 5, 5, 13, 41]),
  (1524179,2,[2, 37, 43, 479]),
  (1642919,11,[2, 821459]),
  (1722463,5,[2, 3, 7, 41011]),
  (2532913,5,[2, 2, 2, 2, 3, 52769]),
  (6631883,2,[2, 1811, 1831]),
  (12677029,2,[2, 2, 3, 7, 13, 13, 19, 47]),
  (19959223,3,[2, 3, 73, 45569]),
  (48744841,11,[2, 2, 2, 3, 5, 406207]),
  (50145517,5,[2, 2, 3, 3, 59, 23609]),
  (50240737,10,[2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 71]),
  (51168049,43,[2, 2, 2, 2, 3, 1066001]),
  (52737721,19,[2, 2, 2, 3, 5, 7, 7, 8969]),
  (55141993,15,[2, 2, 2, 3, 3, 3, 29, 8803]),
  (56559241,13,[2, 2, 2, 3, 3, 5, 157109]),
  (61151617,10,[2, 2, 2, 2, 2, 2, 2, 3, 3, 109, 487]),
  (61595761,21,[2, 2, 2, 2, 3, 5, 17, 31, 487]),
  (64296829,2,[2, 2, 3, 3, 3, 3, 3, 29, 2281]),
  (66168577,5,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3191]),
  (66414781,7,[2, 2, 3, 3, 5, 241, 1531]),
  (66905869,6,[2, 2, 3, 137, 40697]),
  (137304931,2,[2, 3, 5, 7, 241, 2713]),
  (292352581,7,[2, 2, 3, 3, 5, 13, 101, 1237]),
  (542454091,3,[2, 3, 5, 61, 461, 643]),
  (2923525811,2,[2, 5, 292352581]),
  (34600842613,2,[2, 2, 3, 3, 7, 137304931]),
  (35082309733,5,[2, 2, 3, 2923525811]),
  (35172208801,26,[2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 6701]),
  (36078812773,2,[2, 2, 3, 1187, 2532913]),
  (37436916337,11,[2, 2, 2, 2, 3, 53, 179, 229, 359]),
  (39056694553,5,[2, 2, 2, 3, 3, 542454091]),
  (41510177437,15,[2, 2, 3, 7, 13, 79, 481177]),
  (42564745453,6,[2, 2, 3, 17, 127, 1642919]),
  (42746941789,2,[2, 2, 3, 281, 12677029]),
  (42974601841,7,[2, 2, 2, 2, 3, 3, 3, 3, 5, 6631883]),
  (44548985737,5,[2, 2, 2, 3, 3, 31, 19959223]),
  (45304696597,5,[2, 2, 3, 2477, 1524179]),
  (46496182573,2,[2, 2, 3, 3, 3, 7, 433, 142039]),
  (46754535673,7,[2, 2, 2, 3, 3, 13, 29, 1722463]),
  (47157919057,5,[2, 2, 2, 2, 3, 3, 43, 281, 27103]),
  (48483191761,31,[2, 2, 2, 2, 3, 5, 211, 957409]),
  (48500687749,10,[2, 2, 3, 53, 349, 353, 619]),
  (48549861637,2,[2, 2, 3, 83, 48744841])]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem good : tableChecks [] rows=true := by decide +kernel

private lemma recorded_prime {p : ℕ} (mem : p ∈ rows.map Prod.fst) : p.Prime := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact table_primes [] rows (by simp) good r hr

def mark (j p e : ℕ) : Prop :=
  (2^(j-1)).sqrt/4<p ∧ p≤(2^j).sqrt/4 ∧ p.Prime ∧ p%12=1 ∧ e<2^j ∧
    (5 : ZMod (2^(j+2)))^e=(p : ZMod (2^(j+2)))

def hit (i j p d : ℕ) (m : ℤ) : Prop :=
  ∃ q r s a b u v : ℕ, mark i p a ∧ mark i q b ∧ mark j r u ∧ mark j s v ∧
    b<a ∧ v<u ∧ a-b=d ∧ u-v=d ∧ 2^(j/2)*(j+1)^2≤d ∧ (p:ℤ)*s-(q:ℤ)*r=12*(2:ℤ)^i*m

private lemma marked {j p e Q : ℕ} (modulus : 2^(j+2)=Q)
    (bin : 2^(j-1)<(4*p)^2 ∧ (4*p)^2≤2^j ∧ p%12=1 ∧ e<2^j)
    (prime : p.Prime) (power : (5 : ZMod Q)^e=(p : ZMod Q)) : mark j p e := by
  subst Q
  have lo := Nat.sqrt_lt'.mpr bin.1
  have hi := Nat.le_sqrt'.mpr bin.2.1
  exact ⟨by omega,by omega,prime,bin.2.2.1,bin.2.2.2,power⟩


private lemma mark_56_50145517 : mark 56 50145517 2616584362977367 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_50240737 : mark 56 50240737 42594625874191944 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_51168049 : mark 56 51168049 738555839002836 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_52737721 : mark 56 52737721 42482847798463386 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_55141993 : mark 56 55141993 8162327468877806 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_56559241 : mark 56 56559241 65818639272129702 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_61151617 : mark 56 61151617 36970053034976672 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_61595761 : mark 56 61595761 34105980911493252 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_64296829 : mark 56 64296829 30305130173226819 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_66168577 : mark 56 66168577 71936430042832448 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_66414781 : mark 56 66414781 51477481320685747 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_56_66905869 : mark 56 66905869 38153856435248943 :=
  marked (Q:=288230376151711744) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_34600842613 : mark 75 34600842613 27307412841905193372917 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_35082309733 : mark 75 35082309733 372995980043280893513 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_35172208801 : mark 75 35172208801 22061122477296528983896 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_36078812773 : mark 75 36078812773 23332962190379273609417 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_37436916337 : mark 75 37436916337 16102860311655904804868 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_39056694553 : mark 75 39056694553 7444014674895225749186 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_41510177437 : mark 75 41510177437 31700967653993694740571 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_42564745453 : mark 75 42564745453 7444005792039779255383 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_42746941789 : mark 75 42746941789 16102851317022382582507 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_42974601841 : mark 75 42974601841 23332918875225421801476 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_44548985737 : mark 75 44548985737 27307411658101793100646 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_45304696597 : mark 75 45304696597 22061118429421005228205 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_46496182573 : mark 75 46496182573 35698142119649280077831 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_46754535673 : mark 75 46754535673 31498904697515246345866 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_47157919057 : mark 75 47157919057 372954348743411287884 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_48483191761 : mark 75 48483191761 35698104704348683831724 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_48500687749 : mark 75 48500687749 31498835377669566490785 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

private lemma mark_75_48549861637 : mark 75 48549861637 31700961536202924037825 :=
  marked (Q:=151115727451828646838272) (by decide) (by decide) (recorded_prime (by decide)) (by reduce_mod_char)

/-- One signed carry label with 3 certified distinct long integer differences. -/
theorem triple_at_75_for_prime_66168577 :
    3*75/4=56 ∧
    6117790770702746<41631299869605629 ∧
    41631299869605629<69319845679855081 ∧
    hit 56 75 66168577 6117790770702746 (1) ∧
    hit 56 75 66168577 41631299869605629 (1) ∧
    hit 56 75 66168577 69319845679855081 (1) := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · exact ⟨56559241, 41510177437, 48549861637, 71936430042832448, 65818639272129702, 31700967653993694740571, 31700961536202924037825, mark_56_66168577, mark_56_56559241, mark_75_41510177437, mark_75_48549861637, by decide⟩
  · exact ⟨64296829, 35082309733, 47157919057, 71936430042832448, 30305130173226819, 372995980043280893513, 372954348743411287884, mark_56_66168577, mark_56_64296829, mark_75_35082309733, mark_75_47157919057, by decide⟩
  · exact ⟨50145517, 46754535673, 48500687749, 71936430042832448, 2616584362977367, 31498904697515246345866, 31498835377669566490785, mark_56_66168577, mark_56_50145517, mark_75_46754535673, mark_75_48500687749, by decide⟩

/-- One signed carry label with 3 certified distinct long integer differences. -/
theorem triple_at_75_for_prime_66414781 :
    3*75/4=56 ∧
    8882855446493803<8994633522222361 ∧
    8994633522222361<43315153851807941 ∧
    hit 56 75 66414781 8882855446493803 (1) ∧
    hit 56 75 66414781 8994633522222361 (1) ∧
    hit 56 75 66414781 43315153851807941 (1) := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · exact ⟨50240737, 39056694553, 42564745453, 51477481320685747, 42594625874191944, 7444014674895225749186, 7444005792039779255383, mark_56_66414781, mark_56_50240737, mark_75_39056694553, mark_75_42564745453, by decide⟩
  · exact ⟨52737721, 37436916337, 42746941789, 51477481320685747, 42482847798463386, 16102860311655904804868, 16102851317022382582507, mark_56_66414781, mark_56_52737721, mark_75_37436916337, mark_75_42746941789, by decide⟩
  · exact ⟨55141993, 36078812773, 42974601841, 51477481320685747, 8162327468877806, 23332962190379273609417, 23332918875225421801476, mark_56_66414781, mark_56_55141993, mark_75_36078812773, mark_75_42974601841, by decide⟩

/-- One signed carry label with 3 certified distinct long integer differences. -/
theorem triple_at_75_for_prime_66905869 :
    3*75/4=56 ∧
    1183803400272271<4047875523755691 ∧
    4047875523755691<37415300596246107 ∧
    hit 56 75 66905869 1183803400272271 (1) ∧
    hit 56 75 66905869 4047875523755691 (1) ∧
    hit 56 75 66905869 37415300596246107 (1) := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · exact ⟨61151617, 34600842613, 44548985737, 38153856435248943, 36970053034976672, 27307412841905193372917, 27307411658101793100646, mark_56_66905869, mark_56_61151617, mark_75_34600842613, mark_75_44548985737, by decide⟩
  · exact ⟨61595761, 35172208801, 45304696597, 38153856435248943, 34105980911493252, 22061122477296528983896, 22061118429421005228205, mark_56_66905869, mark_56_61595761, mark_75_35172208801, mark_75_45304696597, by decide⟩
  · exact ⟨51168049, 46496182573, 48483191761, 38153856435248943, 738555839002836, 35698142119649280077831, 35698104704348683831724, mark_56_66905869, mark_56_51168049, mark_75_46496182573, mark_75_48483191761, by decide⟩

end Erdos1191FirstTriples
