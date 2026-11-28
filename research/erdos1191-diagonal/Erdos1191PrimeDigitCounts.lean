import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-! # Counting primes in a short interval of canonical logarithms

A subset of distinct primes is recovered from its product. The quotient
of that product by the modulus, and the sum of its small logarithmic
displacements, therefore furnish an injective code. Three factors give
a power saving for every deep class of the higher binary digits.
-/

namespace Erdos1191PrimeDigitCounts
open Finset

private theorem product_log (S : Finset ℕ) (e : ℕ → ℕ) {g Q : ℕ}
    (logs : ∀ p∈S, g^(e p) ≡ p [MOD Q]) :
    g^(∑ p∈S, e p) ≡ ∏ p∈S, p [MOD Q] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp,pow_add]
    exact (logs p (mem_insert_self ..)).mul (ih (fun q hq => logs q (mem_insert_of_mem hq)))

/-- This holds at any horizon and for an ordinary interval of complete
exponents at any location. The exponents and primes need no distribution
assumption. -/
theorem prime_log_interval (B : Finset ℕ) (e : ℕ → ℕ) {g Q U L W d : ℕ}
    (dw : 0<d) (ww : 0<W)
    (marks : ∀ p∈B, p.Prime ∧ p≤U ∧ L≤e p ∧ e p<L+W ∧ g^(e p)≡p [MOD Q]) :
    B.card.choose d ≤ (d*W)*(U^d/Q+1) := by
  let C := B.powersetCard d
  let small := fun S : Finset ℕ => ∑ p∈S, (e p-L)
  let value := fun S : Finset ℕ => ∏ p∈S, p
  have spec {S : Finset ℕ} (h : S∈C) : S⊆B ∧ S.card=d := mem_powersetCard.mp h
  have sum_eq {S : Finset ℕ} (h : S∈C) : (∑ p∈S, e p)=small S+d*L := by
    calc
      _ = ∑ p∈S, ((e p-L)+L) := by
        apply sum_congr rfl
        intro p hp
        exact (Nat.sub_add_cancel (marks p ((spec h).1 hp)).2.2.1).symm
      _ = _ := by simp [small,sum_add_distrib,(spec h).2]
  have code : C.card≤((range (d*W)) ×ˢ (range (U^d/Q+1))).card := by
    apply card_le_card_of_injOn (fun S => (small S,value S/Q))
    · intro S h
      obtain ⟨sub,card⟩ := spec h
      have s : small S≤d*(W-1) := by
        calc
          _ ≤ ∑ _∈S, (W-1) := by
            apply sum_le_sum
            intro p hp
            have b := (marks p (sub hp)).2.2.2.1
            omega
          _ = _ := by simp [card]
      have v : value S ≤ U^d := by
        calc
          _ ≤ ∏ _∈S, U := prod_le_prod' (fun p hp => (marks p (sub hp)).2.1)
          _ = _ := by simp [card]
      exact mem_product.mpr ⟨mem_range.mpr (s.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) dw)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v))⟩
    · intro S hs R hr eq
      have hsmall : small S=small R := congrArg Prod.fst eq
      have hdiv : value S/Q=value R/Q := congrArg Prod.snd eq
      have same := congrArg (fun x : ℕ => x+d*L) hsmall
      rw [← sum_eq hs,← sum_eq hr] at same
      have power {V : Finset ℕ} (hv : V∈C) :
          g^(∑ p∈V, e p) ≡ value V [MOD Q] :=
        product_log V e (fun p hp => (marks p ((spec hv).1 hp)).2.2.2.2)
      have pp := power hs
      rw [same] at pp
      have ident := Nat.ext_div_modEq hdiv (pp.symm.trans (power hr))
      have recover {V : Finset ℕ} (hv : V∈C) : (value V).primeFactors=V :=
        Nat.primeFactors_prod (fun p hp => (marks p ((spec hv).1 hp)).1)
      exact (recover hs).symm.trans ((congrArg Nat.primeFactors ident).trans (recover hr))
  simpa [C,card_product] using code

/-- An explicit form at the higher-digit period 4MD; the class is the
interval [bM,(b+1)M) of representatives at the intermediate precision. -/
theorem cubic_digit_bound (B : Finset ℕ) (e : ℕ → ℕ) {M D U b : ℕ}
    (pos : 0<M)
    (marks : ∀ p∈B, p.Prime ∧ p≤U ∧ b*M≤e p ∧ e p<b*M+M ∧
      5^(e p)≡p [MOD 4*M*D]) :
    (B.card-2)^3*D≤18*(M*D+U^3) := by
  have h := prime_log_interval B e (d:=3) (by decide) pos marks
  have choose : (B.card-2)^3≤6*B.card.choose 3 := by
    have hc := Nat.descFactorial_eq_factorial_mul_choose B.card 3
    norm_num [Nat.descFactorial_succ,Nat.factorial] at hc
    calc
      _ ≤ (B.card-2)*(B.card-1)*B.card := by
        rw [pow_succ,pow_two]
        gcongr <;> omega
      _ = _ := by nlinarith [hc]
  have division : (M*D)*(U^3/(4*M*D))≤U^3 := by
    calc
      _ ≤ (4*M*D)*(U^3/(4*M*D)) := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := Nat.mul_div_le ..
  have amplified := Nat.mul_le_mul_right D (choose.trans (Nat.mul_le_mul_left 6 h))
  nlinarith [amplified,division]

/-- Direct specialization to the canonical base-five exponents of a prime
set at any higher horizon. The filter extracts k bits above bit i. -/
theorem five_digit_class (S : Finset ℕ) (e : ℕ → ℕ) {i k j U b : ℕ}
    (level : i+k≤j)
    (primeLogs : ∀ p∈S, p.Prime ∧ p≤U ∧ 5^(e p)≡p [MOD 2^(j+2)]) :
    ((S.filter (fun p => (e p%2^(i+k))/2^i=b)).card-2)^3*2^k≤
      18*(2^i*2^k+U^3) := by
  let reduced := fun p => e p%2^(i+k)
  apply cubic_digit_bound _ reduced (b:=b) (by positivity)
  intro p hp
  obtain ⟨hin, digit⟩ := mem_filter.mp hp
  obtain ⟨prime,size,original⟩ := primeLogs p hin
  have eql : reduced p/2^i=b := digit
  have decomp := Nat.mod_add_div (reduced p) (2^i)
  have rest := Nat.mod_lt (reduced p) (by positivity : 0<2^i)
  rw [eql, Nat.mul_comm _ b] at decomp
  refine ⟨prime,size,by omega,by omega,?_⟩
  have period : (5 : ZMod (2^(i+k+2)))^(2^(i+k))=1 := by
    simpa only [ZMod.orderOf_five] using (pow_orderOf_eq_one (5 : ZMod (2^(i+k+2))))
  have same : reduced p ≡ e p [MOD 2^(i+k)] := by simp [reduced,Nat.ModEq]
  have eq := pow_eq_pow_of_modEq same period
  have cong : 5^(reduced p) ≡ 5^(e p) [MOD 2^(i+k+2)] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using eq)
  have div : (2:ℕ)^(i+k+2)∣2^(j+2) := pow_dvd_pow _ (by omega)
  have form : (2:ℕ)^(i+k+2)=4*2^i*2^k := by rw [pow_add,pow_add]; ring
  rw [← form]
  exact cong.trans (original.of_dvd div)

/-- If D divides the signed carry of a true match, the full lifted
congruence forces the two lower primes into the same higher-digit class. -/
theorem class_for_carry {D H u m x y : ℤ} (level : D∣H)
    (unit : IsCoprime D u) (matchEq : H∣u*(x-y)-3*m) (carry : D∣m) :
    D∣x-y := by
  have three : D∣3*m := dvd_mul_of_dvd_right carry _
  exact unit.dvd_of_dvd_mul_left ((dvd_sub_left three).mp (level.trans matchEq))

/-- Equal determinant labels give two simultaneous divisibilities. The
second uses both a factor of the carry and a factor of the difference
between the numerical upper denominator primes. -/
theorem classes_for_twins {g L H m u v a b c s t : ℤ} (level : g*L∣H)
    (unit : IsCoprime g u) (unit' : IsCoprime (g*L) v)
    (first : H∣u*(a-b)-3*m) (twins : H∣v*(b-c)-3*(m*(s-t)))
    (carry : g∣m) (apart : L∣s-t) : g∣a-b ∧ g*L∣b-c := by
  exact ⟨class_for_carry ((dvd_mul_right g L).trans level) unit first carry,
         class_for_carry level unit' twins (mul_dvd_mul carry apart)⟩

private theorem mass_of_bin {n M D U : ℕ} (pos : 0<M)
    (bound : (n-2)^3*D≤18*(M*D+U^3)) : n^3*D≤486*(M*D+U^3) := by
  by_cases small : n≤2
  · have left := Nat.mul_le_mul_right D (Nat.pow_le_pow_left small 3)
    have right := Nat.mul_le_mul_right D (show 1≤M from pos)
    norm_num at left right
    omega
  · have amp := Nat.mul_le_mul_right D
        (Nat.pow_le_pow_left (show n≤3*(n-2) by omega) 3)
    nlinarith

/-- Two different intermediate precisions may be used. The first controls
the partner relative to the anchor, and the second controls the next
partner relative to the first. All numerical lower primes are included. -/
theorem nested_digit_triples (S : Finset ℕ) (e : ℕ → ℕ) {i k l j U : ℕ}
    (firstLevel : i+k≤j) (secondLevel : i+l≤j)
    (primeLogs : ∀ p∈S, p.Prime ∧ p≤U ∧ 5^(e p)≡p [MOD 2^(j+2)])
    (R : Finset (ℕ × ℕ × ℕ))
    (valid : ∀ p q r, (p,q,r)∈R → p∈S ∧ q∈S ∧ r∈S ∧
       (e q%2^(i+k))/2^i=(e p%2^(i+k))/2^i ∧
       (e r%2^(i+l))/2^i=(e q%2^(i+l))/2^i) :
    R.card^3*(2^k*2^l)≤486^2*S.card^3*(2^i*2^k+U^3)*(2^i*2^l+U^3) := by
  let digit := fun h p => (e p%2^(i+h))/2^i
  let F := fun h p => S.filter (fun q => digit h q=digit h p)
  rcases S.eq_empty_or_nonempty with hs|hs
  · have : R=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨p,q,r⟩ h
      simpa [hs] using (valid p q r h).1
    simp [this]
  obtain ⟨p₀,_,firstMax⟩ := exists_max_image S (fun p => (F k p).card) hs
  obtain ⟨p₁,_,secondMax⟩ := exists_max_image S (fun p => (F l p).card) hs
  let n := (F k p₀).card
  let m := (F l p₁).card
  have inject : R.card≤(S.sigma (fun p => (F k p).sigma (fun q => F l q))).card := by
    apply card_le_card_of_injOn (fun z => ⟨z.1,⟨z.2.1,z.2.2⟩⟩)
    · rintro ⟨p,q,r⟩ h
      obtain ⟨hp,hq,hr,hq',hr'⟩ := valid p q r h
      exact mem_sigma.mpr ⟨hp,mem_sigma.mpr ⟨mem_filter.mpr ⟨hq,hq'⟩,mem_filter.mpr ⟨hr,hr'⟩⟩⟩
    · rintro ⟨p,q,r⟩ _ ⟨a,b,c⟩ _ he
      simpa using he
  have count : R.card≤S.card*n*m := by
    calc
      _ ≤ _ := inject
      _ = ∑ p∈S, ∑ q∈F k p, (F l q).card := by simp only [card_sigma]
      _ ≤ ∑ p∈S, ∑ _q∈F k p, m := by
        apply sum_le_sum
        intro p hp
        exact sum_le_sum (fun q hq => secondMax q (mem_filter.mp hq).1)
      _ ≤ ∑ _p∈S, n*m := by
        apply sum_le_sum
        intro p hp
        simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
          (Nat.mul_le_mul_right m (firstMax p hp))
      _ = _ := by simp [Nat.mul_assoc]
  have first := mass_of_bin (M:=2^i) (by positivity)
    (five_digit_class S e (b:=digit k p₀) firstLevel primeLogs)
  have second := mass_of_bin (M:=2^i) (by positivity)
    (five_digit_class S e (b:=digit l p₁) secondLevel primeLogs)
  change n^3*2^k≤486*(2^i*2^k+U^3) at first
  change m^3*2^l≤486*(2^i*2^l+U^3) at second
  calc
    _ ≤ (S.card*n*m)^3*(2^k*2^l) := by gcongr
    _ = S.card^3*((n^3*2^k)*(m^3*2^l)) := by ring
    _ ≤ S.card^3*((486*(2^i*2^k+U^3))*(486*(2^i*2^l+U^3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul first second)
    _ = _ := by ring

end Erdos1191PrimeDigitCounts
