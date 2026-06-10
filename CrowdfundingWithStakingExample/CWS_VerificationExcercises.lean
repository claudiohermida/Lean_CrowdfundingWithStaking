
import Mathlib
import CrowdfundingWithStakingExample.CWS_Contract
-- import zkLean

namespace CrowdfundingWithStaking

open Std Do
/--
  Excercise 1: State Integrity Invariant.
  Prove that the sum of all principals in the ledger equals the campaign's raised amount.
-/
def totalPrincipal (l : List Contributor) : Amount :=
  List.sum (l.map (λ x : Contributor  => x.principal))

/-- ReqTP = raised equals totalPrincipal -/
def invariant_ReqTP (st : State) :=
  st.campaign.raised = totalPrincipal st.ledger

/-- Property: Each contributor in the ledger has a unique address -/
def UniqueAddrs (st: State) : Prop :=
  st.ledger.Pairwise (λ c1 c2 => c1.addr ≠ c2.addr)

/-- we provide an equivalent characterization of UniqueAddrs that we will useful in calculations -/

lemma unique_addrs_via_singleton_list (l : List Contributor) :
  l.Pairwise (λ c1 c2 => c1.addr ≠ c2.addr) ↔
  (∀ addr contributor, l.find? (λ c => c.addr == addr) = some contributor →
    l.filter (λ x => x.addr == addr) = [contributor]) := by
  constructor
  · intro hPairwise addr contributor hFind
    induction l generalizing addr contributor with
    | nil => cases hFind
    | cons c cs ih =>
      simp [List.find?] at hFind
      split at hFind
      · rename_i heq
        have hc : c.addr = addr := beq_iff_eq.mp heq
        have hEq : contributor = c := (Option.some_injective _ hFind).symm
        subst hEq
        simp [hc, List.filter_cons, beq_iff_eq]
        intro y hy
        have h_ne := (List.pairwise_cons.1 hPairwise).1 y hy
        rw [hc] at h_ne
        exact h_ne.symm
      · rename_i h_nomatch
        simp [h_nomatch] at hFind ⊢
        exact ih (List.pairwise_cons.1 hPairwise).2 addr contributor hFind
  · intro hRHS
    induction l with
    | nil => exact List.Pairwise.nil
    | cons c cs ih =>
      refine List.pairwise_cons.mpr ⟨?_, ih ?_⟩
      · intro x hx
        by_cases heq : c.addr = x.addr
        · have hFind : (c :: cs).find? (λ d => d.addr == c.addr) = some c := by
            simp [List.find?]
          have hFilt := hRHS c.addr c hFind
          have h_mem : x ∈ (c :: cs).filter (λ d => d.addr == c.addr) := by
            refine List.mem_filter.mpr ⟨List.mem_cons_of_mem c hx, ?_⟩
            simp [heq]
          rw [hFilt] at h_mem
          have hx_eq_c : x = c := List.mem_singleton.mp h_mem
          have hc_in_cs : c ∈ cs := hx_eq_c.symm ▸ hx
          have h_eq_filt :
              (c :: cs).filter (λ x => x.addr == c.addr) =
                c :: cs.filter (λ x => x.addr == c.addr) := by
            simp
          have h_cons : c :: cs.filter (λ x => x.addr == c.addr) = [c] := by
            simpa [h_eq_filt] using hFilt
          have hfilt_cs : cs.filter (λ x => x.addr == c.addr) = [] := by
            injection h_cons
          have hc_mem : c ∈ cs.filter (λ x => x.addr == c.addr) := by
            refine List.mem_filter.mpr ⟨hc_in_cs, ?_⟩
            simp -- [beq_iff_eq]
          simpa [hfilt_cs] using hc_mem
        · exact heq
      · intro addr contributor hFind
        have h_nomatch : (c.addr == addr) = false := by
          by_cases h : c.addr = addr
          · exfalso
            have h_top : (c :: cs).find? (λ d => d.addr == addr) = some c := by
              simp [List.find?, h]
            have h_filt := hRHS addr c h_top
            have hmem_cs : contributor ∈ cs := List.mem_of_find?_eq_some hFind
            have h_eq_filt :
                (c :: cs).filter (λ x => x.addr == addr) =
                  c :: cs.filter (λ x => x.addr == addr) := by
              simp [h]
            have h_cons : c :: cs.filter (λ x => x.addr == addr) = [c] := by
              simpa [h_eq_filt] using h_filt
            have hfilt_cs : cs.filter (λ x => x.addr == addr) = [] := by
              injection h_cons
            have hmem_filter : contributor ∈ cs.filter (λ x => x.addr == addr) := by
              refine List.mem_filter.mpr ⟨hmem_cs, ?_⟩
              simpa [beq_iff_eq, h] using List.find?_some hFind
            simpa [hfilt_cs] using hmem_filter
          · simp [h]
        have h_find' : (c :: cs).find? (λ d => d.addr == addr) = some contributor := by
          simp [List.find?, h_nomatch, hFind]
        simpa [List.filter_cons, h_nomatch, beq_iff_eq] using hRHS addr contributor h_find'

lemma unique_addrs_via_singleton (st : State) :
  UniqueAddrs st ↔
  (∀ addr contributor, st.ledger.find? (λ c => c.addr == addr) = some contributor →
  st.ledger.filter (λ x => x.addr == addr) = [contributor]) := by
  simpa [UniqueAddrs] using unique_addrs_via_singleton_list st.ledger

-- we prove that each action preserves these invariants in a series of lemmas -/

/-- contribute preserves invariants: -/
lemma contribute_preserves_invariant_ReqTP (sender: Addr) (amt: Amount) :
      ∀ st st' , contribute sender amt st = some st' ->
      invariant_ReqTP st -> invariant_ReqTP st' := by
     intro st st' hStep hInv
     unfold contribute at hStep
     split at hStep; next => contradiction
     simp at hStep
     have hLedger: totalPrincipal st'.ledger = amt + totalPrincipal st.ledger := by
       rw [← hStep]; simp [totalPrincipal]
     have hRaised: st'.campaign.raised = amt + st.campaign.raised := by
       rw [← hStep]; simp; ring
     unfold invariant_ReqTP at *
     rw [hRaised, hLedger, hInv]

lemma contribute_preserves_UniqueAddrs (sender: Addr) (amt: Amount):
       ∀ st st' , contribute sender amt st = some st' ->
      UniqueAddrs st -> UniqueAddrs st' := by
      intro st st' hStep hUnique
      unfold UniqueAddrs at *
      unfold contribute at hStep
      split at hStep; next => contradiction
      rename_i hCond
      simp at hStep
      rw [← hStep]
      simp [List.pairwise_cons, hUnique]
      intro c hIn
      simp at hCond
      obtain ⟨_, hAny⟩ := hCond
      specialize hAny c hIn
      exact Ne.symm hAny

/-- closeCampaign preserves invariants: -/
lemma closeCampaign_preserves_invariant_ReqTP :
       ∀ st st' , closeCampaign  st = some st' ->
      invariant_ReqTP st -> invariant_ReqTP st' := by
      intro st st' hStep hInv
      unfold invariant_ReqTP at *
      unfold closeCampaign at hStep
      injection hStep with hStep
      have hLedger: totalPrincipal st'.ledger = totalPrincipal st.ledger := by
        rw [← hStep]
      have hRaised: st'.campaign.raised = st.campaign.raised := by
        rw [← hStep]
      simp [hInv, hLedger, hRaised]

lemma closeCampaign_preserves_UniqueAddrs :
       ∀ st st' , closeCampaign  st = some st' ->
      UniqueAddrs st -> UniqueAddrs st' := by
      intro st st' hStep hUnique
      unfold UniqueAddrs at *
      unfold closeCampaign at hStep
      injection hStep with hStep
      have hLedger : st'.ledger = st.ledger := by rw [← hStep]
      rw [hLedger]
      exact hUnique

/-- withdrawInterest preserves invariants: -/

lemma withdrawInterest_preserves_invariant_ReqTP (sender: Addr):
       ∀ st st' , withdrawInterest sender st = some st' ->
      invariant_ReqTP st -> invariant_ReqTP st' := by
      intro st st' hStep hInv
      unfold invariant_ReqTP at *
      unfold withdrawInterest at hStep
      simp [Option.bind] at hStep
      split at hStep; next => contradiction
      simp at hStep
      have hLedger: totalPrincipal st'.ledger = totalPrincipal st.ledger := by
        rw [← hStep]
        simp [totalPrincipal]
        induction st.ledger with
        | nil => rfl
        | cons head tail ih =>
          simp [ih]
          split <;> rfl
      have hRaised: st'.campaign.raised = st.campaign.raised := by
        rw [← hStep]
      simp [hInv, hLedger, hRaised]



lemma withdrawInterest_preserves_UniqueAddrs (sender: Addr):
       ∀ st st' , withdrawInterest sender st = some st' ->
      UniqueAddrs st -> UniqueAddrs st' := by
      intro st st' hStep hUnique
      unfold UniqueAddrs at *
      unfold withdrawInterest at hStep
      simp [Option.bind] at hStep
      split at hStep; next => contradiction
      simp at hStep
      rw [← hStep]
      simp
      apply List.Pairwise.map (R := λ c1 c2 => c1.addr ≠ c2.addr)
      · intro a b hneq
        split <;> split <;> simp_all
      · exact hUnique


/-- claimRefund preserves invariants: -/

lemma claimRefund_preserves_UniqueAddrs (sender: Addr):
       ∀ st st' , claimRefund sender st = some st' ->
      UniqueAddrs st -> UniqueAddrs st' := by
      intro st st' hStep hUnique
      unfold UniqueAddrs at *
      unfold claimRefund at hStep
      simp [Option.bind] at hStep
      split at hStep; next => contradiction
      simp at hStep
      obtain ⟨_, hStep⟩ := hStep
      have hLedger : st'.ledger = List.filter (fun x => x.addr != sender) st.ledger := by
        rw [← hStep]
      rw [hLedger]
      apply List.Pairwise.sublist List.filter_sublist hUnique


lemma claimRefund_preserves_invariant_ReqTP (sender : Addr) :
    ∀ st st', claimRefund sender st = some st' →
    invariant_ReqTP st ∧ UniqueAddrs st → invariant_ReqTP st' := by
  intro st st' hStep ⟨hInv, hUniqueSt⟩
  unfold invariant_ReqTP at *
  unfold claimRefund at hStep
  simp [Option.bind] at hStep
  split at hStep; next => contradiction
  rename_i contributor hFind
  simp at hStep
  obtain ⟨_, hStep⟩ := hStep
  have hLedgerEq : st'.ledger = st.ledger.filter (fun c => c.addr != sender) := by
    rw [← hStep]
  have hRaisedEq : st'.campaign.raised = st.campaign.raised - contributor.principal := by
    rw [← hStep]
  have hSumFilter : totalPrincipal (st.ledger.filter (fun c => c.addr != sender)) = totalPrincipal st.ledger - contributor.principal := by
    simp [totalPrincipal]
    have h_filt_match : st.ledger.filter (fun x => x.addr == sender) = [contributor] :=
      (unique_addrs_via_singleton st).mp hUniqueSt sender contributor hFind
    have h_perm := List.filter_append_perm (fun c => c.addr != sender) st.ledger
    have h_sum_eq := h_perm.map (fun c => c.principal) |>.sum_eq
    simp [List.map_append, List.sum_append] at h_sum_eq
    have h_not_p : (fun c: Contributor => !(c.addr != sender)) = (fun c => c.addr == sender) := by
      ext c; simp; rfl
    rw [h_not_p, h_filt_match] at h_sum_eq
    simp at h_sum_eq
    rw [eq_sub_iff_add_eq]
    rw [h_sum_eq]
  rw [hLedgerEq, hRaisedEq, hSumFilter, hInv]




#check List.sum_map_filter_add_sum_map_filter_not



/-- putting it all together: contract preserves the invariants -/


theorem contract_preserves_invariants : ∀ (act : Action) (st st' : State),
      contract st act = some st' ->
      invariant_ReqTP st ∧ UniqueAddrs st -> invariant_ReqTP st' ∧ UniqueAddrs st' := by
      intro act st st' hStep ⟨hInvRTP, hUnique⟩
      cases act with
      | contribute sender amt =>
        simp [contract] at hStep
        exact ⟨contribute_preserves_invariant_ReqTP sender amt st st' hStep hInvRTP,
               contribute_preserves_UniqueAddrs sender amt st st' hStep hUnique⟩
      | closeCampaign =>
        simp [contract] at hStep
        exact ⟨closeCampaign_preserves_invariant_ReqTP st st' hStep hInvRTP,
               closeCampaign_preserves_UniqueAddrs st st' hStep hUnique⟩
      | withdrawInterest sender =>
        simp [contract] at hStep
        exact ⟨withdrawInterest_preserves_invariant_ReqTP sender st st' hStep hInvRTP,
               withdrawInterest_preserves_UniqueAddrs sender st st' hStep hUnique⟩
      | claimRefund sender =>
        simp [contract] at hStep
        exact ⟨claimRefund_preserves_invariant_ReqTP sender st st' hStep ⟨hInvRTP, hUnique⟩,
               claimRefund_preserves_UniqueAddrs sender st st' hStep hUnique⟩




/--
def run (st: State) (acts : List Action) : Option State :=
  match acts with
  | [] => st
  | (h :: t) =>
       contract st h >>=
       (λ st'. run st' t)
-/

def run (st : State) (acts : List Action) : Option State :=
  acts.foldlM (fun s a => contract s a) st

/-
List.foldlM.{u, v, w} {m : Type u → Type v} [Monad m] {s : Type u} {α : Type w} (f : s → α → m s) (init : s) :
  List α → m s
Folds a monadic function over a list from the left, accumulating a value starting with init. The accumulated value is combined with the each element of the list in order, using f.

Example:

example [Monad m] (f : α → β → m α) :
    List.foldlM (m := m) f x₀ [a, b, c] = (do
      let x₁ ← f x₀ a
      let x₂ ← f x₁ b
      let x₃ ← f x₂ c
      pure x₃)
  := by rfl
  -/


-- theorem run_sequence_preserves_invariants' (acts : List Action) :
--       ∀ (st st' : State), run st acts = some st' →
--       invariant_ReqTP st ∧ UniqueAddrs st -> invariant_ReqTP st' ∧ UniqueAddrs st' := by
--   induction acts generalizing st with
--   | nil =>
--     simp [run, List.foldlM]
--     intro st st' h hInv; cases h; exact hInv
--   | cons act acts' ih =>
--     intro st st_final hRun hInv
--     simp [run, List.foldlM, bind, Option.bind] at hRun
--     -- mSpec automatically matches the 'contract' call against its preservation theorem
--     mSpec hRun using contract_preserves_invariants
--     exact ih _ _ hRun ‹_›


theorem run_sequence_preserves_invariants (acts : List Action) :
      ∀ (st st' : State), run st acts = some st' →
      invariant_ReqTP st ∧ UniqueAddrs st -> invariant_ReqTP st' ∧ UniqueAddrs st' := by
  induction acts  with
  | nil =>
    simp [run, List.foldlM]
    intro st   hInvRTP hUnique;  exact ⟨hInvRTP, hUnique⟩
  | cons act acts' ih =>
    intro st st_final hRun hInv
    simp [run, List.foldlM] at hRun
    cases hContract : contract st act with
    | none => simp [hContract] at hRun
    | some st_next =>
      simp [hContract] at hRun
      exact ih st_next st_final hRun (contract_preserves_invariants act st st_next hContract hInv)

/--
  Exercise 2: Refund Safety.
  Prove that a refund is impossible if the campaign goal was successfully met.
-/
theorem no_refund_if_goal_met (st : State) (sender : Addr) :
  st.campaign.raised >= st.campaign.goal ->
  claimRefund sender st = none := by
  intro hGoal
  unfold claimRefund
  simp
  intro c hFind
  -- Logic: If hGoal is true, the condition 'raised < goal' in claimRefund must be false.
  simp [hGoal] at *


/--
  Exercise 3: Vesting Enforcement.
  Prove that a refund cannot be claimed before the 3-year vesting period,
  even if the campaign failed.
-/
theorem refund_requires_three_years (st : State) (sender : Addr) (c : Contributor) :
  st.ledger.find? (λ x => x.addr == sender) = some c ->
  st.currentYear < c.startYear + 3 ->
  claimRefund sender st = none := by
  intro hFind hVesting
  unfold claimRefund
  simp [hFind]
  intro hCampaignClosed hGoalMet
  exact hVesting


/--
  Exercise 4: Sequential Refund Lock.
  Prove that if a user contributes in year T, and the campaign is closed,
  they still cannot claim a refund in year T + 2 (because 3 years haven't passed).
  This verifies the safety of the state over a sequence of 'nextYear' calls.
-/
theorem refund_locked_after_two_years {st st1 st_closed : State} (sender : Addr) (amt : Amount) :
  contribute sender amt st = some st1 ->
  closeCampaign st1 = some st_closed ->
  let st_later := nextYear (nextYear st_closed)
  claimRefund sender st_later = none := by
  intro hContribute hCloseCampaign st_later
  unfold contribute at hContribute
  split at hContribute; next => contradiction
  injection hContribute with h_st1; cases h_st1
  unfold closeCampaign at hCloseCampaign
  injection hCloseCampaign with h_st_closed; cases h_st_closed
  unfold claimRefund
  simp [st_later, nextYear]



end CrowdfundingWithStaking
